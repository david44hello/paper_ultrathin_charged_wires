# Reading Guide: Radial Nanowire Escape Core (Version 1)

Dave Goel

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## Overview and layout

This minimal comparison package formalizes one-dimensional reduced forms of Theorem 3(a1), Theorem 3(a2), and Theorem 3(a4) from version 1 of *Ultrathin Charged Wires Break the Pressure-to-Electricity Efficiency Ceiling of Straight No-Slip Pores* (`david44hello/paper_ultrathin_charged_wires`, version 1). All three compared declarations use zero external structures, zero custom Lean axioms, and zero open proofs in the proof library. The remaining parts of the paper (Theorems 1, Corollary 1.1, 2, 3(a3), 3(b), 4, 5, Remarks 2.1 and 6.1, and all numerical work in Section 7 and the Appendix) are outside this minimal comparison package; ten additional library declarations live in the full repository.

### Files in this package

- `ElectrokineticTransportLaw/RadialDefs.lean` — The ten pure-Mathlib definitions (`etaMax`, `wManning`, `uPManning`, `uEOManning`, `manningCoh`, `manningL11`, `manningL12`, `manningB`, `manningI0`, `manningC0`), matching `RegistryChallenge.lean` verbatim in identical order.
- `ElectrokineticTransportLaw/Proofs/Thm3RadialCore.lean` — Complete unconditional proofs of `theorem_3a1_kuwabara_upper_bound_proof`, `theorem_3a2_manning_escape_proof`, and `theorem_3a4_finite_salt_escape_proof`.
- `ElectrokineticTransportLaw/Paper/RadialCore.lean` — Public declarations of the three compared theorems.
- `ElectrokineticTransportLaw.lean` — Root module importing `RadialDefs` and `Paper.RadialCore`.
- `RegistryChallenge.lean`, `RegistrySolution.lean`, `comparator.json` — Independent statement-solution comparison files.

## The three compared declarations

### 1. `theorem_3a1_kuwabara_upper_bound` (Theorem 3(a1), first half of eq. (4.1))

Upper bound (not an escape). Given `l > 0`, a finite closed-interval `C^2` solution `w, dw : R -> R` of `w'' = exp(w)` on `[-l, 0]` with outer zero-field boundary condition `w'(0) = 2`, and a globally `C^1` velocity slice `f` with inner no-slip `f(-l) = 0`, Lean proves
`int_{-l}^0 exp(w(s)) f(s)^2 ds <= (2 l + 8) int_{-l}^0 (f'(s))^2 ds`.

Proof structure in `Thm3RadialCore.lean`:
- In the sub-Manning case `w'(-l) >= 0`, total weight `int_{-l}^0 exp(w) = 2 - w'(-l) <= 2` combines with the endpoint Cauchy–Schwarz bound `f(s)^2 <= l int_{-l}^0 (f')^2` to give constant `2 l <= 2 l + 8`.
- In the super-Manning case `w'(-l) < 0`, the intermediate value theorem (`intermediate_value_Icc`) yields a turning point `s_m in (-l, 0)` with `w'(s_m) = 0`. On `[s_m, 0]`, `int_{s_m}^0 exp(w) = 2` contributes at most `2 l int_{-l}^0 (f')^2`. On `[-l, s_m]`, integrating `(dw)^2 - 2 exp(w)` gives `(dw)^2 <= 2 exp(w)`, and integrating `d/ds(-(1/4) w' f^2)` by parts and completing the square yields `int_{-l}^{s_m} exp(w) f^2 <= 8 int_{-l}^{s_m} (f')^2`.

Scope boundary: `w` is assumed finite and twice differentiable on the closed interval `[-l, 0]`, and `f` is assumed globally `C^1`. The 2D log-polar reduction, explosive interior profiles in `C^2((a, R])`, general weak `H^1` or non-radial 2D velocity extensions, and the transport bound `beta_EK <= beta_migr <= (m / z_c^2)(ln(R/a) + 4)` are not formalized here.

### 2. `theorem_3a2_manning_escape` (Theorem 3(a2), leading terms of eq. (4.2))

Unconditional verification of the critical Manning profile `wManning(s) = ln 2 - 2 ln(1 - s)`:
- Differentiates `wManning` twice on `s < 1` to check `w'' = exp(w)` and `w'(0) = 2`.
- Evaluates `manningCoh`, `manningL11`, and `manningB` in closed form for `l > 0` via the fundamental theorem of calculus.
- Proves `manningI0 = exp(2) * int_{(2, +infty)} (exp(-t) / t) dt` by change of variables, proves `0 < manningC0 = 5 - 8 manningI0` via an elementary upper bound on the exponential integral, and establishes the `O(l exp(-2 l))` remainder for `manningL12` on `l >= 1`.
- Inside `Thm3RadialCore.lean`, cancels both `4 l` and `-8 ln(1 + l)` in `manningB l - (manningL12 l)^2 / manningL11 l` to establish convergence to `manningC0` (an internal proof step rather than a separate exported conjunct), yielding for every `p > 0` with `D = 1 + p manningC0 / 4` the limits `beta_migr / (p l) -> 1`, `beta_EK / ((p / D) l) -> 1`, `beta_EK -> +infty`, and `etaMax(beta_EK) -> 1` as `l -> +infty`, plus `1 - 2 / sqrt(1 + beta) <= etaMax beta` for all `beta >= 0`.

Scope boundary: the reduced 1D transport integrals are defined directly in `RadialDefs.lean` rather than derived from the 2D PB–Stokes PDE. Lean states only the leading asymptotic terms of eq. (4.2); the `-2 p ln(1 + l) + O(1)` terms of `beta_migr`, `(p^2 / D^2) ln^2(l) + O_p(ln l)` terms of `beta_EK`, `xi = l / (1 + l)`, and decimal value `c_0 = 2.109...` are omitted.

### 3. `theorem_3a4_finite_salt_escape` (Theorem 3(a4))

Unconditional proof for finite symmetric `z:z` salt with `R > 0`, `kappa > 0`, and `kappa * R <= 1`:
- Proves a 1D mixed-boundary ODE maximum principle (`ode_max_principle_Icc`) from scratch via `isCompact_Icc.exists_isMaxOn`, one-sided slope limits, and the mean value theorem.
- For `l > 0`, applies it twice to any supplied `C^2` solution `u` on `[-l, 0]` of `u'' = exp(u) - ((kappa * R)^4 / 4) exp(4s - u)` with `u(-l) = wManning(-l)` and `u'(0) = 2` to obtain the uniform two-sided sandwich `exp(wManning(s)) <= exp(u(s)) <= (1 - (kappa * R)^4 / 16)^{-1} exp(wManning(s))`.
- For `l > 0`, proves the uniform `< 6` upper bound on the test integral `int_{-l}^0 (uEO' s - 2 Q_tot uP' s)^2` at `alpha = 2 Q_tot` (bounding `B - L_12^2 / L_11` from above; `B - L_12^2 / L_11 < 6` is not exported separately) by cancelling `Q_tot` with `2 Q_tot uP'` and integrating the exponential and rational remainders.
- Combines the two-sided density bounds, `manningL11` estimates, co-ion conductivity bound, and test-integral bound `< 6` to prove that for every `p > 0` and `D_ratio > 0` there exist `c_1, c_2 > 0` and `l_0 >= 1` (depending on `p` and `D_ratio`) such that `c_1 p l <= beta_EK <= c_2 p l` for every `l >= l_0`, every `R > 0`, `kappa > 0` with `kappa * R <= 1`, and every supplied `C^2` solution as above.

Scope boundary: the theorem quantifies over every supplied `C^2` solution `(u, du)` of the boundary-value problem on `[-l, 0]` with `u(-l) = wManning(-l)` and `u'(0) = 2`; existence of solutions for every `(R, kappa, l)` is not asserted, `C_oh`, `L_12`, `B`, and `beta_EK` are defined directly as 1D integrals rather than derived from the salt PDEs, the negative wall-potential case is not separately stated, and `beta_EK -> +infty` is not exported as a separate `Tendsto` conjunct (Lean proves the uniform two-sided linear growth `c_1 p l <= beta_EK <= c_2 p l` for `l >= l_0`).

## Mathlib foundations and checks

Mathlib provides Lebesgue and interval integration, real calculus and differentiation (`HasDerivAt`, `ContDiff`, mean value theorem, fundamental theorem of calculus), filter limits (`Tendsto`), and real elementary functions (`exp`, `log`, `sqrt`, `sin`, `cos`).

Run `bash scripts/check.sh` to run source hygiene checks, frozen statement hash verification, a library build, and `PrintAxioms.lean` (confirming only Lean's three standard logical axioms: propositional extensionality, classical choice, and soundness of quotients). Run `lake --no-cache comparator --config=comparator.json` to compare the three declarations in `RegistryChallenge.lean` against `RegistrySolution.lean`. For independent kernel checks with the pinned Lean 4.37.1 toolchain on Linux, `lake --no-cache comparator --paranoid --config=comparator.json` additionally runs independent proof-term checkers including `nanoda` and `con-ron`.

Copyright (C) Dave Goel 2026–now. The material in this copy is licensed under [CC BY-NC-SA 4.0](../LICENSE).
