<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

The three compared one-dimensional radial declarations (Theorem 3(a1), Theorem 3(a2), and Theorem 3(a4)) are proved using only Lean's three standard axioms, with no external results assumed (scope boundaries and the remaining theorems of the paper are listed below).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Elaboration and kernel verification of the three compared declarations | passed |
| nanoda | Independent proof-term checking of the exported proofs | passed |
| Comparator | The three compared radial declarations match their stated Lean declarations | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_ultrathin_charged_wires/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# Radial nanowire no-slip electrokinetic upper bound, Manning attainment, and finite-salt comparison

Dave Goel

The paper's link is on the [front page of the full repository](https://github.com/david44hello/paper_ultrathin_charged_wires).

## Scope of the proofs

This minimal comparison package covers one-dimensional reduced forms of Theorem 3(a1) (first half of eq. (4.1), upper bound), Theorem 3(a2) (leading terms of eq. (4.2), critical Manning attainment), and Theorem 3(a4) (supplied-solution finite symmetric `z:z` salt comparison sandwich, test-integral bound, and uniform logarithmic growth) from version 1 of *Ultrathin Charged Wires Break the Pressure-to-Electricity Efficiency Ceiling of Straight No-Slip Pores*. All three declarations use zero external structures and zero custom Lean axioms.

| Lean declaration | Paper place | What Lean proves and exact scope |
| --- | --- | --- |
| `ElectrokineticTransportLaw.theorem_3a1_kuwabara_upper_bound` | Theorem 3(a1), first half of eq. (4.1) | Upper bound (not an escape). For every `l > 0`, every finite closed-interval `C^2` radial counter-ion PB profile solving `w'' = exp(w)` on `[-l, 0]` with outer zero-field condition `w'(0) = 2`, and every globally `C^1` velocity slice `f` with `f(-l) = 0`, proves the split-at-`s_m` weighted Hardy inequality with constant `2 l + 8`. Explosive inner-endpoint profiles in `C^2((a, R])`, weak `H^1` or non-radial 2D velocity extensions, and the transport bound `beta_EK <= beta_migr <= (m / z_c^2)(ln(R/a) + 4)` are not formalized. |
| `ElectrokineticTransportLaw.theorem_3a2_manning_escape` | Theorem 3(a2), leading terms of eq. (4.2) | Unconditional exact calculation for `wManning(s) = ln 2 - 2 ln(1 - s)`: verifies the ODE on `s < 1` and `w'(0) = 2`; exact formulas for `C_oh`, `L_11`, and `B` for `l > 0`; `I_0 = e^2 E_1(2)` and `c_0 = 5 - 8 I_0 > 0`; an `O(l e^{-2l})` remainder for `L_12` on `l >= 1`; for every `p > 0` with `D = 1 + p c_0 / 4`, the limits `beta_migr / (p l) -> 1`, `beta_EK / ((p / D) l) -> 1`, `beta_EK -> +infty`, and `etaMax(beta_EK) -> 1` as `l -> +infty` (proved via internal denominator cancellation `B - L_12^2 / L_11 -> c_0`, not exported as a separate conjunct); and `etaMax(beta) >= 1 - 2 / sqrt(1 + beta)` for `beta >= 0`. The reduced 1D transport integrals are defined directly; the `-2 p ln(1 + l) + O(1)` terms of `beta_migr`, `(p^2 / D^2) ln^2(l) + O_p(ln l)` terms of `beta_EK`, `xi = l / (1 + l)`, and decimal value `c_0 = 2.109...` are omitted. |
| `ElectrokineticTransportLaw.theorem_3a4_finite_salt_escape` | Theorem 3(a4) | For every `R > 0`, `kappa > 0` with `kappa * R <= 1`, `l > 0`, and every supplied `C^2` solution `u` on `[-l, 0]` of `u'' = exp(u) - ((kappa * R)^4 / 4) exp(4s - u)` with `u(-l) = wManning(-l)` and `u'(0) = 2`, proves the uniform two-sided ODE comparison sandwich `exp(wManning) <= exp(u) <= (1 - (kappa * R)^4 / 16)^{-1} exp(wManning)` and the uniform `< 6` bound on the test integral at `alpha = 2 Q_tot` (bounding `B - L_12^2 / L_11` from above; `B - L_12^2 / L_11 < 6` is not stated separately). For every `p > 0` and `D_ratio > 0`, there exist `c_1, c_2 > 0` and `l_0 >= 1` (depending on `p` and `D_ratio`) such that `c_1 p l <= beta_EK <= c_2 p l` for all `l >= l_0`, all `R > 0`, `kappa > 0` with `kappa * R <= 1`, and every supplied solution as above. Boundary-value solution existence, PDE derivation of the 1D integrals, the negative wall-potential case, and a separate `Tendsto` conjunct for `beta_EK -> +infty` are not formalized. |

The remaining parts of the paper (Theorems 1, Corollary 1.1, 2(a)–2(c), 3(a3), 3(b), 4(a)–4(b), and 5, as well as Remarks 2.1 and 6.1 and the numerical solvers, simulations, tables, figures, and experimental benchmarks in Section 7 and the Appendix) are outside this minimal comparison package. The [full library](https://github.com/david44hello/paper_ultrathin_charged_wires/tree/main/lean) contains ten additional declarations covering parts of Theorems 1, Corollary 1.1, 2, 3(a3), 3(b), 4, and 5 with a separate claim map.

The [claim map](CLAIM_MAP.tsv) has one row per compared declaration, and the [reading guide](WHAT_TO_READ.md) explains the proofs, scope boundaries, and verification commands.

## How to verify

Install [elan](https://github.com/leanprover/elan), Git, Bash, and Python 3. From this directory, run:

```bash
bash scripts/check.sh
lake --no-cache comparator --config=comparator.json
```

`scripts/check.sh` checks source hygiene, frozen statement hashes, builds `ElectrokineticTransportLaw` and `RegistrySolution`, and runs `PrintAxioms.lean`. Its final line is `PASS Build, source checks and mapped axiom reports.` `lake comparator` compares the three declarations in `comparator.json` against `RegistrySolution` and ends with `Your solution is okay!` The three open proof placeholders in `RegistryChallenge.lean` are intentional comparator targets.

Copyright (C) Dave Goel 2026–now. The material in this copy is licensed under [CC BY-NC-SA 4.0](../LICENSE).
