-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ElectrokineticTransportLaw.ChallengeDefs
public import ElectrokineticTransportLaw.Paper.RadialCore
public import ElectrokineticTransportLaw.Proofs.Thm1Master
public import ElectrokineticTransportLaw.Proofs.Thm2Ceilings
public import ElectrokineticTransportLaw.Proofs.Thm2Benchmarks
public import ElectrokineticTransportLaw.Proofs.Thm3EscapeA
public import ElectrokineticTransportLaw.Proofs.Thm3EscapeB
public import ElectrokineticTransportLaw.Proofs.Thm4SlipSteric
public import ElectrokineticTransportLaw.Proofs.Thm5Onsager

/-!
# Headline Statements for Ultrathin Charged Wires (Version 1)

Formal statements covering the numbered main results in Version 1 of
*Ultrathin Charged Wires Break the Pressure-to-Electricity Efficiency Ceiling of
Straight No-Slip Pores* (`david44hello/paper_ultrathin_charged_wires`, tag `v1`,
Zenodo `25650711`):
1. `theorem_1_master_power_law` — Theorem 1 (`thm:master`), conditional on load-wise weak balances and Rayleigh input
2. `corollary_1_straight_channel_asymmetric` — Corollary 1 (`cor:straight_asym`), conditional on applied reciprocity and Rayleigh input
3. `theorem_2a_enclosed_2d_ceilings` — Theorem 2(a) (`thm:enclosed`, a1–a4), conditional on conformal/comparison inputs and smooth-test / interior-subinterval classes
4. `theorem_2b_superharmonic_3d_ceilings` — Theorem 2(b) (`thm:enclosed`, b1–b2), conditional on Keller–Osserman/Kato/Hardy inputs and globally `C¹` zero-extended test fields
5. `theorem_2c_canonical_benchmarks_and_sharpness` — Theorem 2(c) (`thm:enclosed`, c), unconditional for `F_cyl`/`F_slit` global uniqueness and smooth-test spectral sharpness
6. `theorem_3a1_kuwabara_upper_bound` — Theorem 3(a1) (`thm:escape`, a1), unconditional for finite closed-interval `C²` radial PB profiles and globally `C¹` velocity slices (explosive endpoint and weak `H¹` extensions not formalized)
7. `theorem_3a2_manning_escape` — Theorem 3(a2) (`thm:escape`, a2), unconditional exact Manning attainment
8. `theorem_3a3_periodic_lattice_escape` — Theorem 3(a3) (`thm:escape`, a3), conditional on Troyanov-motivated transport asymptotics and weak mismatch estimates
9. `theorem_3a4_finite_salt_escape` — Theorem 3(a4) (`thm:escape`, a4), unconditional uniform finite-salt ODE comparison and escape
10. `theorem_3b_spherical_kuwabara_escape` — Theorem 3(b) (`thm:escape`, b), Part 1 conditional on radial pointwise bound, Part 2 conditional on spherical Kuwabara response estimates
11. `theorem_4a_navier_slip` — Theorem 4(a) (`thm:slip_steric`, a), Part 1 conditional on Korn/Green trace estimates, Part 2 unconditional 1D slit plug-flow attainment
12. `theorem_4b_bikerman_steric` — Theorem 4(b) (`thm:slip_steric`, b), Part (b1) conditional on Stokes Poincaré bound, Parts (b2)–(b3) unconditional 1D Bikerman thickening, displaced shear-plane cap (`C¹` slices), and exclusion-shell escape
13. `theorem_5_onsager_3x3_laws` — Theorem 5 (`thm:onsager3x3`, a–d), conditional on three-force coupling balances and `γ`-controlled saddle/open-port variational characterizations

See `README.md` for the exact scope, hypotheses, and non-formalized PDE/Sobolev extensions of each theorem.
-/

@[expose] public section

namespace ElectrokineticTransportLaw

open MeasureTheory Filter Topology

/-! ### Theorem 1 (`thm:master`) -/

/-- **Theorem 1 (Exact 3D Linearized PNP–Stokes Power–Efficiency Law, Version 1 `thm:master`).**
    Hypotheses:
    * Part (Sym): `d : ℕ`, measurable domain `Ω ⊆ ℝ^d`, symmetric `z:z` parameters `P : SymElectrolyteParams`,
      equilibrium potential `ψ : ℝ^d → ℝ`, Rayleigh bound `Λ_PB ≥ 0`, SPD 2×2 Onsager matrix `L : Onsager2x2`,
      and linear-response realization `h_sym` assigning to every forcing `(ΔP, ΔV)` a 2-species
      `PNPStokesLoadState d Bool Ω` matching `P` (`c₀(true) = c_∞ e^{-zψ}`, `c₀(false) = c_∞ e^{zψ}`,
      `z(true) = z`, `z(false) = -z`, `D(true) = D_+`, `D(false) = D_-`), linear fluxes
      `Q = L₁₁ ΔP + L₁₂ ΔV` and `I = L₁₂ ΔP + L₂₂ ΔV`, integrable `W_PB_sym * ‖u‖²`, and the
      PB-weighted Stokes Rayleigh inequality `∫_Ω W_PB_sym ‖u‖² ≤ Λ_PB ∫_Ω gradUNormSq`.
    * Part (Ctr): same for counter-ion parameters `P : CtrElectrolyteParams`, single-species `Unit`
      state with `c₀() = (ε k_B T / (z_c² e²)) e^v`, `z() = z_c`, `D() = D_c`, and `W_PB_ctr`.
    Conclusion: `β_EK ≤ γ` and `η(β_EK) ≤ η(γ)`, where `γ = (m_amb / (2 z²)) Λ_PB` in `(R-Sym)`
    and `γ = (m / (2 z_c²)) Λ_PB` in `(R-Ctr)`. -/
theorem theorem_1_master_power_law :
    (∀ {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (P : SymElectrolyteParams)
      (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (Λ_PB : ℝ), 0 ≤ Λ_PB → ∀ (L : Onsager2x2),
      (∀ ΔP ΔV : ℝ, ∃ S : PNPStokesLoadState d Bool Ω,
        S.μ = P.μ ∧ S.kBT = P.kBT ∧ S.e = P.e ∧
        S.z true = P.z ∧ S.z false = -P.z ∧
        S.D true = P.Dp ∧ S.D false = P.Dm ∧
        (∀ x ∈ Ω, S.c0 true x = P.c_inf * Real.exp (-P.z * ψ x)) ∧
        (∀ x ∈ Ω, S.c0 false x = P.c_inf * Real.exp (P.z * ψ x)) ∧
        S.ΔP = ΔP ∧ S.ΔV = ΔV ∧
        S.Q = L.L11 * ΔP + L.L12 * ΔV ∧
        S.I = L.L12 * ΔP + L.L22 * ΔV ∧
        IntegrableOn (fun x => W_PB_sym P.κ P.z ψ x * ‖S.u x‖ ^ 2) Ω volume ∧
        ∫ x in Ω, W_PB_sym P.κ P.z ψ x * ‖S.u x‖ ^ 2 ≤ Λ_PB * ∫ x in Ω, S.gradUNormSq x) →
      let γ := P.mAmb / (2 * P.z ^ 2) * Λ_PB
      betaEK L.L11 L.L12 L.L22 ≤ γ ∧ etaMax (betaEK L.L11 L.L12 L.L22) ≤ etaMax γ) ∧
    (∀ {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (P : CtrElectrolyteParams)
      (v : EuclideanSpace ℝ (Fin d) → ℝ) (Λ_PB : ℝ), 0 ≤ Λ_PB → ∀ (L : Onsager2x2),
      (∀ ΔP ΔV : ℝ, ∃ S : PNPStokesLoadState d Unit Ω,
        S.μ = P.μ ∧ S.kBT = P.kBT ∧ S.e = P.e ∧
        S.z () = P.z_c ∧ S.D () = P.D_c ∧
        (∀ x ∈ Ω, S.c0 () x = (P.ε * P.kBT / (P.z_c ^ 2 * P.e ^ 2)) * Real.exp (v x)) ∧
        S.ΔP = ΔP ∧ S.ΔV = ΔV ∧
        S.Q = L.L11 * ΔP + L.L12 * ΔV ∧
        S.I = L.L12 * ΔP + L.L22 * ΔV ∧
        IntegrableOn (fun x => W_PB_ctr v x * ‖S.u x‖ ^ 2) Ω volume ∧
        ∫ x in Ω, W_PB_ctr v x * ‖S.u x‖ ^ 2 ≤ Λ_PB * ∫ x in Ω, S.gradUNormSq x) →
      let γ := P.mVal / (2 * P.z_c ^ 2) * Λ_PB
      betaEK L.L11 L.L12 L.L22 ≤ γ ∧ etaMax (betaEK L.L11 L.L12 L.L22) ≤ etaMax γ) :=
  Proofs.Thm1Master.theorem_1_master_power_law_proof

/-! ### Corollary 1 (`cor:straight_asym`) -/

/-- **Corollary 1 (Straight-Channel Multivalent Asymmetric Extension, Version 1 `cor:straight_asym`).**
    Hypotheses:
    * Part 1 (Ordering & `H⁻¹` bound on enclosed `H₀¹(ω)` or axial Kuwabara `V_a`):
      finite species type `ι`, cross-section `ω ⊆ ℝ²`, and `S : StraightChannelData ι ω`.
      Proves `|∫_ω ρ₀ u_P| ≤ √(μ γ_asym ∫_ω σ_cond) √(∫_ω |∇u_P|²)`, `L₁₂² ≤ L₁₁ L₂₂^conv`,
      and `β_EK ≤ β_migr ≤ γ_asym`.
    * Part 2 (Pointwise `(R-Sym)` and `(R-Ctr)` weight comparisons):
      for any `P : SymElectrolyteParams`, `ψ : ℝ`, `ρ₀² / σ_cond ≤ (μ m_amb / (2 z²)) 2 κ² (cosh(zψ) - 1)`;
      for any `P : CtrElectrolyteParams`, `v : ℝ`, `ρ₀² / σ_cond = (μ m / (2 z_c²)) e^v`.
    * Part 3 (Binary counter-ion-dominated formula and `r → 0` scaling limit):
      for `P : CtrElectrolyteParams`, `z_co_mag > 0`, `D_co > 0`, `v : ℝ`, `r ≥ 0`,
      exact rational formula for `ρ₀² / σ_cond` and convergence of its ratio to `(μ m / (2 z_c²)) e^v`
      to `1` as `r → 0⁺`. -/
theorem corollary_1_straight_channel_asymmetric :
    (∀ {ι : Type*} [Fintype ι] {ω : Set (EuclideanSpace ℝ (Fin 2))}
      (S : StraightChannelData ι ω),
      let L11 := S.μ * ∫ x in ω, ‖S.gradUP x‖ ^ 2
      let L12 := ∫ x in ω, S.rho0 x * S.uP x
      let L22_migr := ∫ x in ω, S.sigmaCond x
      let L22_conv := S.μ * ∫ x in ω, ‖S.gradUEO x‖ ^ 2
      let L22 := L22_migr + L22_conv
      |L12| ≤ Real.sqrt (S.μ * S.γ_asym * L22_migr) * Real.sqrt (∫ x in ω, ‖S.gradUP x‖ ^ 2) ∧
      L12 ^ 2 ≤ L11 * L22_conv ∧
      0 < L11 * L22 - L12 ^ 2 ∧
      betaEK L11 L12 L22 ≤ betaMigr L11 L12 L22_migr ∧
      betaMigr L11 L12 L22_migr ≤ S.γ_asym) ∧
    (∀ (P : SymElectrolyteParams) (ψ : ℝ),
      let cp := P.c_inf * Real.exp (-P.z * ψ)
      let cm := P.c_inf * Real.exp (P.z * ψ)
      let ρ0 := P.z * P.e * (cp - cm)
      let σ := (P.Dp / P.kBT) * (P.z * P.e) ^ 2 * cp + (P.Dm / P.kBT) * (P.z * P.e) ^ 2 * cm
      ρ0 ^ 2 / σ ≤ (P.μ * P.mAmb / (2 * P.z ^ 2)) * (2 * P.κ ^ 2 * (Real.cosh (P.z * ψ) - 1))) ∧
    (∀ (P : CtrElectrolyteParams) (v : ℝ),
      let c0 := (P.ε * P.kBT / (P.z_c ^ 2 * P.e ^ 2)) * Real.exp v
      let ρ0 := P.z_c * P.e * c0
      let σ := (P.D_c / P.kBT) * (P.z_c * P.e) ^ 2 * c0
      ρ0 ^ 2 / σ = (P.μ * P.mVal / (2 * P.z_c ^ 2)) * Real.exp v) ∧
    (∀ (P : CtrElectrolyteParams) (z_co_mag D_co v : ℝ),
      0 < z_co_mag → 0 < D_co →
      (∀ r : ℝ, 0 ≤ r →
        let c_c := (P.ε * P.kBT / (P.z_c ^ 2 * P.e ^ 2)) * Real.exp v
        let c_co := r * c_c
        let ρ0 := P.z_c * P.e * c_c - z_co_mag * P.e * c_co
        let σ := (P.D_c / P.kBT) * (P.z_c * P.e) ^ 2 * c_c +
                 (D_co / P.kBT) * (z_co_mag * P.e) ^ 2 * c_co
        ρ0 ^ 2 / σ =
          (P.μ * P.mVal / (2 * P.z_c ^ 2)) * Real.exp v *
          ((1 - (z_co_mag / P.z_c) * r) ^ 2 / (1 + (D_co / P.D_c) * (z_co_mag / P.z_c) ^ 2 * r))) ∧
      Tendsto (fun r : ℝ =>
        (1 - (z_co_mag / P.z_c) * r) ^ 2 / (1 + (D_co / P.D_c) * (z_co_mag / P.z_c) ^ 2 * r))
        (nhdsWithin 0 (Set.Ici 0)) (nhds 1)) :=
  Proofs.Thm1Master.corollary_1_straight_channel_asymmetric_proof

/-! ### Theorem 2(a) (`thm:enclosed`, parts a1–a4) -/

/-- **Theorem 2(a) (Universal 2D Enclosed No-Slip Ceilings, Version 1 `thm:enclosed`(a1–a4)).**
    Hypotheses & Conclusions:
    * (a1) Simply connected `ω ⊆ ℝ²`, `I : Conformal2DInputs ω`, `v : ℝ² → ℝ` obeying
      Ahlfors–Schwarz–Pick comparison `∀ x ∈ ω, v x ≤ I.v_max x`, any smooth Dirichlet `u`
      (`ContDiff ℝ 1 u`, `u = 0` outside `ω`, integrable `e^{v_max} u²`, `e^v u²`, `|∇u|²`):
      `∫_ω e^v u² ≤ 8 ∫_ω |∇u|²` (giving `Λ_PB ≤ 8` and `γ ≤ 4 m / z_c²`).
    * (a2) Doubly no-slip concentric annulus `B_R \ B̄_a` (`0 < a < R`, `L = ln(R/a) > 0`):
      exact annulus hyperbolic profile `w_max(s) = ln(2 π² / (L² sin²(π s / L)))` solves
      `w_max''(s) = e^{w_max(s)}` on `(0, L)`; and for any `C¹` function `u` vanishing at `0` and `L`
      (compactly supported inside `(0, L)`) and any `v` satisfying comparison `v(s) ≤ w_max(s)` on `(0, L)`,
      `∫_0^L e^{v(s)} u(s)² ds ≤ 8 ∫_0^L (u'(s))² ds` uniformly in `L > 0` (giving `Λ_PB ≤ 8`
      and `γ ≤ 4 m / z_c²`, with the trigonometric Hardy inequality proved from scratch in Lean).
    * (a3)–(a4) Symmetric `z:z` convex (`M = 2`, `A² = 1/2`, `4 A² = 2`) and general simply connected
      (`M = 8`, `A² = 25/32`, `4 A² = 25/8`) 2D domains: proves the exact supersolution differential
      inequality `ΔΨ ≤ κ² sinh Ψ` from `|∇v_max|² ≤ M e^{v_max}` and `Δv_max = e^{v_max}` (with
      exact attainment of `25/32` at `t = 5/3`), and whenever Kato comparison yields
      `|z ψ x| ≤ 2 arsinh((A / κ) e^{v_max(x)/2})` on `ω`, proves `W_PB_sym ≤ 2 e^{v_max}` (convex,
      `Λ_PB ≤ 16`, `γ ≤ 8 m_amb / z²`) and `W_PB_sym ≤ (25/8) e^{v_max}` (simply connected,
      `Λ_PB ≤ 25`, `γ ≤ (25/2) m_amb / z²`). -/
theorem theorem_2a_enclosed_2d_ceilings :
    -- (a1) Simply connected 2D (R-Ctr): Λ_PB ≤ 8 and γ ≤ 4 m / z_c²
    (∀ (ω : Set (EuclideanSpace ℝ (Fin 2))) (I : Conformal2DInputs ω)
      (P : CtrElectrolyteParams) (v : EuclideanSpace ℝ (Fin 2) → ℝ),
      (∀ x ∈ ω, v x ≤ I.v_max x) →
      (∀ u : EuclideanSpace ℝ (Fin 2) → ℝ,
        ContDiff ℝ 1 u → (∀ x, x ∉ ω → u x = 0) →
        IntegrableOn (fun x => Real.exp (I.v_max x) * (u x) ^ 2) ω volume →
        IntegrableOn (fun x => Real.exp (v x) * (u x) ^ 2) ω volume →
        IntegrableOn (fun x => ‖fderiv ℝ u x‖ ^ 2) ω volume →
        ∫ x in ω, W_PB_ctr v x * (u x) ^ 2 ≤ 8 * ∫ x in ω, ‖fderiv ℝ u x‖ ^ 2) ∧
      P.mVal / (2 * P.z_c ^ 2) * 8 = 4 * (P.mVal / P.z_c ^ 2)) ∧
    -- (a2) Doubly no-slip concentric annulus (R-Ctr): exact ODE + 1D trigonometric Hardy ≤ 8
    (∀ (L : ℝ), 0 < L →
      let wmax := fun s : ℝ => Real.log (2 * Real.pi ^ 2 / (L ^ 2 * (Real.sin (Real.pi * s / L)) ^ 2))
      (∀ s ∈ Set.Ioo (0 : ℝ) L,
        ∃ dw : ℝ, HasDerivAt wmax dw s ∧
          HasDerivAt (fun t => -2 * (Real.pi / L) * (Real.cos (Real.pi * t / L) / Real.sin (Real.pi * t / L)))
            (Real.exp (wmax s)) s ∧
          dw = -2 * (Real.pi / L) * (Real.cos (Real.pi * s / L) / Real.sin (Real.pi * s / L))) ∧
      (∀ (u : ℝ → ℝ) (v : ℝ → ℝ) (a0 b0 : ℝ),
        0 < a0 → a0 < b0 → b0 < L →
        ContDiff ℝ 1 u → u a0 = 0 → u b0 = 0 →
        ContinuousOn v (Set.Icc a0 b0) →
        (∀ s ∈ Set.Icc a0 b0, v s ≤ wmax s) →
        ∫ s in a0..b0, Real.exp (v s) * (u s) ^ 2 ≤ 8 * ∫ s in a0..b0, (deriv u s) ^ 2)) ∧
    -- (a3)-(a4) 2D (R-Sym) convex (M=2, 4A²=2, Λ≤16) & simply connected (M=8, 4A²=25/8, Λ≤25)
    (∀ (ω : Set (EuclideanSpace ℝ (Fin 2))) (I : Conformal2DInputs ω)
      (P : SymElectrolyteParams) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (A : ℝ), 0 < A →
      ((I.M_distort = 2 ∧ A ^ 2 = 1 / 2) ∨ (I.M_distort = 8 ∧ A ^ 2 = 25 / 32)) →
      (∀ x ∈ ω,
        let y := (A / P.κ) * Real.exp (I.v_max x / 2)
        let lapY := y * ((1 / 2) * Real.exp (I.v_max x) + (1 / 4) * I.gradVmaxNormSq x)
        let gradYSq := (1 / 4) * y ^ 2 * I.gradVmaxNormSq x
        let lapPsi := (2 / Real.sqrt (1 + y ^ 2)) * lapY -
                      (2 * y / (Real.sqrt (1 + y ^ 2)) ^ 3) * gradYSq
        let rhs := 2 * P.κ ^ 2 * y * Real.sqrt (1 + y ^ 2)
        lapPsi ≤ rhs) ∧
      ((∀ x ∈ ω, |P.z * ψ x| ≤ 2 * Real.log ((A / P.κ) * Real.exp (I.v_max x / 2) +
          Real.sqrt (1 + ((A / P.κ) * Real.exp (I.v_max x / 2)) ^ 2))) →
        (∀ x ∈ ω, W_PB_sym P.κ P.z ψ x ≤ 4 * A ^ 2 * Real.exp (I.v_max x)) ∧
        (∀ u : EuclideanSpace ℝ (Fin 2) → ℝ,
          ContDiff ℝ 1 u → (∀ x, x ∉ ω → u x = 0) →
          IntegrableOn (fun x => Real.exp (I.v_max x) * (u x) ^ 2) ω volume →
          IntegrableOn (fun x => W_PB_sym P.κ P.z ψ x * (u x) ^ 2) ω volume →
          IntegrableOn (fun x => ‖fderiv ℝ u x‖ ^ 2) ω volume →
          ∫ x in ω, W_PB_sym P.κ P.z ψ x * (u x) ^ 2 ≤
            (32 * A ^ 2) * ∫ x in ω, ‖fderiv ℝ u x‖ ^ 2))) ∧
    ((5 / 3 : ℝ) * (5 + 5 / 3) / (2 * (1 + 5 / 3) ^ 2) = 25 / 32) :=
  Proofs.Thm2Ceilings.theorem_2a_enclosed_2d_ceilings_proof

/-! ### Theorem 2(b) (`thm:enclosed`, parts b1–b2) -/

/-- **Theorem 2(b) (3D Superharmonic Wall-Distance No-Slip Ceilings, Version 1 `thm:enclosed`(b1–b2)).**
    Hypotheses:
    * `Ω ⊆ ℝ³`, `I : Superharmonic3DInputs Ω`, `P_ctr : CtrElectrolyteParams`, `P_sym : SymElectrolyteParams`,
      counter-ion potential `v : ℝ³ → ℝ` obeying Keller–Osserman pointwise comparison
      `∀ x ∈ Ω, e^{v(x)} ≤ I.C3 / I.d_wall(x)²`, and symmetric-salt potential `ψ : ℝ³ → ℝ` obeying
      3D Kato comparison `∀ x ∈ Ω, ∀ R_δ > 0, R_δ < I.d_wall x → |P_sym.z * ψ x| ≤ 2 arsinh(√6 / (κ R_δ))`.
    Conclusions:
    * (b1) `I.C3 < 12` (proved from the explicit strict 3D radial supersolution `W₁(r) = ln(12 / (1-r²)²)`),
      `∀ x ∈ Ω, e^{v(x)} ≤ C₃ / d_wall(x)² < 12 / d_wall(x)²`, `∫_Ω e^v ‖u‖² ≤ (4 C₃) ∫_Ω |∇u|²`,
      `4 C₃ < 48`, and `(m / (2 z_c²)) (4 C₃) = 2 C₃ (m / z_c²) < 24 (m / z_c²)`.
    * (b2) For all `R_δ > 0`, `κ > 0`, `r ∈ (0, R_δ)`, the radial supersolution
      `Ψ_δ(r) = 2 arsinh(√6 R_δ / (κ (R_δ² - r²)))` satisfies `Δ_{3D} Ψ_δ(r) ≤ κ² sinh(Ψ_δ(r))`
      uniformly in `κ > 0`; `∀ x ∈ Ω, W_PB_sym(x) ≤ 24 / d_wall(x)²`; `∫_Ω W_PB_sym ‖u‖² ≤ 96 ∫_Ω |∇u|²`;
      and `(m_amb / (2 z²)) * 96 = 48 (m_amb / z²)`. -/
theorem theorem_2b_superharmonic_3d_ceilings
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (I : Superharmonic3DInputs Ω)
    (P_ctr : CtrElectrolyteParams) (P_sym : SymElectrolyteParams)
    (v ψ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hv_ko : ∀ x ∈ Ω, Real.exp (v x) ≤ I.C3 / (I.d_wall x) ^ 2)
    (hψ_kato : ∀ x ∈ Ω, ∀ R_δ : ℝ, 0 < R_δ → R_δ < I.d_wall x →
      |P_sym.z * ψ x| ≤ 2 * Real.log (Real.sqrt 6 / (P_sym.κ * R_δ) +
        Real.sqrt (1 + (Real.sqrt 6 / (P_sym.κ * R_δ)) ^ 2))) :
    -- (b1) 3D counter-ion ceiling
    (I.C3 < 12 ∧
     (∀ x ∈ Ω, Real.exp (v x) < 12 / (I.d_wall x) ^ 2) ∧
     (∀ u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
       ContDiff ℝ 1 u → (∀ x, x ∉ Ω → u x = 0) →
       IntegrableOn (fun x => ‖u x‖ ^ 2 / (I.d_wall x) ^ 2) Ω volume →
       IntegrableOn (fun x => W_PB_ctr v x * ‖u x‖ ^ 2) Ω volume →
       IntegrableOn (fun x => vecGradNormSq u x) Ω volume →
       ∫ x in Ω, W_PB_ctr v x * ‖u x‖ ^ 2 ≤ (4 * I.C3) * ∫ x in Ω, vecGradNormSq u x) ∧
     4 * I.C3 < 48 ∧
     P_ctr.mVal / (2 * P_ctr.z_c ^ 2) * (4 * I.C3) = 2 * I.C3 * (P_ctr.mVal / P_ctr.z_c ^ 2) ∧
     2 * I.C3 * (P_ctr.mVal / P_ctr.z_c ^ 2) < 24 * (P_ctr.mVal / P_ctr.z_c ^ 2)) ∧
    -- (b2) 3D symmetric-salt radial supersolution + ceiling
    ((∀ (R_δ κ : ℝ), 0 < R_δ → 0 < κ →
      let y := fun r : ℝ => Real.sqrt 6 * R_δ / (κ * (R_δ ^ 2 - r ^ 2))
      let Ψ := fun r : ℝ => 2 * Real.log (y r + Real.sqrt (1 + (y r) ^ 2))
      ∀ r ∈ Set.Ioo (0 : ℝ) R_δ,
        ∃ dΨ d2Ψ : ℝ, HasDerivAt Ψ dΨ r ∧
          HasDerivAt (fun t => 4 * Real.sqrt 6 * R_δ * t /
            ((R_δ ^ 2 - t ^ 2) * Real.sqrt (κ ^ 2 * (R_δ ^ 2 - t ^ 2) ^ 2 + 6 * R_δ ^ 2))) d2Ψ r ∧
          dΨ = 4 * Real.sqrt 6 * R_δ * r /
            ((R_δ ^ 2 - r ^ 2) * Real.sqrt (κ ^ 2 * (R_δ ^ 2 - r ^ 2) ^ 2 + 6 * R_δ ^ 2)) ∧
          d2Ψ + (2 / r) * dΨ ≤ κ ^ 2 * Real.sinh (Ψ r)) ∧
     (∀ x ∈ Ω, W_PB_sym P_sym.κ P_sym.z ψ x ≤ 24 / (I.d_wall x) ^ 2) ∧
     (∀ u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
       ContDiff ℝ 1 u → (∀ x, x ∉ Ω → u x = 0) →
       IntegrableOn (fun x => ‖u x‖ ^ 2 / (I.d_wall x) ^ 2) Ω volume →
       IntegrableOn (fun x => W_PB_sym P_sym.κ P_sym.z ψ x * ‖u x‖ ^ 2) Ω volume →
       IntegrableOn (fun x => vecGradNormSq u x) Ω volume →
       ∫ x in Ω, W_PB_sym P_sym.κ P_sym.z ψ x * ‖u x‖ ^ 2 ≤ 96 * ∫ x in Ω, vecGradNormSq u x) ∧
     P_sym.mAmb / (2 * P_sym.z ^ 2) * 96 = 48 * (P_sym.mAmb / P_sym.z ^ 2)) :=
  Proofs.Thm2Ceilings.theorem_2b_superharmonic_3d_ceilings_proof Ω I P_ctr P_sym v ψ hv_ko hψ_kato

/-! ### Theorem 2(c) (`thm:enclosed`, part c — UNCONDITIONAL, ZERO EXTERNAL INPUTS) -/

/-- **Theorem 2(c) (Canonical Benchmarks Global Uniqueness & Spectral Sharpness `sup Λ_PB = 8`,
    Version 1 `thm:enclosed`(c)).**
    Unconditional theorem (zero external inputs; pure Mathlib):
    * Cylinder `F_cyl(s)` on `(0, 1)`: vanishes at `0⁺` and `1⁻`, is strictly positive on `(0, 1)`,
      and has a unique global maximizer `s_* ∈ (3/4, 1)` with strict unimodality
      (`StrictMonoOn F_cyl (Ioc 0 s_*)` and `StrictAntiOn F_cyl (Ico s_* 1)`).
    * Slit `F_slit(θ)` on `(0, π/2)`: vanishes at `0⁺` and `(π/2)⁻`, is strictly positive on
      `(0, π/2)`, and has a unique global maximizer `θ_* ∈ (0, π/2)` with strict unimodality
      (`StrictMonoOn F_slit (Ioc 0 θ_*)` and `StrictAntiOn F_slit (Ico θ_* (π/2))`).
    * Spectral sharpness on any slit `(-h, h)` (`h > 0`): for every `η < 8`, there exist
      `θ ∈ (0, π/2)` and `u ∈ C¹(ℝ)` vanishing at `±h` with `0 < ∫_{-h}^h (u')²` such that
      `η * ∫_{-h}^h (u')² < ∫_{-h}^h slitPBDensity h θ x * u(x)² dx`, while for every
      `θ ∈ (0, π/2)` and `u ∈ C¹(ℝ)` vanishing at `±h`,
      `∫_{-h}^h slitPBDensity h θ x * u(x)² dx ≤ 8 * ∫_{-h}^h (u')²`. -/
theorem theorem_2c_canonical_benchmarks_and_sharpness :
    -- Cylinder F_cyl
    (Tendsto F_cyl (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
     Tendsto F_cyl (nhdsWithin 1 (Set.Iio 1)) (nhds 0) ∧
     ∃! s_star : ℝ, s_star ∈ Set.Ioo (0 : ℝ) 1 ∧
       (∀ s ∈ Set.Ioo (0 : ℝ) 1, F_cyl s ≤ F_cyl s_star) ∧
       s_star ∈ Set.Ioo (3 / 4 : ℝ) 1 ∧
       StrictMonoOn F_cyl (Set.Ioc 0 s_star) ∧
       StrictAntiOn F_cyl (Set.Ico s_star 1)) ∧
    -- Slit F_slit
    (Tendsto F_slit (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
     Tendsto F_slit (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) (nhds 0) ∧
     ∃! θ_star : ℝ, θ_star ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) ∧
       (∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), F_slit θ ≤ F_slit θ_star) ∧
       StrictMonoOn F_slit (Set.Ioc 0 θ_star) ∧
       StrictAntiOn F_slit (Set.Ico θ_star (Real.pi / 2))) ∧
    -- Spectral sharpness sup_{θ ∈ (0, π/2)} Λ_PB((-h, h), v_θ) = 8
    (∀ h : ℝ, 0 < h →
      (∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), ∀ u : ℝ → ℝ,
        ContDiff ℝ 1 u → u (-h) = 0 → u h = 0 →
        ∫ x in (-h)..h, slitPBDensity h θ x * (u x) ^ 2 ≤ 8 * ∫ x in (-h)..h, (deriv u x) ^ 2) ∧
      (∀ η : ℝ, η < 8 →
        ∃ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), ∃ u : ℝ → ℝ,
          ContDiff ℝ 1 u ∧ u (-h) = 0 ∧ u h = 0 ∧
          0 < ∫ x in (-h)..h, (deriv u x) ^ 2 ∧
          η * ∫ x in (-h)..h, (deriv u x) ^ 2 < ∫ x in (-h)..h, slitPBDensity h θ x * (u x) ^ 2)) :=
  Proofs.Thm2Benchmarks.theorem_2c_canonical_benchmarks_and_sharpness_proof

/-! ### Theorem 3(a3) (`thm:escape`, part a3) -/

/-- **Theorem 3(a3) (Genuine 2D Periodic Square Lattice Escape, Version 1 `thm:escape`(a3)).**
    Hypotheses: `L > 0`, `ξ ∈ (0, 1)`, `p > 0` (`p = m / z_c²`), and published Troyanov conical
    metric + periodic Green's function data `T : PeriodicLatticeTroyanovInputs L ξ`.
    Conclusions:
    * Uniform convective mismatch bound `B(a) - L₁₂(a)² / L₁₁(a) ≤ T.gradFNormSq` for `0 < a < L / 2`.
    * `β_migr(a) = ξ p ln(L/a) + O_ξ(1)` and `β_migr(a) / (p ln(L/a)) → ξ` as `a → 0⁺`.
    * `β_EK(a) = Θ_{ξ,p}(ln(L/a)) → +∞` and `etaMax (β_EK(a)) → 1` as `a → 0⁺`. -/
theorem theorem_3a3_periodic_lattice_escape
    (L ξ p : ℝ) (hp : 0 < p) (T : PeriodicLatticeTroyanovInputs L ξ) :
    let β_migr := fun a : ℝ => (p / 2) * ((T.L12 a) ^ 2 / T.L11 a) / T.C_oh a
    let β_EK := fun a : ℝ =>
      ((p / 2) * ((T.L12 a) ^ 2 / T.L11 a)) /
      (T.C_oh a + (p / 2) * (T.B_conv a - (T.L12 a) ^ 2 / T.L11 a))
    (∀ a : ℝ, 0 < a → a < L / 2 →
      T.B_conv a - (T.L12 a) ^ 2 / T.L11 a ≤ T.gradFNormSq) ∧
    (∃ C > 0, ∃ δ > 0, ∀ a : ℝ, 0 < a → a < δ →
      |β_migr a - ξ * p * Real.log (L / a)| ≤ C) ∧
    Tendsto (fun a : ℝ => β_migr a / (p * Real.log (L / a))) (nhdsWithin 0 (Set.Ioi 0)) (nhds ξ) ∧
    (∃ c₁ c₂ δ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < δ ∧ ∀ a : ℝ, 0 < a → a < δ →
      c₁ * Real.log (L / a) ≤ β_EK a ∧ β_EK a ≤ c₂ * Real.log (L / a)) ∧
    Tendsto β_EK (nhdsWithin 0 (Set.Ioi 0)) atTop ∧
    Tendsto (fun a : ℝ => etaMax (β_EK a)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
  Proofs.Thm3EscapeA.theorem_3a3_periodic_lattice_escape_proof L ξ p hp T

/-! ### Theorem 3(b) (`thm:escape`, part b) -/

/-- **Theorem 3(b) (3D Zero-Vorticity Spherical Kuwabara Cell Escape, Version 1 `thm:escape`(b)).**
    Part 1 (Unconditional Step 7 global excess-mass integral estimate):
    for any `0 < a < R` with `ℓ = ln(R/a) ≥ 4`, `q = 3 a ℓ - 2 a ln ℓ`, and continuous `v` on
    `[a, R]` satisfying `0 ≤ v(r) - v(R) ≤ q / r` and `q = ∫_a^R e^{v(r)} r² dr`,
    proves `∫_a^R (e^{v(r)} - e^{v(R)}) r² dr ≤ C * e^{v(R)} * R³ / ℓ³` and
    `|e^{v(R)} - 3 q / R³| ≤ C' * (q / R³) / ℓ³` for universal constants `C, C' > 0`.
    Part 2 (Coupled bootstrap & leading-coefficient-1 divergence from `SphericalKuwabaraInputs`):
    for `m > 0`, `z_c > 0`, `K : SphericalKuwabaraInputs m z_c`, proves that
    `β_migr^stag`, `β_migr`, and full coupled `β_EK(m)` all satisfy
    `|β(a) - (m / z_c²) ln(1/a)| ≤ C_m ln(ln(1/a))` for small `a > 0`, hence
    `β(a) / ((m / z_c²) ln(1/a)) → 1`, `β_EK(a) → +∞`, and `etaMax (β_EK(a)) → 1` as `a → 0⁺`. -/
theorem theorem_3b_spherical_kuwabara_escape :
    -- Part 1: Unconditional Step 7 global excess-mass integral bound
    (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (a R : ℝ) (v : ℝ → ℝ),
        0 < a → a < R → 4 ≤ Real.log (R / a) →
        let ℓ := Real.log (R / a)
        let q := 3 * a * ℓ - 2 * a * Real.log ℓ
        ContinuousOn v (Set.Icc a R) →
        (∀ r ∈ Set.Icc a R, 0 ≤ v r - v R ∧ v r - v R ≤ q / r) →
        (∫ r in a..R, Real.exp (v r) * r ^ 2) = q →
        ∫ r in a..R, (Real.exp (v r) - Real.exp (v R)) * r ^ 2 ≤ C₁ * Real.exp (v R) * R ^ 3 / ℓ ^ 3 ∧
        |Real.exp (v R) - 3 * q / R ^ 3| ≤ C₂ * (q / R ^ 3) / ℓ ^ 3) ∧
    -- Part 2: Coupled 3D spherical Kuwabara divergence with leading coefficient 1
    (∀ (m z_c : ℝ) (K : SphericalKuwabaraInputs m z_c),
      let p := m / z_c ^ 2
      let β_stag := fun a : ℝ => (p / 2) * (K.L12_stag a) ^ 2 / (K.L11_0 a * K.C_oh_true a)
      let β_migr := fun a : ℝ => (p / 2) * (K.L12_true a) ^ 2 / (K.L11_true a * K.C_oh_true a)
      let β_EK := fun a : ℝ =>
        (K.L12_true a) ^ 2 / (K.L11_true a * K.L22_true a - (K.L12_true a) ^ 2)
      (∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ a : ℝ, 0 < a → a < δ →
        |β_stag a - p * Real.log (1 / a)| ≤ C * Real.log (Real.log (1 / a)) ∧
        |β_migr a - p * Real.log (1 / a)| ≤ C * Real.log (Real.log (1 / a)) ∧
        |β_EK a - p * Real.log (1 / a)| ≤ C * Real.log (Real.log (1 / a))) ∧
      Tendsto (fun a : ℝ => β_stag a / (p * Real.log (1 / a))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧
      Tendsto (fun a : ℝ => β_migr a / (p * Real.log (1 / a))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧
      Tendsto (fun a : ℝ => β_EK a / (p * Real.log (1 / a))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧
      Tendsto β_EK (nhdsWithin 0 (Set.Ioi 0)) atTop ∧
      Tendsto (fun a : ℝ => etaMax (β_EK a)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)) :=
  Proofs.Thm3EscapeB.theorem_3b_spherical_kuwabara_escape_proof

/-! ### Theorem 4(a) (`thm:slip_steric`, part a) -/

/-- **Theorem 4(a) (Exact 3D Robin–Hardy–Green Navier Slip Law & 1D Plug-Flow Attainment,
    Version 1 `thm:slip_steric`(a)).**
    Part 1 (3D slip composition & axial unconditional bound):
    for any `d : ℕ`, `Ω ⊆ ℝ^d`, `I : NavierSlip3DInputs d Ω`, setting `b_eff = (b⁻¹ - κ_max)⁻¹`:
    `∫_Ω W_PB ‖u‖² ≤ (Λ0_scal + b_eff * S_eff) * Φ_slip_dimless` (and when `κ_max = 0` in axial
    ducts, `b_eff = b` unconditionally for all `b > 0`); plus uniform-potential symmetric-salt
    comparison `cosh t - 1 ≤ sinh t` for `t ≥ 0`.
    Part 2 (Unconditional 1D counter-ion slit plug-flow attainment):
    on `(-1, 1)` with `B = b / h > 0`, `θ ∈ (0, π/2)`, `h / ℓ_GC = θ tan θ`,
    exact `intervalIntegral` formulas for `L₁₁(B) = (2/3)(1 + 3 B)`, `C_oh(θ) = 4 θ tan θ`,
    `L₁₂(B, θ) = 4 θ tan θ (B + I₁(θ) / (θ² tan θ))` with `0 < I₁(θ) / (θ² tan θ) < 1/2`,
    exact convective mismatch `Δ_conv / C_oh ≤ θ⁶ / (8 cos⁸ θ)` uniformly in `B > 0`,
    uniform limit `β_migr(B, θ) / (p B θ tan θ) → 1` as `B → ∞`, and joint attainment
    `β_EK(B, θ) / (p B θ tan θ) → 1` as `B → ∞, θ → 0⁺`. -/
theorem theorem_4a_navier_slip :
    -- Part 1: 3D Robin-Hardy-Green slip Rayleigh bound + axial + sym-salt comparison
    (∀ {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (I : NavierSlip3DInputs d Ω),
      let b_eff := (I.b⁻¹ - I.κ_max)⁻¹
      0 < b_eff ∧
      ∫ x in Ω, I.W_PB x * ‖I.u x‖ ^ 2 ≤ (I.Λ0_scal + b_eff * I.S_eff) * I.Φ_slip_dimless) ∧
    (∀ b : ℝ, 0 < b → (b⁻¹ - 0)⁻¹ = b) ∧
    (∀ t : ℝ, 0 ≤ t → Real.cosh t - 1 ≤ Real.sinh t) ∧
    -- Part 2: Unconditional 1D slit plug-flow attainment (migration & full β_EK)
    (∀ (B θ : ℝ), 0 < B → θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) →
      let uP := fun x : ℝ => (1 / 2 : ℝ) * (1 - x ^ 2) + B
      let w := fun x : ℝ => 2 * θ ^ 2 / (Real.cos (θ * x)) ^ 2
      let L11 := ∫ x in (-1 : ℝ)..1, uP x
      let C_oh := ∫ x in (-1 : ℝ)..1, w x
      let L12 := ∫ x in (-1 : ℝ)..1, w x * uP x
      let yθ := I1_slit θ / (θ ^ 2 * Real.tan θ)
      L11 = (2 / 3 : ℝ) * (1 + 3 * B) ∧
      C_oh = 4 * θ * Real.tan θ ∧
      L12 = 4 * θ * Real.tan θ * (B + yθ) ∧
      0 < yθ ∧ yθ < 1 / 2 ∧
      (∫ x in (-1 : ℝ)..1, (2 * θ * (Real.tan (θ * x) - x * Real.tan θ)) ^ 2) / C_oh ≤
        θ ^ 6 / (8 * (Real.cos θ) ^ 8)) ∧
    (∀ p : ℝ, 0 < p → ∀ ε : ℝ, 0 < ε →
      ∃ B₀ θ₀ : ℝ, 0 < B₀ ∧ 0 < θ₀ ∧ θ₀ < Real.pi / 2 ∧
        ∀ B θ : ℝ, B₀ ≤ B → θ ∈ Set.Ioo 0 θ₀ →
          let yθ := I1_slit θ / (θ ^ 2 * Real.tan θ)
          let L11 := (2 / 3 : ℝ) * (1 + 3 * B)
          let C_oh := 4 * θ * Real.tan θ
          let L12 := 4 * θ * Real.tan θ * (B + yθ)
          let Δ_conv := ∫ x in (-1 : ℝ)..1, (2 * θ * (Real.tan (θ * x) - x * Real.tan θ)) ^ 2
          let β_migr := (p / 2) * (L12 ^ 2 / L11) / C_oh
          let β_EK_lb := ((p / 2) * (L12 ^ 2 / L11)) / (C_oh + (p / 2) * Δ_conv)
          |β_migr / (p * B * θ * Real.tan θ) - 1| < ε ∧
          |β_EK_lb / (p * B * θ * Real.tan θ) - 1| < ε) :=
  Proofs.Thm4SlipSteric.theorem_4a_navier_slip_proof

/-! ### Theorem 4(b) (`thm:slip_steric`, part b) -/

/-- **Theorem 4(b) (Two-Regime Bikerman Steric-Crowding Law, Version 1 `thm:slip_steric`(b1–b3)).**
    * (b1) Steric Poincaré ceiling: for any `c_max > 0` (`α_s = c_max⁻¹`), `λ₁_Stokes ≥ λ₁_Dir > 0`,
      and `∫_Ω ‖u‖² ≤ λ₁_Stokes⁻¹ ∫_Ω |∇u|²`, proves
      `∫_Ω bikermanDensity c_max⁻¹ (v x) * ‖u x‖² ≤ (c_max / λ₁_Stokes) ∫_Ω |∇u|²` and
      `c_max / λ₁_Stokes ≤ c_max / λ₁_Dir`.
    * (b2) Sub-saturation comparison (`0 ≤ α_s e^v ≤ θ` implies `e^{v - ln(1+θ)} ≤ bikermanDensity α_s v`)
      and ultra-high-voltage slit steric thickening: on `(-h, h)` (`h > 0`), any `C²` solution of
      `v'' = bikermanDensity c_max⁻¹ v` with `v(±h) = v_w` obeys `v(x) ≥ v_w - (1/2) c_max (h² - x²)`,
      and in the uniform-fill limit `v_w - (1/2) c_max h² - ln c_max → +∞`,
      `β_migr / (m / z_c²) → (1/6) c_max h²`.
    * (b3) Displaced shear-plane cap (proved unconditionally via 1D barrier comparison on
      `(-ℓ_eff, s_m]` and trigonometric Hardy!): for any `0 < a_eff < R` (`ℓ_eff = ln(R / a_eff) > 0`),
      `θ ∈ [0, 1)`, and `C²` Bikerman solution `w'' = e^w / (1 + α_s e^v)` with `α_s e^v ≤ θ` and
      `w'(0) = 2`, any `C¹` `f` with `f(-ℓ_eff) = 0` obeys
      `∫_{-ℓ_eff}^0 n_w(s) f(s)² ds ≤ (2 ℓ_eff + 8 (1 + θ)) ∫_{-ℓ_eff}^0 (f'(s))² ds`.
      Conversely, in the two-region exclusion-shell cell (`0 < a < a_eff < R`, fixed mobile line
      charge `2 ξ > 0` on `[a_eff, R]`), exact integration proves `β_EK(a) = Θ_{ξ,p}(ln(a_eff / a)) → +∞`
      as `a → 0⁺`. Finally, on the critical Manning profile `e^{v(a)} = 2 / (a² (1 + ℓ)²)`,
      `α_s e^{v(a)} = a_ion³ / (2 π z_c² ℓ_B a² (1 + ℓ)²)`. -/
theorem theorem_4b_bikerman_steric :
    -- (b1) Steric Poincare ceiling
    (∀ {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (c_max lam1_stokes lam1_dir : ℝ),
      MeasurableSet Ω → 0 < c_max → 0 < lam1_dir → lam1_dir ≤ lam1_stokes →
      ∀ (v : EuclideanSpace ℝ (Fin d) → ℝ)
        (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (gradUNormSq : EuclideanSpace ℝ (Fin d) → ℝ),
        IntegrableOn (fun x => ‖u x‖ ^ 2) Ω volume →
        IntegrableOn (fun x => bikermanDensity c_max⁻¹ (v x) * ‖u x‖ ^ 2) Ω volume →
        IntegrableOn gradUNormSq Ω volume →
        (∀ x ∈ Ω, 0 ≤ gradUNormSq x) →
        ∫ x in Ω, ‖u x‖ ^ 2 ≤ lam1_stokes⁻¹ * ∫ x in Ω, gradUNormSq x →
        ∫ x in Ω, bikermanDensity c_max⁻¹ (v x) * ‖u x‖ ^ 2 ≤
          (c_max / lam1_stokes) * ∫ x in Ω, gradUNormSq x ∧
        c_max / lam1_stokes ≤ c_max / lam1_dir) ∧
    -- (b2) Sub-saturation comparison + ultra-high-voltage slit thickening
    (∀ (v α_s θ : ℝ), 0 ≤ α_s → 0 ≤ θ → α_s * Real.exp v ≤ θ →
      Real.exp (v - Real.log (1 + θ)) ≤ bikermanDensity α_s v) ∧
    (∀ (h c_max : ℝ), 0 < h → 0 < c_max →
      (∀ (v_w : ℝ) (v dv : ℝ → ℝ),
        (∀ x ∈ Set.Icc (-h) h, HasDerivAt v (dv x) x) →
        (∀ x ∈ Set.Icc (-h) h, HasDerivAt dv (bikermanDensity c_max⁻¹ (v x)) x) →
        v (-h) = v_w → v h = v_w →
        ∀ x ∈ Set.Icc (-h) h, v_w - (1 / 2) * c_max * (h ^ 2 - x ^ 2) ≤ v x) ∧
      (∀ (v_fam : ℕ → ℝ → ℝ) (v_w : ℕ → ℝ),
        Tendsto (fun n => v_w n - (1 / 2) * c_max * h ^ 2 - Real.log c_max) atTop atTop →
        (∀ n, ContinuousOn (v_fam n) (Set.Icc (-h) h)) →
        (∀ n, ∀ x ∈ Set.Icc (-h) h, v_w n - (1 / 2) * c_max * (h ^ 2 - x ^ 2) ≤ v_fam n x) →
        let L11 := (2 / 3 : ℝ) * h ^ 3
        let L12 := fun n => ∫ x in (-h)..h,
          bikermanDensity c_max⁻¹ (v_fam n x) * ((1 / 2 : ℝ) * (h ^ 2 - x ^ 2))
        let C_oh := fun n => ∫ x in (-h)..h, bikermanDensity c_max⁻¹ (v_fam n x)
        Tendsto (fun n => (1 / 2 : ℝ) * (L12 n) ^ 2 / (L11 * C_oh n)) atTop
          (nhds ((1 / 6 : ℝ) * c_max * h ^ 2)))) ∧
    -- (b3) Displaced shear-plane cap + exclusion-shell escape + Manning surface saturation
    (∀ (ℓ_eff θ : ℝ), 0 < ℓ_eff → 0 ≤ θ → θ < 1 →
      ∀ (w dw nw : ℝ → ℝ),
        (∀ s ∈ Set.Icc (-ℓ_eff) 0, HasDerivAt w (dw s) s) →
        (∀ s ∈ Set.Icc (-ℓ_eff) 0, HasDerivAt dw (nw s) s) →
        (∀ s ∈ Set.Icc (-ℓ_eff) 0, Real.exp (w s) / (1 + θ) ≤ nw s ∧ nw s ≤ Real.exp (w s)) →
        ContinuousOn nw (Set.Icc (-ℓ_eff) 0) →
        dw 0 = 2 →
        ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → f (-ℓ_eff) = 0 →
        ∫ s in (-ℓ_eff)..(0 : ℝ), nw s * (f s) ^ 2 ≤
          (2 * ℓ_eff + 8 * (1 + θ)) * ∫ s in (-ℓ_eff)..(0 : ℝ), (deriv f s) ^ 2) ∧
    (∀ (a_eff R ξ p : ℝ) (n : ℝ → ℝ),
      0 < a_eff → a_eff < R → 0 < ξ → 0 < p →
      ContinuousOn n (Set.Icc a_eff R) →
      (∀ r ∈ Set.Icc a_eff R, 0 ≤ n r) →
      (∫ r in a_eff..R, r * n r) = 2 * ξ →
      let uP := fun a r : ℝ => (R ^ 2 / 2) * Real.log (r / a) - (r ^ 2 - a ^ 2) / 4
      let L11 := fun a : ℝ => ∫ r in a..R, r * uP a r
      let L12 := fun a : ℝ => ∫ r in a_eff..R, r * n r * uP a r
      let E_outer := ∫ r in a_eff..R,
        (1 / r) * ((∫ τ in r..R, τ * n τ) - (2 * ξ / R ^ 2) * (R ^ 2 - r ^ 2)) ^ 2
      let BA_ub := fun a : ℝ => (ξ ^ 2 * (a_eff ^ 4 - a ^ 4)) / R ^ 4 + E_outer
      let β_EK_lb := fun a : ℝ =>
        ((p / 2) * ((L12 a) ^ 2 / L11 a)) / (2 * ξ + (p / 2) * BA_ub a)
      ∃ c₁ c₂ δ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < δ ∧ δ < a_eff ∧
        (∀ a : ℝ, 0 < a → a < δ →
          c₁ * Real.log (a_eff / a) ≤ β_EK_lb a ∧ β_EK_lb a ≤ c₂ * Real.log (a_eff / a)) ∧
        Tendsto β_EK_lb (nhdsWithin 0 (Set.Ioi 0)) atTop ∧
        Tendsto (fun a => etaMax (β_EK_lb a)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)) ∧
    (∀ (a_ion z_c ℓ_B a ℓ : ℝ),
      z_c ≠ 0 → ℓ_B ≠ 0 → a ≠ 0 → 1 + ℓ ≠ 0 →
      (a_ion ^ 3 / (4 * Real.pi * z_c ^ 2 * ℓ_B)) * (2 / (a ^ 2 * (1 + ℓ) ^ 2)) =
        a_ion ^ 3 / (2 * Real.pi * z_c ^ 2 * ℓ_B * a ^ 2 * (1 + ℓ) ^ 2)) :=
  Proofs.Thm4SlipSteric.theorem_4b_bikerman_steric_proof

/-! ### Theorem 5 (`thm:onsager3x3`) -/

/-- **Theorem 5 (Exact 3D `3×3` Onsager Matrix, Löwner Sandwich, and Electroviscous Laws,
    Version 1 `thm:onsager3x3`, parts (a)–(d) and axial Kuwabara extension).**
    Hypotheses: `S : Onsager3x3System` (representing either a 3D no-slip domain with `γ`
    or an axial Kuwabara cell `V_a` with `γ^mix`).
    Conclusions:
    * (a) `β_DO ≤ β_{3×3}^{mech} ≤ S.γ`, `β_EK ≤ β_{3×3}^{mech} ≤ S.γ`, and
      `etaMax β_DO ≤ etaMax β_{3×3}^{mech} ≤ etaMax S.γ`.
    * (b) Exact 2×2 Löwner matrix sandwich in `Matrix.PosSemidef`:
      `Matrix.PosSemidef (M_ee - M_ee^{(0)})` and
      `Matrix.PosSemidef ((1 + S.γ) • M_ee^{(0)} - M_ee)`.
    * (c) Exact 3D electroviscous retardation ceiling:
      `L11^{(0)} / (1 + S.γ) ≤ L11^open ≤ L11 ≤ L11^{(0)}` and
      `L11^{(0)} / L11^open ≤ 1 + S.γ`.
    * (d) Zero-pressure dissipation bound: for every `(ΔV, Δμ_s)` at `ΔP = 0` with
      `Φ_v + C_ex = 0`, `C_ex² ≤ S.γ Φ_v Φ_d`, `0 ≤ Φ_v`, `0 ≤ Φ_d`, we have `Φ_v ≤ S.γ Φ_d`. -/
theorem theorem_5_onsager_3x3_laws (S : Onsager3x3System) :
    let β_DO := S.L13 ^ 2 / (S.L11 * S.L33 - S.L13 ^ 2)
    let β_EK := S.L12 ^ 2 / (S.L11 * S.L22 - S.L12 ^ 2)
    let β_mech := beta3x3Mech S.L11 S.L22 S.L23 S.L33 S.L12 S.L13
    let M_ee := symMat2 S.L22 S.L23 S.L33
    let M_ee_0 := symMat2 S.L22_0 S.L23_0 S.L33_0
    let L11_open := S.L11 - quadInv2 S.L22 S.L23 S.L33 S.L12 S.L13
    -- (a) Joint net & PRO/DO ceiling
    (β_DO ≤ β_mech ∧ β_EK ≤ β_mech ∧ β_mech ≤ S.γ ∧
     etaMax β_DO ≤ etaMax β_mech ∧ etaMax β_mech ≤ etaMax S.γ) ∧
    -- (b) 2×2 Löwner matrix sandwich
    ((M_ee - M_ee_0).PosSemidef ∧ ((1 + S.γ) • M_ee_0 - M_ee).PosSemidef) ∧
    -- (c) 3D electroviscous retardation ceiling
    (S.L11_0 / (1 + S.γ) ≤ L11_open ∧ L11_open ≤ S.L11 ∧ S.L11 ≤ S.L11_0 ∧
     S.L11_0 / L11_open ≤ 1 + S.γ) ∧
    -- (d) Zero-pressure hydrodynamic dissipation bound
    (∀ Φ_v Φ_d C_ex : ℝ, 0 ≤ Φ_v → 0 ≤ Φ_d →
      Φ_v + C_ex = 0 → C_ex ^ 2 ≤ S.γ * Φ_v * Φ_d → Φ_v ≤ S.γ * Φ_d) :=
  Proofs.Thm5Onsager.theorem_5_onsager_3x3_laws_proof S

end ElectrokineticTransportLaw
