-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ElectrokineticTransportLaw.ChallengeDefs
public import Mathlib.Tactic

/-!
# Theorem 1 & Corollary 1 — Exact 3D PNP–Stokes Power–Efficiency Law & Straight-Channel Extension

Complete Mathlib v4.37.1 proofs of:
1. `theorem_1_master_power_law_proof`:
   * Bulk-salt cancellation on real `MeasureTheory` integrals (`∑ c̄_i ∫ ⟨u, ∇δμ_i⟩ = 0`).
   * Combined species + spatial `L²(Ω)` Cauchy–Schwarz via the quadratic discriminant
     `2 t C ≤ t² A + Φ_diff` (`∀ t : ℝ`).
   * Exact pointwise weight identities in `(R-Sym)` (equal or unequal `D_+, D_- > 0`) and `(R-Ctr)`.
   * Exact 1D efficiency maximization and `2×2` SPD Onsager load attainment proving `β_EK ≤ γ`
     and `η(β_EK) ≤ η(γ)`.
2. `corollary_1_straight_channel_asymmetric_proof`:
   * Real-integral `H⁻¹` bound `|L₁₂| ≤ √(μ γ_asym L₂₂^migr) √(∫ |∇u_P|²)`.
   * Energy Cauchy–Schwarz `L₁₂² ≤ L₁₁ L₂₂^conv` and ordering `β_EK ≤ β_migr ≤ γ_asym`.
   * Pointwise `(R-Sym)` comparison `ρ₀²/σ_cond ≤ (μ m_amb / (2 z²)) W_PB_sym` and `(R-Ctr)` equality.
   * Exact binary counter-ion-dominated formula and `r → 0⁺` limit `1`.
-/

@[expose] public section

namespace ElectrokineticTransportLaw.Proofs.Thm1Master

open MeasureTheory Filter Topology

/-- Quadratic-discriminant helper: if `2 t C ≤ t² A + B` for all `t : ℝ` with `A, B ≥ 0`,
    then `C² ≤ A * B`. -/
private lemma sq_le_mul_of_quad_bound {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ t : ℝ, 2 * t * C ≤ t ^ 2 * A + B) : C ^ 2 ≤ A * B := by
  by_cases hA0 : A = 0
  · subst hA0
    have hC0 : C = 0 := by
      by_contra hne
      have h1 := h ((B + 1) / (2 * C))
      have hmul : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by field_simp [hne]
      linarith
    rw [hC0]; simp
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have h1 := h (C / A)
    have h2 : 2 * (C / A) * C = 2 * (C ^ 2 / A) := by ring
    have h3 : (C / A) ^ 2 * A = C ^ 2 / A := by field_simp [ne_of_gt hApos]
    rw [h2, h3] at h1
    have h4 : C ^ 2 / A ≤ B := by linarith
    have h5 := (div_le_iff₀ hApos).mp h4
    linarith

/-- Pointwise inner-product Young inequality: for `b > 0`,
    `2 t (a ⟨u, g⟩) ≤ t² (a² / b) ‖u‖² + b ‖g‖²`. -/
private lemma pointwise_young_inner {d : ℕ} (a b t : ℝ) (hb : 0 < b)
    (u g : EuclideanSpace ℝ (Fin d)) :
    2 * t * (a * inner ℝ u g) ≤ t ^ 2 * (a ^ 2 / b * ‖u‖ ^ 2) + b * ‖g‖ ^ 2 := by
  have habs : |inner ℝ u g| ≤ ‖u‖ * ‖g‖ := abs_real_inner_le_norm u g
  have h1 : t * (a * inner ℝ u g) ≤ |t * a| * (‖u‖ * ‖g‖) := by
    calc t * (a * inner ℝ u g) = (t * a) * inner ℝ u g := by ring
      _ ≤ |(t * a) * inner ℝ u g| := le_abs_self _
      _ = |t * a| * |inner ℝ u g| := abs_mul _ _
      _ ≤ |t * a| * (‖u‖ * ‖g‖) := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
  have hsq : 0 ≤ (|t * a| * ‖u‖ / Real.sqrt b - Real.sqrt b * ‖g‖) ^ 2 := sq_nonneg _
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hsb2 : Real.sqrt b ^ 2 = b := Real.sq_sqrt (le_of_lt hb)
  have hexp : (|t * a| * ‖u‖ / Real.sqrt b - Real.sqrt b * ‖g‖) ^ 2 =
      t ^ 2 * (a ^ 2 / b * ‖u‖ ^ 2) + b * ‖g‖ ^ 2 - 2 * (|t * a| * (‖u‖ * ‖g‖)) := by
    have hta2 : |t * a| ^ 2 = t ^ 2 * a ^ 2 := by rw [sq_abs]; ring
    field_simp [ne_of_gt hsb, ne_of_gt hb]
    rw [hsb2]
    calc (|t * a| * ‖u‖ - b * ‖g‖) ^ 2 * b
        = (|t * a| ^ 2 * ‖u‖ ^ 2 + b ^ 2 * ‖g‖ ^ 2 - 2 * |t * a| * ‖u‖ * ‖g‖ * b) * b := by ring
      _ = (t ^ 2 * a ^ 2 * ‖u‖ ^ 2 + b ^ 2 * ‖g‖ ^ 2 - 2 * |t * a| * ‖u‖ * ‖g‖ * b) * b := by rw [hta2]
      _ = b * (t ^ 2 * a ^ 2 * ‖u‖ ^ 2 + ‖g‖ ^ 2 * b ^ 2 - |t * a| * ‖u‖ * ‖g‖ * b * 2) := by ring
  linarith

/-- Exact unequal-diffusivity symmetric `z:z` weight identity. -/
private lemma sym_weight_eq (P : SymElectrolyteParams) (ψ : ℝ) :
    let cp := P.c_inf * Real.exp (-P.z * ψ)
    let cm := P.c_inf * Real.exp (P.z * ψ)
    (P.kBT / P.Dp) * ((cp - P.c_inf) ^ 2 / cp) +
    (P.kBT / P.Dm) * ((cm - P.c_inf) ^ 2 / cm) =
    (P.μ * P.mAmb / (2 * P.z ^ 2)) * (2 * P.κ ^ 2 * (Real.cosh (P.z * ψ) - 1)) := by
  dsimp only
  have hc : P.c_inf ≠ 0 := ne_of_gt P.hc_inf
  have hep : Real.exp (P.z * ψ) ≠ 0 := Real.exp_ne_zero _
  have hem : Real.exp (-P.z * ψ) ≠ 0 := Real.exp_ne_zero _
  have hprod : Real.exp (P.z * ψ) * Real.exp (-P.z * ψ) = 1 := by
    rw [← Real.exp_add]; have : P.z * ψ + -P.z * ψ = 0 := by ring
    rw [this, Real.exp_zero]
  have ht1 : (P.c_inf * Real.exp (-P.z * ψ) - P.c_inf) ^ 2 / (P.c_inf * Real.exp (-P.z * ψ)) =
      2 * P.c_inf * (Real.cosh (P.z * ψ) - 1) := by
    rw [Real.cosh_eq]; field_simp [hc, hem]
    have h1 : Real.exp (-P.z * ψ) * Real.exp (P.z * ψ) = 1 := by linarith
    have h2 : Real.exp (-(P.z * ψ)) = Real.exp (-P.z * ψ) := by congr 1; ring
    rw [h2]; nlinarith [hprod, h1]
  have ht2 : (P.c_inf * Real.exp (P.z * ψ) - P.c_inf) ^ 2 / (P.c_inf * Real.exp (P.z * ψ)) =
      2 * P.c_inf * (Real.cosh (P.z * ψ) - 1) := by
    rw [Real.cosh_eq]; field_simp [hc, hep]
    have h2 : Real.exp (-(P.z * ψ)) = Real.exp (-P.z * ψ) := by congr 1; ring
    rw [h2]; nlinarith [hprod]
  rw [ht1, ht2]
  unfold SymElectrolyteParams.mAmb mElectrolyte Damb
  have hε := ne_of_gt P.hε
  have hkBT := ne_of_gt P.hkBT
  have he := ne_of_gt P.he
  have hμ := ne_of_gt P.hμ
  have hz := ne_of_gt P.hz
  have hDp := ne_of_gt P.hDp
  have hDm := ne_of_gt P.hDm
  have hDpDm : P.Dp + P.Dm ≠ 0 := ne_of_gt (add_pos P.hDp P.hDm)
  rw [P.hκ_sq]
  field_simp [hε, hkBT, he, hμ, hz, hDp, hDm, hDpDm]
  ring

/-- Exact counter-ion `(R-Ctr)` weight identity. -/
private lemma ctr_weight_eq (P : CtrElectrolyteParams) (v : ℝ) :
    let c0 := (P.ε * P.kBT / (P.z_c ^ 2 * P.e ^ 2)) * Real.exp v
    (P.kBT / P.D_c) * c0 = (P.μ * P.mVal / (2 * P.z_c ^ 2)) * Real.exp v := by
  dsimp only
  unfold CtrElectrolyteParams.mVal mElectrolyte
  have hμ := ne_of_gt P.hμ
  have he := ne_of_gt P.he
  have hz := ne_of_gt P.hz_c
  have hDc := ne_of_gt P.hD_c
  field_simp [hμ, he, hz, hDc]

/-- Core 1D efficiency optimization: `(√γ t - t²) / (1 + √γ t) ≤ etaMax γ`. -/
private lemma efficiency_le_etaMax_1 (γ t : ℝ) (hγ : 0 < γ) (ht : 0 ≤ t) :
    (Real.sqrt γ * t - t ^ 2) / (1 + Real.sqrt γ * t) ≤ etaMax γ := by
  unfold etaMax
  have hsqγ_pos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ
  have hsq1γ_pos : 0 < Real.sqrt (1 + γ) := Real.sqrt_pos.mpr (by linarith)
  have hden1 : 0 < 1 + Real.sqrt γ * t := by positivity
  have hden2 : 0 < Real.sqrt (1 + γ) + 1 := by linarith
  rw [div_le_div_iff₀ hden1 hden2]
  have hsqγ2 : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt (le_of_lt hγ)
  have hsq1γ2 : Real.sqrt (1 + γ) ^ 2 = 1 + γ := Real.sq_sqrt (by linarith)
  have hdiff :
      (Real.sqrt (1 + γ) - 1) * (1 + Real.sqrt γ * t) -
      (Real.sqrt γ * t - t ^ 2) * (Real.sqrt (1 + γ) + 1) =
      (Real.sqrt (1 + γ) + 1) * (t - (Real.sqrt (1 + γ) - 1) / Real.sqrt γ) ^ 2 := by
    field_simp [ne_of_gt hsqγ_pos]
    nlinarith [hsqγ2, hsq1γ2]
  have hnn : 0 ≤ (Real.sqrt (1 + γ) + 1) * (t - (Real.sqrt (1 + γ) - 1) / Real.sqrt γ) ^ 2 := by
    positivity
  linarith

private lemma etaMax_le_iff_1 (β₁ β₂ : ℝ) (h1 : 0 ≤ β₁) (h2 : 0 ≤ β₂) :
    etaMax β₁ ≤ etaMax β₂ ↔ β₁ ≤ β₂ := by
  unfold etaMax
  have hs1 : 0 < Real.sqrt (1 + β₁) := Real.sqrt_pos.mpr (by linarith)
  have hs2 : 0 < Real.sqrt (1 + β₂) := Real.sqrt_pos.mpr (by linarith)
  have hd1 : 0 < Real.sqrt (1 + β₁) + 1 := by linarith
  have hd2 : 0 < Real.sqrt (1 + β₂) + 1 := by linarith
  rw [div_le_div_iff₀ hd1 hd2]
  constructor
  · intro h
    have hsq : Real.sqrt (1 + β₁) ≤ Real.sqrt (1 + β₂) := by linarith
    have h12 : 1 + β₁ ≤ 1 + β₂ := by
      have := mul_self_le_mul_self (le_of_lt hs1) hsq
      rwa [Real.mul_self_sqrt (by linarith), Real.mul_self_sqrt (by linarith)] at this
    linarith
  · intro h
    have hsq : Real.sqrt (1 + β₁) ≤ Real.sqrt (1 + β₂) := Real.sqrt_le_sqrt (by linarith)
    linarith

private lemma power_eff_bound_1 (P_in P_out Φ_v Φ_d C γ : ℝ)
    (hγ : 0 < γ) (hΦv : 0 < Φ_v) (hΦd : 0 ≤ Φ_d) (hPin : 0 < P_in)
    (h_stokes : P_in = Φ_v + C) (h_np : P_out = C - Φ_d) (h_cs : C ^ 2 ≤ γ * Φ_v * Φ_d) :
    P_out / P_in ≤ etaMax γ := by
  have hC_le : C ≤ Real.sqrt (γ * Φ_v * Φ_d) := by
    have hnn : 0 ≤ γ * Φ_v * Φ_d := by positivity
    nlinarith [Real.sq_sqrt hnn, Real.sqrt_nonneg (γ * Φ_v * Φ_d)]
  have hsqrt_split : Real.sqrt (γ * Φ_v * Φ_d) = Real.sqrt γ * Real.sqrt (Φ_d / Φ_v) * Φ_v := by
    have h1 : γ * Φ_v * Φ_d = γ * (Φ_d / Φ_v) * Φ_v ^ 2 := by field_simp [ne_of_gt hΦv]
    rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_mul (le_of_lt hγ), Real.sqrt_sq (le_of_lt hΦv)]
  set t := Real.sqrt (Φ_d / Φ_v)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hΦd_eq : Φ_d = t ^ 2 * Φ_v := by
    rw [Real.sq_sqrt (by positivity)]; field_simp [ne_of_gt hΦv]
  have hC_le' : C ≤ Real.sqrt γ * t * Φ_v := by linarith
  have hden_pos : 0 < Φ_v + Real.sqrt γ * t * Φ_v := by positivity
  have hstep1 : P_out / P_in ≤ (Real.sqrt γ * t * Φ_v - Φ_d) / (Φ_v + Real.sqrt γ * t * Φ_v) := by
    rw [h_stokes, h_np, div_le_div_iff₀ (by linarith) hden_pos]
    nlinarith
  have hstep2 : (Real.sqrt γ * t * Φ_v - Φ_d) / (Φ_v + Real.sqrt γ * t * Φ_v) =
      (Real.sqrt γ * t - t ^ 2) / (1 + Real.sqrt γ * t) := by
    rw [hΦd_eq]
    have hne1 : 1 + Real.sqrt γ * t ≠ 0 := by positivity
    have hne2 : Φ_v + Real.sqrt γ * t * Φ_v ≠ 0 := ne_of_gt hden_pos
    rw [div_eq_div_iff hne2 hne1]; ring
  calc P_out / P_in
      ≤ (Real.sqrt γ * t * Φ_v - Φ_d) / (Φ_v + Real.sqrt γ * t * Φ_v) := hstep1
    _ = (Real.sqrt γ * t - t ^ 2) / (1 + Real.sqrt γ * t) := hstep2
    _ ≤ etaMax γ := efficiency_le_etaMax_1 γ t hγ ht

/-- From loadwise `Q ΔP = Φ_v + C`, `-I ΔV = C - Φ_d`, `C² ≤ γ Φ_v Φ_d` for every `(ΔP, ΔV)`,
    deduce `β_EK ≤ γ` and `η(β_EK) ≤ η(γ)` for any 2×2 SPD Onsager matrix `L`. -/
private lemma onsager2x2_beta_le_gamma (L : Onsager2x2) (γ : ℝ) (hγ : 0 ≤ γ)
    (hload : ∀ ΔP ΔV : ℝ,
      let Q := L.L11 * ΔP + L.L12 * ΔV
      let I := L.L12 * ΔP + L.L22 * ΔV
      ∃ Φ_v Φ_d C : ℝ,
        0 ≤ Φ_v ∧ 0 ≤ Φ_d ∧ Q * ΔP = Φ_v + C ∧ Φ_d = C + I * ΔV ∧ C ^ 2 ≤ γ * Φ_v * Φ_d) :
    betaEK L.L11 L.L12 L.L22 ≤ γ ∧ etaMax (betaEK L.L11 L.L12 L.L22) ≤ etaMax γ := by
  have hβ_nn : 0 ≤ betaEK L.L11 L.L12 L.L22 :=
    div_nonneg (sq_nonneg _) (le_of_lt L.hdet)
  have hmain : betaEK L.L11 L.L12 L.L22 ≤ γ := by
    by_cases h12 : L.L12 = 0
    · simp only [betaEK, h12]; norm_num; exact hγ
    · set β := betaEK L.L11 L.L12 L.L22
      have h12sq : 0 < L.L12 ^ 2 := sq_pos_of_ne_zero h12
      have hβ_pos : 0 < β := div_pos h12sq L.hdet
      have h1β_pos : 0 < 1 + β := by linarith
      have hsq_pos : 0 < Real.sqrt (1 + β) := Real.sqrt_pos.mpr h1β_pos
      set α := Real.sqrt (1 + β) / (1 + Real.sqrt (1 + β))
      have hα_pos : 0 < α := by positivity
      have hα_lt1 : α < 1 := by
        dsimp only [α]; rw [div_lt_one (by linarith)]; linarith
      set ΔV := -α * L.L12 / L.L22
      obtain ⟨Φ_v, Φ_d, C, hΦv_nn, hΦd_nn, hstokes, hnp, hcs⟩ := hload 1 ΔV
      have hPin_eq : (L.L11 * 1 + L.L12 * ΔV) * 1 = L.L11 - α * (L.L12 ^ 2 / L.L22) := by
        dsimp only [ΔV]; field_simp [ne_of_gt L.hL22]; ring
      have hPout_eq : -((L.L12 * 1 + L.L22 * ΔV) * ΔV) = α * (1 - α) * (L.L12 ^ 2 / L.L22) := by
        dsimp only [ΔV]; field_simp [ne_of_gt L.hL22]; ring
      have hq_pos : 0 < L.L12 ^ 2 / L.L22 := div_pos h12sq L.hL22
      have hschur : 0 < L.L11 - L.L12 ^ 2 / L.L22 := by
        have hmul : (L.L11 - L.L12 ^ 2 / L.L22) * L.L22 = L.L11 * L.L22 - L.L12 ^ 2 := by
          field_simp [ne_of_gt L.hL22]
        nlinarith [L.hdet, L.hL22]
      have hPin_pos : 0 < L.L11 - α * (L.L12 ^ 2 / L.L22) := by nlinarith
      have hPout_pos : 0 < α * (1 - α) * (L.L12 ^ 2 / L.L22) := by
        have : 0 < 1 - α := by linarith
        positivity
      by_cases hγ0 : γ = 0
      · rw [hγ0, zero_mul, zero_mul] at hcs
        have hC0 : C = 0 := by nlinarith [sq_nonneg C]
        linarith
      · have hγ_pos : 0 < γ := lt_of_le_of_ne hγ (Ne.symm hγ0)
        have hC_pos : 0 < C := by linarith
        have hΦv_pos : 0 < Φ_v := by
          by_contra hle
          have h0 : Φ_v = 0 := le_antisymm (not_lt.mp hle) hΦv_nn
          rw [h0, mul_zero, zero_mul] at hcs; nlinarith
        have heff_le := power_eff_bound_1 (L.L11 - α * (L.L12 ^ 2 / L.L22))
          (α * (1 - α) * (L.L12 ^ 2 / L.L22)) Φ_v Φ_d C γ
          hγ_pos hΦv_pos hΦd_nn hPin_pos (by linarith) (by linarith) hcs
        have heff_eq : (α * (1 - α) * (L.L12 ^ 2 / L.L22)) /
            (L.L11 - α * (L.L12 ^ 2 / L.L22)) = etaMax β := by
          unfold etaMax
          set s := Real.sqrt (1 + β)
          set q := L.L12 ^ 2 / L.L22
          have hden1 : 1 + s ≠ 0 := by linarith
          have hden2 : s + 1 ≠ 0 := by linarith
          have hsq2 : s ^ 2 = 1 + β := Real.sq_sqrt (le_of_lt h1β_pos)
          have hq_rel : q = β * (L.L11 - q) := by
            dsimp only [β, betaEK, q]
            have hdet' : L.L22 * L.L11 - L.L12 ^ 2 ≠ 0 := by linarith [L.hdet]
            field_simp [ne_of_gt L.hL22, ne_of_gt L.hdet, hdet']
          have hL11_rel : β * L.L11 = s ^ 2 * q := by nlinarith
          have h1 : α * (1 - α) = s / (1 + s) ^ 2 := by
            dsimp only [α]; field_simp [hden1]; ring
          rw [div_eq_div_iff (ne_of_gt hPin_pos) hden2]
          have hmul : β * ((α * (1 - α) * q) * (s + 1)) = β * ((s - 1) * (L.L11 - α * q)) := by
            rw [h1]
            have hL : β * (L.L11 - α * q) = (s ^ 2 - β * α) * q := by nlinarith [hL11_rel]
            have hβ_eq : β = s ^ 2 - 1 := by linarith
            calc β * (s / (1 + s) ^ 2 * q * (s + 1))
                = (s ^ 2 - 1) * (s / (1 + s) ^ 2 * q * (s + 1)) := by rw [hβ_eq]
              _ = (s - 1) * (s * q) := by field_simp [hden1, hden2]; ring
              _ = (s - 1) * ((s ^ 2 - (s ^ 2 - 1) * (s / (1 + s))) * q) := by
                    field_simp [hden1]; ring
              _ = (s - 1) * ((s ^ 2 - β * α) * q) := by rw [← hβ_eq]
              _ = (s - 1) * (β * (L.L11 - α * q)) := by rw [← hL]
              _ = β * ((s - 1) * (L.L11 - α * q)) := by ring
          exact mul_left_cancel₀ (ne_of_gt hβ_pos) hmul
        rw [heff_eq] at heff_le
        exact (etaMax_le_iff_1 β γ (le_of_lt hβ_pos) hγ).mp heff_le
  exact ⟨hmain, (etaMax_le_iff_1 _ _ hβ_nn hγ).mpr hmain⟩

theorem theorem_1_master_power_law_proof :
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
      betaEK L.L11 L.L12 L.L22 ≤ γ ∧ etaMax (betaEK L.L11 L.L12 L.L22) ≤ etaMax γ) := by
  constructor
  · -- Part 1: Symmetric z:z electrolyte (R-Sym)
    intro d Ω P ψ Λ_PB hΛ L hreal
    dsimp only
    set γ := P.mAmb / (2 * P.z ^ 2) * Λ_PB
    have hγ_nn : 0 ≤ γ := by
      have hm_pos : 0 < P.mAmb := by
        unfold SymElectrolyteParams.mAmb mElectrolyte Damb
        have hε := P.hε; have hk := P.hkBT; have he := P.he
        have hμ := P.hμ; have hDp := P.hDp; have hDm := P.hDm
        positivity
      have hz := P.hz; positivity
    apply onsager2x2_beta_le_gamma L γ hγ_nn
    intro ΔP ΔV
    obtain ⟨S, hμ, hkBT, he, hzt, hzf, hDt, hDf, hc0t, hc0f, hΔP, hΔV, hQ, hI, hintW, hRay⟩ :=
      hreal ΔP ΔV
    have hΦv_nn : 0 ≤ S.Φ_visc := by
      rw [S.hΦ_visc_def]
      exact mul_nonneg (le_of_lt S.hμ) (setIntegral_nonneg S.hΩ fun x hx => S.hgradU_nn x hx)
    have hΦd_nn : 0 ≤ S.Φ_diff := by
      rw [S.hΦ_diff_def]
      refine Finset.sum_nonneg fun i _ => setIntegral_nonneg S.hΩ fun x hx => ?_
      have hD := S.hD i; have hc := S.hc0 i x hx; have hk := S.hkBT; positivity
    refine ⟨S.Φ_visc, S.Φ_diff, S.C_coup, hΦv_nn, hΦd_nn, ?_, ?_, ?_⟩
    · rw [← hQ, ← hΔP]; linarith [S.h_stokes]
    · rw [← hI, ← hΔV]; exact S.h_np
    · -- Bulk-salt cancellation + combined species-spatial L² Cauchy-Schwarz
      -- Step 4: Bulk-salt cancellation
      have hbulk : P.c_inf * (∫ x in Ω, inner ℝ (S.u x) (S.gradMu true x)) +
          P.c_inf * (∫ x in Ω, inner ℝ (S.u x) (S.gradMu false x)) = 0 := by
        rw [S.h_div_ibp true, S.h_div_ibp false, hzt, hzf]; ring
      have hC_cancel : S.C_coup =
          (∫ x in Ω, (S.c0 true x - P.c_inf) * inner ℝ (S.u x) (S.gradMu true x)) +
          (∫ x in Ω, (S.c0 false x - P.c_inf) * inner ℝ (S.u x) (S.gradMu false x)) := by
        rw [S.hC_def, Fintype.sum_bool]
        have ht : ∫ x in Ω, (S.c0 true x - P.c_inf) * inner ℝ (S.u x) (S.gradMu true x) =
            (∫ x in Ω, S.c0 true x * inner ℝ (S.u x) (S.gradMu true x)) -
            P.c_inf * (∫ x in Ω, inner ℝ (S.u x) (S.gradMu true x)) := by
          have hsub : (fun x => (S.c0 true x - P.c_inf) * inner ℝ (S.u x) (S.gradMu true x)) =
              (fun x => S.c0 true x * inner ℝ (S.u x) (S.gradMu true x) -
                P.c_inf * inner ℝ (S.u x) (S.gradMu true x)) := by ext x; ring
          rw [hsub, integral_sub (S.hint_cug true) ((S.hint_ug true).const_mul P.c_inf),
              integral_const_mul]
        have hf : ∫ x in Ω, (S.c0 false x - P.c_inf) * inner ℝ (S.u x) (S.gradMu false x) =
            (∫ x in Ω, S.c0 false x * inner ℝ (S.u x) (S.gradMu false x)) -
            P.c_inf * (∫ x in Ω, inner ℝ (S.u x) (S.gradMu false x)) := by
          have hsub : (fun x => (S.c0 false x - P.c_inf) * inner ℝ (S.u x) (S.gradMu false x)) =
              (fun x => S.c0 false x * inner ℝ (S.u x) (S.gradMu false x) -
                P.c_inf * inner ℝ (S.u x) (S.gradMu false x)) := by ext x; ring
          rw [hsub, integral_sub (S.hint_cug false) ((S.hint_ug false).const_mul P.c_inf),
              integral_const_mul]
        linarith
      -- Step 5: Quadratic discriminant across species and Ω
      have hCS : S.C_coup ^ 2 ≤ (γ * S.Φ_visc) * S.Φ_diff := by
        apply sq_le_mul_of_quad_bound (mul_nonneg hγ_nn hΦv_nn) hΦd_nn
        intro t
        have hint_lhs : IntegrableOn (fun x =>
            2 * t * ((S.c0 true x - P.c_inf) * inner ℝ (S.u x) (S.gradMu true x) +
                     (S.c0 false x - P.c_inf) * inner ℝ (S.u x) (S.gradMu false x))) Ω volume := by
          have h1 : IntegrableOn (fun x => (S.c0 true x - P.c_inf) * inner ℝ (S.u x) (S.gradMu true x)) Ω volume := by
            have : (fun x => (S.c0 true x - P.c_inf) * inner ℝ (S.u x) (S.gradMu true x)) =
                (fun x => S.c0 true x * inner ℝ (S.u x) (S.gradMu true x) -
                  P.c_inf * inner ℝ (S.u x) (S.gradMu true x)) := by ext x; ring
            rw [this]; exact (S.hint_cug true).sub ((S.hint_ug true).const_mul P.c_inf)
          have h2 : IntegrableOn (fun x => (S.c0 false x - P.c_inf) * inner ℝ (S.u x) (S.gradMu false x)) Ω volume := by
            have : (fun x => (S.c0 false x - P.c_inf) * inner ℝ (S.u x) (S.gradMu false x)) =
                (fun x => S.c0 false x * inner ℝ (S.u x) (S.gradMu false x) -
                  P.c_inf * inner ℝ (S.u x) (S.gradMu false x)) := by ext x; ring
            rw [this]; exact (S.hint_cug false).sub ((S.hint_ug false).const_mul P.c_inf)
          exact (h1.add h2).const_mul (2 * t)
        have hint_rhs : IntegrableOn (fun x =>
            t ^ 2 * ((P.μ * P.mAmb / (2 * P.z ^ 2)) * (W_PB_sym P.κ P.z ψ x * ‖S.u x‖ ^ 2)) +
            ((S.D true * S.c0 true x / S.kBT) * ‖S.gradMu true x‖ ^ 2 +
             (S.D false * S.c0 false x / S.kBT) * ‖S.gradMu false x‖ ^ 2)) Ω volume :=
          ((hintW.const_mul _).const_mul _).add ((S.hint_diff true).add (S.hint_diff false))
        have hpt : ∀ x ∈ Ω,
            2 * t * ((S.c0 true x - P.c_inf) * inner ℝ (S.u x) (S.gradMu true x) +
                     (S.c0 false x - P.c_inf) * inner ℝ (S.u x) (S.gradMu false x)) ≤
            t ^ 2 * ((P.μ * P.mAmb / (2 * P.z ^ 2)) * (W_PB_sym P.κ P.z ψ x * ‖S.u x‖ ^ 2)) +
            ((S.D true * S.c0 true x / S.kBT) * ‖S.gradMu true x‖ ^ 2 +
             (S.D false * S.c0 false x / S.kBT) * ‖S.gradMu false x‖ ^ 2) := by
          intro x hx
          have hbt : 0 < S.D true * S.c0 true x / S.kBT := by
            have := S.hD true; have := S.hc0 true x hx; have := S.hkBT; positivity
          have hbf : 0 < S.D false * S.c0 false x / S.kBT := by
            have := S.hD false; have := S.hc0 false x hx; have := S.hkBT; positivity
          have hy1 := pointwise_young_inner (S.c0 true x - P.c_inf)
            (S.D true * S.c0 true x / S.kBT) t hbt (S.u x) (S.gradMu true x)
          have hy2 := pointwise_young_inner (S.c0 false x - P.c_inf)
            (S.D false * S.c0 false x / S.kBT) t hbf (S.u x) (S.gradMu false x)
          have hwt := sym_weight_eq P (ψ x)
          dsimp only at hwt
          have hrew : (S.c0 true x - P.c_inf) ^ 2 / (S.D true * S.c0 true x / S.kBT) +
              (S.c0 false x - P.c_inf) ^ 2 / (S.D false * S.c0 false x / S.kBT) =
              (P.μ * P.mAmb / (2 * P.z ^ 2)) * W_PB_sym P.κ P.z ψ x := by
            rw [hDt, hDf, hkBT, hc0t x hx, hc0f x hx]
            unfold W_PB_sym
            have hc_p : P.c_inf * Real.exp (-P.z * ψ x) ≠ 0 :=
              mul_ne_zero (ne_of_gt P.hc_inf) (Real.exp_ne_zero _)
            have hc_m : P.c_inf * Real.exp (P.z * ψ x) ≠ 0 :=
              mul_ne_zero (ne_of_gt P.hc_inf) (Real.exp_ne_zero _)
            have hDp := ne_of_gt P.hDp; have hDm := ne_of_gt P.hDm; have hk := ne_of_gt P.hkBT
            calc (P.c_inf * Real.exp (-P.z * ψ x) - P.c_inf) ^ 2 /
                    (P.Dp * (P.c_inf * Real.exp (-P.z * ψ x)) / P.kBT) +
                  (P.c_inf * Real.exp (P.z * ψ x) - P.c_inf) ^ 2 /
                    (P.Dm * (P.c_inf * Real.exp (P.z * ψ x)) / P.kBT)
                = (P.kBT / P.Dp) * ((P.c_inf * Real.exp (-P.z * ψ x) - P.c_inf) ^ 2 /
                    (P.c_inf * Real.exp (-P.z * ψ x))) +
                  (P.kBT / P.Dm) * ((P.c_inf * Real.exp (P.z * ψ x) - P.c_inf) ^ 2 /
                    (P.c_inf * Real.exp (P.z * ψ x))) := by field_simp [hc_p, hc_m, hDp, hDm, hk]
              _ = (P.μ * P.mAmb / (2 * P.z ^ 2)) * (2 * P.κ ^ 2 * (Real.cosh (P.z * ψ x) - 1)) := hwt
          have hsum : t ^ 2 * ((S.c0 true x - P.c_inf) ^ 2 / (S.D true * S.c0 true x / S.kBT) * ‖S.u x‖ ^ 2) +
              t ^ 2 * ((S.c0 false x - P.c_inf) ^ 2 / (S.D false * S.c0 false x / S.kBT) * ‖S.u x‖ ^ 2) =
              t ^ 2 * ((P.μ * P.mAmb / (2 * P.z ^ 2)) * (W_PB_sym P.κ P.z ψ x * ‖S.u x‖ ^ 2)) := by
            calc t ^ 2 * ((S.c0 true x - P.c_inf) ^ 2 / (S.D true * S.c0 true x / S.kBT) * ‖S.u x‖ ^ 2) +
                t ^ 2 * ((S.c0 false x - P.c_inf) ^ 2 / (S.D false * S.c0 false x / S.kBT) * ‖S.u x‖ ^ 2)
                = t ^ 2 * (((S.c0 true x - P.c_inf) ^ 2 / (S.D true * S.c0 true x / S.kBT) +
                    (S.c0 false x - P.c_inf) ^ 2 / (S.D false * S.c0 false x / S.kBT)) * ‖S.u x‖ ^ 2) := by ring
              _ = t ^ 2 * ((P.μ * P.mAmb / (2 * P.z ^ 2)) * (W_PB_sym P.κ P.z ψ x * ‖S.u x‖ ^ 2)) := by
                    rw [hrew]; ring
          linarith
        have hint_le : ∫ x in Ω,
            2 * t * ((S.c0 true x - P.c_inf) * inner ℝ (S.u x) (S.gradMu true x) +
                     (S.c0 false x - P.c_inf) * inner ℝ (S.u x) (S.gradMu false x)) ≤
            ∫ x in Ω,
            (t ^ 2 * ((P.μ * P.mAmb / (2 * P.z ^ 2)) * (W_PB_sym P.κ P.z ψ x * ‖S.u x‖ ^ 2)) +
             ((S.D true * S.c0 true x / S.kBT) * ‖S.gradMu true x‖ ^ 2 +
              (S.D false * S.c0 false x / S.kBT) * ‖S.gradMu false x‖ ^ 2)) :=
          setIntegral_mono_on hint_lhs hint_rhs S.hΩ hpt
        have hlhs_eq : ∫ x in Ω,
            2 * t * ((S.c0 true x - P.c_inf) * inner ℝ (S.u x) (S.gradMu true x) +
                     (S.c0 false x - P.c_inf) * inner ℝ (S.u x) (S.gradMu false x)) =
            2 * t * S.C_coup := by
          have h1 : IntegrableOn (fun x => (S.c0 true x - P.c_inf) * inner ℝ (S.u x) (S.gradMu true x)) Ω volume := by
            have : (fun x => (S.c0 true x - P.c_inf) * inner ℝ (S.u x) (S.gradMu true x)) =
                (fun x => S.c0 true x * inner ℝ (S.u x) (S.gradMu true x) -
                  P.c_inf * inner ℝ (S.u x) (S.gradMu true x)) := by ext x; ring
            rw [this]; exact (S.hint_cug true).sub ((S.hint_ug true).const_mul P.c_inf)
          have h2 : IntegrableOn (fun x => (S.c0 false x - P.c_inf) * inner ℝ (S.u x) (S.gradMu false x)) Ω volume := by
            have : (fun x => (S.c0 false x - P.c_inf) * inner ℝ (S.u x) (S.gradMu false x)) =
                (fun x => S.c0 false x * inner ℝ (S.u x) (S.gradMu false x) -
                  P.c_inf * inner ℝ (S.u x) (S.gradMu false x)) := by ext x; ring
            rw [this]; exact (S.hint_cug false).sub ((S.hint_ug false).const_mul P.c_inf)
          rw [integral_const_mul, integral_add h1 h2, ← hC_cancel]
        have hrhs_eq : ∫ x in Ω,
            (t ^ 2 * ((P.μ * P.mAmb / (2 * P.z ^ 2)) * (W_PB_sym P.κ P.z ψ x * ‖S.u x‖ ^ 2)) +
             ((S.D true * S.c0 true x / S.kBT) * ‖S.gradMu true x‖ ^ 2 +
              (S.D false * S.c0 false x / S.kBT) * ‖S.gradMu false x‖ ^ 2)) =
            t ^ 2 * ((P.μ * P.mAmb / (2 * P.z ^ 2)) * ∫ x in Ω, W_PB_sym P.κ P.z ψ x * ‖S.u x‖ ^ 2) +
            S.Φ_diff := by
          have ha : IntegrableOn (fun x => t ^ 2 * ((P.μ * P.mAmb / (2 * P.z ^ 2)) * (W_PB_sym P.κ P.z ψ x * ‖S.u x‖ ^ 2))) Ω volume :=
            (hintW.const_mul _).const_mul _
          have hb : IntegrableOn (fun x => (S.D true * S.c0 true x / S.kBT) * ‖S.gradMu true x‖ ^ 2 +
              (S.D false * S.c0 false x / S.kBT) * ‖S.gradMu false x‖ ^ 2) Ω volume :=
            (S.hint_diff true).add (S.hint_diff false)
          rw [integral_add ha hb, integral_const_mul, integral_const_mul,
              integral_add (S.hint_diff true) (S.hint_diff false), S.hΦ_diff_def, Fintype.sum_bool]
        rw [hlhs_eq, hrhs_eq] at hint_le
        have hpref_nn : 0 ≤ P.μ * P.mAmb / (2 * P.z ^ 2) := by
          have hm_pos : 0 < P.mAmb := by
            unfold SymElectrolyteParams.mAmb mElectrolyte Damb
            have := P.hε; have := P.hkBT; have := P.he; have := P.hμ; have := P.hDp; have := P.hDm
            positivity
          have := P.hμ; have := P.hz; positivity
        have hW_le : (P.μ * P.mAmb / (2 * P.z ^ 2)) * ∫ x in Ω, W_PB_sym P.κ P.z ψ x * ‖S.u x‖ ^ 2 ≤
            γ * S.Φ_visc := by
          have h1 := mul_le_mul_of_nonneg_left hRay hpref_nn
          have h2 : (P.μ * P.mAmb / (2 * P.z ^ 2)) * (Λ_PB * ∫ x in Ω, S.gradUNormSq x) =
              γ * S.Φ_visc := by
            rw [S.hΦ_visc_def, hμ]; dsimp only [γ]; ring
          linarith
        nlinarith [sq_nonneg t]
      linarith
  · -- Part 2: Counter-ion-only regime (R-Ctr)
    intro d Ω P v Λ_PB hΛ L hreal
    dsimp only
    set γ := P.mVal / (2 * P.z_c ^ 2) * Λ_PB
    have hm_pos : 0 < P.mVal := by
      unfold CtrElectrolyteParams.mVal mElectrolyte
      have := P.hε; have := P.hkBT; have := P.he; have := P.hμ; have := P.hD_c; positivity
    have hγ_nn : 0 ≤ γ := by have := P.hz_c; positivity
    apply onsager2x2_beta_le_gamma L γ hγ_nn
    intro ΔP ΔV
    obtain ⟨S, hμ, hkBT, he, hzu, hDu, hc0u, hΔP, hΔV, hQ, hI, hintW, hRay⟩ := hreal ΔP ΔV
    have hΦv_nn : 0 ≤ S.Φ_visc := by
      rw [S.hΦ_visc_def]
      exact mul_nonneg (le_of_lt S.hμ) (setIntegral_nonneg S.hΩ fun x hx => S.hgradU_nn x hx)
    have hΦd_nn : 0 ≤ S.Φ_diff := by
      rw [S.hΦ_diff_def]
      refine Finset.sum_nonneg fun i _ => setIntegral_nonneg S.hΩ fun x hx => ?_
      have := S.hD i; have := S.hc0 i x hx; have := S.hkBT; positivity
    refine ⟨S.Φ_visc, S.Φ_diff, S.C_coup, hΦv_nn, hΦd_nn, ?_, ?_, ?_⟩
    · rw [← hQ, ← hΔP]; linarith [S.h_stokes]
    · rw [← hI, ← hΔV]; exact S.h_np
    · have hCS : S.C_coup ^ 2 ≤ (γ * S.Φ_visc) * S.Φ_diff := by
        apply sq_le_mul_of_quad_bound (mul_nonneg hγ_nn hΦv_nn) hΦd_nn
        intro t
        have hint_lhs : IntegrableOn (fun x =>
            2 * t * (S.c0 () x * inner ℝ (S.u x) (S.gradMu () x))) Ω volume :=
          (S.hint_cug ()).const_mul (2 * t)
        have hint_rhs : IntegrableOn (fun x =>
            t ^ 2 * ((P.μ * P.mVal / (2 * P.z_c ^ 2)) * (W_PB_ctr v x * ‖S.u x‖ ^ 2)) +
            (S.D () * S.c0 () x / S.kBT) * ‖S.gradMu () x‖ ^ 2) Ω volume :=
          ((hintW.const_mul _).const_mul _).add (S.hint_diff ())
        have hpt : ∀ x ∈ Ω,
            2 * t * (S.c0 () x * inner ℝ (S.u x) (S.gradMu () x)) ≤
            t ^ 2 * ((P.μ * P.mVal / (2 * P.z_c ^ 2)) * (W_PB_ctr v x * ‖S.u x‖ ^ 2)) +
            (S.D () * S.c0 () x / S.kBT) * ‖S.gradMu () x‖ ^ 2 := by
          intro x hx
          have hb : 0 < S.D () * S.c0 () x / S.kBT := by
            have := S.hD (); have := S.hc0 () x hx; have := S.hkBT; positivity
          have hy := pointwise_young_inner (S.c0 () x) (S.D () * S.c0 () x / S.kBT) t hb
            (S.u x) (S.gradMu () x)
          have hwt := ctr_weight_eq P (v x)
          dsimp only at hwt
          have hc0_pos : S.c0 () x ≠ 0 := ne_of_gt (S.hc0 () x hx)
          have hrew : (S.c0 () x) ^ 2 / (S.D () * S.c0 () x / S.kBT) =
              (P.μ * P.mVal / (2 * P.z_c ^ 2)) * W_PB_ctr v x := by
            have h1 : (S.c0 () x) ^ 2 / (S.D () * S.c0 () x / S.kBT) =
                (S.kBT / S.D ()) * S.c0 () x := by
              have hD := ne_of_gt (S.hD ()); have hk := ne_of_gt S.hkBT
              field_simp [hc0_pos, hD, hk]
            rw [h1, hkBT, hDu, hc0u x hx]
            unfold W_PB_ctr
            exact hwt
          rw [hrew] at hy
          linarith
        have hint_le := setIntegral_mono_on hint_lhs hint_rhs S.hΩ hpt
        have hlhs_eq : ∫ x in Ω, 2 * t * (S.c0 () x * inner ℝ (S.u x) (S.gradMu () x)) =
            2 * t * S.C_coup := by
          rw [integral_const_mul, S.hC_def, Fintype.sum_unique]
        have hrhs_eq : ∫ x in Ω,
            (t ^ 2 * ((P.μ * P.mVal / (2 * P.z_c ^ 2)) * (W_PB_ctr v x * ‖S.u x‖ ^ 2)) +
             (S.D () * S.c0 () x / S.kBT) * ‖S.gradMu () x‖ ^ 2) =
            t ^ 2 * ((P.μ * P.mVal / (2 * P.z_c ^ 2)) * ∫ x in Ω, W_PB_ctr v x * ‖S.u x‖ ^ 2) +
            S.Φ_diff := by
          rw [integral_add ((hintW.const_mul _).const_mul _) (S.hint_diff ()),
              integral_const_mul, integral_const_mul, S.hΦ_diff_def, Fintype.sum_unique]
        rw [hlhs_eq, hrhs_eq] at hint_le
        have hpref_nn : 0 ≤ P.μ * P.mVal / (2 * P.z_c ^ 2) := by
          have := P.hμ; have := P.hz_c; positivity
        have hW_le : (P.μ * P.mVal / (2 * P.z_c ^ 2)) * ∫ x in Ω, W_PB_ctr v x * ‖S.u x‖ ^ 2 ≤
            γ * S.Φ_visc := by
          have h1 := mul_le_mul_of_nonneg_left hRay hpref_nn
          have h2 : (P.μ * P.mVal / (2 * P.z_c ^ 2)) * (Λ_PB * ∫ x in Ω, S.gradUNormSq x) =
              γ * S.Φ_visc := by
            rw [S.hΦ_visc_def, hμ]; dsimp only [γ]; ring
          linarith
        nlinarith [sq_nonneg t]
      linarith

theorem corollary_1_straight_channel_asymmetric_proof :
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
        (nhdsWithin 0 (Set.Ici 0)) (nhds 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: StraightChannelData ordering & H⁻¹ bound
    intro ι _ ω S
    dsimp only
    set L11 := S.μ * ∫ x in ω, ‖S.gradUP x‖ ^ 2
    set L12 := ∫ x in ω, S.rho0 x * S.uP x
    set L22_migr := ∫ x in ω, S.sigmaCond x
    set L22_conv := S.μ * ∫ x in ω, ‖S.gradUEO x‖ ^ 2
    set L22 := L22_migr + L22_conv
    have hgradUP_pos : 0 < ∫ x in ω, ‖S.gradUP x‖ ^ 2 := by
      have h1 := S.hL11_pos; have hμ := S.hμ
      nlinarith
    have hgradUEO_nn : 0 ≤ ∫ x in ω, ‖S.gradUEO x‖ ^ 2 :=
      setIntegral_nonneg S.hω fun x _ => sq_nonneg _
    have hL22_migr_pos : 0 < L22_migr := S.hσ_pos
    have hL22_conv_nn : 0 ≤ L22_conv := mul_nonneg (le_of_lt S.hμ) hgradUEO_nn
    have h_wt_nn : 0 ≤ ∫ x in ω, (S.rho0 x) ^ 2 / S.sigmaCond x * (S.uP x) ^ 2 := by
      apply setIntegral_nonneg S.hω fun x hx => ?_
      have hσ_nn : 0 ≤ S.sigmaCond x := by
        unfold StraightChannelData.sigmaCond
        refine Finset.sum_nonneg fun i _ => ?_
        have := S.hD i; have := S.hc0 i x hx; have := S.hkBT; positivity
      exact mul_nonneg (div_nonneg (sq_nonneg _) hσ_nn) (sq_nonneg _)
    have hL12_sq_migr : L12 ^ 2 ≤
        (∫ x in ω, (S.rho0 x) ^ 2 / S.sigmaCond x * (S.uP x) ^ 2) * L22_migr := by
      apply sq_le_mul_of_quad_bound h_wt_nn (le_of_lt hL22_migr_pos)
      intro t
      have hpt : ∀ x ∈ ω,
          2 * t * (S.rho0 x * S.uP x) ≤
          t ^ 2 * ((S.rho0 x) ^ 2 / S.sigmaCond x * (S.uP x) ^ 2) + S.sigmaCond x := by
        intro x hx
        by_cases hσ0 : S.sigmaCond x = 0
        · have hρ0 : S.rho0 x = 0 := by
            unfold StraightChannelData.sigmaCond at hσ0
            have hzero : ∀ i ∈ Finset.univ,
                (S.D i / S.kBT) * (S.z i * S.e) ^ 2 * S.c0 i x = 0 :=
              (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by
                have := S.hD i; have := S.hc0 i x hx; have := S.hkBT; positivity).mp hσ0
            unfold StraightChannelData.rho0
            apply Finset.sum_eq_zero
            intro i _
            have hi := hzero i (Finset.mem_univ i)
            have hpos : 0 < (S.D i / S.kBT) * S.c0 i x := by
              have := S.hD i; have := S.hc0 i x hx; have := S.hkBT; positivity
            have hze : S.z i * S.e = 0 := by
              have h1 : (S.z i * S.e) ^ 2 = 0 := by nlinarith
              exact sq_eq_zero_iff.mp h1
            simp [hze]
          rw [hρ0, hσ0]; simp
        · have hσ_nn : 0 ≤ S.sigmaCond x := by
            unfold StraightChannelData.sigmaCond
            refine Finset.sum_nonneg fun i _ => ?_
            have := S.hD i; have := S.hc0 i x hx; have := S.hkBT; positivity
          have hσ_pos : 0 < S.sigmaCond x := lt_of_le_of_ne hσ_nn (Ne.symm hσ0)
          have hsq : 0 ≤ (t * (S.rho0 x * S.uP x) / Real.sqrt (S.sigmaCond x) -
              Real.sqrt (S.sigmaCond x)) ^ 2 := sq_nonneg _
          have hs := Real.sqrt_pos.mpr hσ_pos
          have hs2 : Real.sqrt (S.sigmaCond x) ^ 2 = S.sigmaCond x := Real.sq_sqrt (le_of_lt hσ_pos)
          have hexp : (t * (S.rho0 x * S.uP x) / Real.sqrt (S.sigmaCond x) -
              Real.sqrt (S.sigmaCond x)) ^ 2 =
              t ^ 2 * ((S.rho0 x) ^ 2 / S.sigmaCond x * (S.uP x) ^ 2) + S.sigmaCond x -
              2 * t * (S.rho0 x * S.uP x) := by
            field_simp [ne_of_gt hs, ne_of_gt hσ_pos]
            rw [hs2]; ring
          linarith
      have hle : ∫ x in ω, 2 * t * (S.rho0 x * S.uP x) ≤
          ∫ x in ω, (t ^ 2 * ((S.rho0 x) ^ 2 / S.sigmaCond x * (S.uP x) ^ 2) + S.sigmaCond x) :=
        setIntegral_mono_on (S.hint_ρuP.const_mul (2 * t))
          ((S.hint_wt_uP.const_mul (t ^ 2)).add S.hint_σ) S.hω hpt
      have hadd : ∫ x in ω, (t ^ 2 * ((S.rho0 x) ^ 2 / S.sigmaCond x * (S.uP x) ^ 2) + S.sigmaCond x) =
          t ^ 2 * (∫ x in ω, (S.rho0 x) ^ 2 / S.sigmaCond x * (S.uP x) ^ 2) +
          (∫ x in ω, S.sigmaCond x) := by
        dsimp only [StraightChannelData.rho0, StraightChannelData.sigmaCond]
        rw [integral_add (S.hint_wt_uP.const_mul (t ^ 2)) S.hint_σ, integral_const_mul]
      rw [integral_const_mul, hadd] at hle
      exact hle
    have hL12_sq_ray : L12 ^ 2 ≤ S.γ_asym * L11 * L22_migr := by
      have h1 := mul_le_mul_of_nonneg_right S.h_rayleigh_uP (le_of_lt hL22_migr_pos)
      calc L12 ^ 2 ≤ (∫ x in ω, (S.rho0 x) ^ 2 / S.sigmaCond x * (S.uP x) ^ 2) * L22_migr :=
            hL12_sq_migr
        _ ≤ (S.μ * S.γ_asym * ∫ x in ω, ‖S.gradUP x‖ ^ 2) * L22_migr := h1
        _ = S.γ_asym * L11 * L22_migr := by dsimp only [L11]; ring
    have h_abs_bound : |L12| ≤ Real.sqrt (S.μ * S.γ_asym * L22_migr) *
        Real.sqrt (∫ x in ω, ‖S.gradUP x‖ ^ 2) := by
      have hnn1 : 0 ≤ S.μ * S.γ_asym * L22_migr := by
        have := S.hμ; have := S.hγ_nn; positivity
      have hnn2 : 0 ≤ ∫ x in ω, ‖S.gradUP x‖ ^ 2 := le_of_lt hgradUP_pos
      have hprod_eq : (Real.sqrt (S.μ * S.γ_asym * L22_migr) *
          Real.sqrt (∫ x in ω, ‖S.gradUP x‖ ^ 2)) ^ 2 = S.γ_asym * L11 * L22_migr := by
        rw [mul_pow, Real.sq_sqrt hnn1, Real.sq_sqrt hnn2]
        dsimp only [L11]; ring
      have hsq_le : |L12| ^ 2 ≤ (Real.sqrt (S.μ * S.γ_asym * L22_migr) *
          Real.sqrt (∫ x in ω, ‖S.gradUP x‖ ^ 2)) ^ 2 := by
        rw [sq_abs, hprod_eq]; exact hL12_sq_ray
      have hrhs_nn : 0 ≤ Real.sqrt (S.μ * S.γ_asym * L22_migr) *
          Real.sqrt (∫ x in ω, ‖S.gradUP x‖ ^ 2) := by positivity
      nlinarith [sq_nonneg (|L12| - Real.sqrt (S.μ * S.γ_asym * L22_migr) *
        Real.sqrt (∫ x in ω, ‖S.gradUP x‖ ^ 2)), abs_nonneg L12]
    have h_grad_cs : (∫ x in ω, inner ℝ (S.gradUP x) (S.gradUEO x)) ^ 2 ≤
        (∫ x in ω, ‖S.gradUP x‖ ^ 2) * (∫ x in ω, ‖S.gradUEO x‖ ^ 2) := by
      apply sq_le_mul_of_quad_bound (le_of_lt hgradUP_pos) hgradUEO_nn
      intro t
      have hpt : ∀ x ∈ ω, 2 * t * inner ℝ (S.gradUP x) (S.gradUEO x) ≤
          t ^ 2 * ‖S.gradUP x‖ ^ 2 + ‖S.gradUEO x‖ ^ 2 := by
        intro x _
        have h := pointwise_young_inner 1 1 t (by norm_num) (S.gradUP x) (S.gradUEO x)
        simpa using h
      have hle : ∫ x in ω, 2 * t * inner ℝ (S.gradUP x) (S.gradUEO x) ≤
          ∫ x in ω, (t ^ 2 * ‖S.gradUP x‖ ^ 2 + ‖S.gradUEO x‖ ^ 2) :=
        setIntegral_mono_on (S.hint_gradProd.const_mul (2 * t))
          ((S.hint_gradUP.const_mul (t ^ 2)).add S.hint_gradUEO) S.hω hpt
      rw [integral_const_mul, integral_add (S.hint_gradUP.const_mul (t ^ 2)) S.hint_gradUEO,
          integral_const_mul] at hle
      exact hle
    have hL12_sq_conv : L12 ^ 2 ≤ L11 * L22_conv := by
      have hrec : L12 = S.μ * ∫ x in ω, inner ℝ (S.gradUP x) (S.gradUEO x) := S.h_reciprocity
      rw [hrec]
      have hμ2 : 0 ≤ S.μ ^ 2 := sq_nonneg _
      calc (S.μ * ∫ x in ω, inner ℝ (S.gradUP x) (S.gradUEO x)) ^ 2
          = S.μ ^ 2 * (∫ x in ω, inner ℝ (S.gradUP x) (S.gradUEO x)) ^ 2 := by ring
        _ ≤ S.μ ^ 2 * ((∫ x in ω, ‖S.gradUP x‖ ^ 2) * (∫ x in ω, ‖S.gradUEO x‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left h_grad_cs hμ2
        _ = L11 * L22_conv := by dsimp only [L11, L22_conv]; ring
    have hL11_pos : 0 < L11 := S.hL11_pos
    have hdet_pos : 0 < L11 * L22 - L12 ^ 2 := by
      have h1 : L11 * L22 - L12 ^ 2 = L11 * L22_migr + (L11 * L22_conv - L12 ^ 2) := by
        dsimp only [L22]; ring
      nlinarith [mul_pos hL11_pos hL22_migr_pos]
    have hβ_ek_le_migr : betaEK L11 L12 L22 ≤ betaMigr L11 L12 L22_migr := by
      unfold betaEK betaMigr
      rw [div_le_div_iff₀ hdet_pos (mul_pos hL11_pos hL22_migr_pos)]
      have h1 : L11 * L22 - L12 ^ 2 = L11 * L22_migr + (L11 * L22_conv - L12 ^ 2) := by
        dsimp only [L22]; ring
      nlinarith [sq_nonneg L12]
    have hβ_migr_le_γ : betaMigr L11 L12 L22_migr ≤ S.γ_asym := by
      unfold betaMigr
      rw [div_le_iff₀ (mul_pos hL11_pos hL22_migr_pos)]
      linarith
    exact ⟨h_abs_bound, hL12_sq_conv, hdet_pos, hβ_ek_le_migr, hβ_migr_le_γ⟩
  · -- Part 2: Pointwise (R-Sym) comparison
    intro P ψ
    dsimp only
    set cp := P.c_inf * Real.exp (-P.z * ψ)
    set cm := P.c_inf * Real.exp (P.z * ψ)
    have hcp : 0 < cp := mul_pos P.hc_inf (Real.exp_pos _)
    have hcm : 0 < cm := mul_pos P.hc_inf (Real.exp_pos _)
    set ap := (P.Dp / P.kBT) * (P.z * P.e) ^ 2 * cp
    set am := (P.Dm / P.kBT) * (P.z * P.e) ^ 2 * cm
    have hap : 0 < ap := by have := P.hDp; have := P.hkBT; have := P.hz; have := P.he; positivity
    have ham : 0 < am := by have := P.hDm; have := P.hkBT; have := P.hz; have := P.he; positivity
    set u := P.z * P.e * (cp - P.c_inf)
    set v := -(P.z * P.e * (cm - P.c_inf))
    have hρ : P.z * P.e * (cp - cm) = u + v := by dsimp only [u, v]; ring
    have hcs : (u + v) ^ 2 / (ap + am) ≤ u ^ 2 / ap + v ^ 2 / am := by
      rw [div_le_iff₀ (add_pos hap ham)]
      have hdiff : (u ^ 2 / ap + v ^ 2 / am) * (ap + am) - (u + v) ^ 2 =
          (u * am - v * ap) ^ 2 / (ap * am) := by
        field_simp [ne_of_gt hap, ne_of_gt ham]; ring
      have hnn : 0 ≤ (u * am - v * ap) ^ 2 / (ap * am) := by positivity
      linarith
    have hwt := sym_weight_eq P ψ
    dsimp only at hwt
    have heq : u ^ 2 / ap + v ^ 2 / am =
        (P.kBT / P.Dp) * ((cp - P.c_inf) ^ 2 / cp) +
        (P.kBT / P.Dm) * ((cm - P.c_inf) ^ 2 / cm) := by
      dsimp only [u, v, ap, am]
      have hz := ne_of_gt P.hz; have he := ne_of_gt P.he
      have hDp := ne_of_gt P.hDp; have hDm := ne_of_gt P.hDm
      have hk := ne_of_gt P.hkBT
      field_simp [hz, he, hDp, hDm, hk, ne_of_gt hcp, ne_of_gt hcm]
    rw [hρ]; linarith
  · -- Part 3: Pointwise (R-Ctr) equality
    intro P v
    dsimp only
    unfold CtrElectrolyteParams.mVal mElectrolyte
    have hε := ne_of_gt P.hε; have hk := ne_of_gt P.hkBT
    have he := ne_of_gt P.he; have hμ := ne_of_gt P.hμ
    have hz := ne_of_gt P.hz_c; have hD := ne_of_gt P.hD_c
    have hexp := Real.exp_ne_zero v
    field_simp [hε, hk, he, hμ, hz, hD, hexp]
  · -- Part 4: Binary counter-ion-dominated formula and r → 0⁺ limit
    intro P z_co_mag D_co v hz_co hD_co
    constructor
    · intro r hr
      dsimp only
      unfold CtrElectrolyteParams.mVal mElectrolyte
      have hε := ne_of_gt P.hε; have hk := ne_of_gt P.hkBT
      have he := ne_of_gt P.he; have hμ := ne_of_gt P.hμ
      have hz := ne_of_gt P.hz_c; have hD := ne_of_gt P.hD_c
      have hexp := Real.exp_ne_zero v
      have hden_pos : 0 < 1 + D_co / P.D_c * (z_co_mag / P.z_c) ^ 2 * r := by
        have := P.hD_c; have := P.hz_c; positivity
      have hden_ne := ne_of_gt hden_pos
      have hσ_pos : 0 < P.D_c / P.kBT * (P.z_c * P.e) ^ 2 *
          (P.ε * P.kBT / (P.z_c ^ 2 * P.e ^ 2) * Real.exp v) +
          D_co / P.kBT * (z_co_mag * P.e) ^ 2 *
          (r * (P.ε * P.kBT / (P.z_c ^ 2 * P.e ^ 2) * Real.exp v)) := by
        have := P.hD_c; have := P.hkBT; have := P.hz_c; have := P.he; have := P.hε
        have := Real.exp_pos v; positivity
      field_simp [hε, hk, he, hμ, hz, hD, hexp, hden_ne, ne_of_gt hσ_pos]
    · have hcont : ContinuousAt (fun r : ℝ =>
          (1 - (z_co_mag / P.z_c) * r) ^ 2 /
          (1 + (D_co / P.D_c) * (z_co_mag / P.z_c) ^ 2 * r)) 0 := by
        refine ContinuousAt.div ?_ ?_ (by norm_num)
        · fun_prop
        · fun_prop
      have hval : (1 - (z_co_mag / P.z_c) * (0 : ℝ)) ^ 2 /
          (1 + (D_co / P.D_c) * (z_co_mag / P.z_c) ^ 2 * 0) = 1 := by norm_num
      simpa [hval] using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ici (0 : ℝ)))

end ElectrokineticTransportLaw.Proofs.Thm1Master
