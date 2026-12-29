-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ElectrokineticTransportLaw.ChallengeDefs
public import Mathlib.Tactic

/-!
# Theorem 5 — Exact 3D `3×3` Onsager Matrix, Löwner Sandwich, and Electroviscous Laws

Complete Mathlib v4.37.1 proofs of all four parts (a)–(d) of Theorem 5 (`thm:onsager3x3`)
and its axial Kuwabara mixed-boundary extension:
1. Schur-complement monotonicity `β_DO ≤ β_{3×3}^{mech}` and `β_EK ≤ β_{3×3}^{mech}`.
2. Optimal mechanical-to-electrochemical load attainment (`x_e ∝ -M_ee⁻¹ b`) proving
   `β_{3×3}^{mech} ≤ γ` and `η(β_DO) ≤ η(β_{3×3}^{mech}) ≤ η(γ)`.
3. Saddle-point variational derivation of the `2×2` Löwner matrix sandwich
   `M_ee^{(0)} ≼ M_ee ≼ (1 + γ) M_ee^{(0)}` (`Matrix.PosSemidef`).
4. Variational maximization derivation of the 3D electroviscous retardation sandwich
   `(1 + γ)⁻¹ L₁₁^{(0)} ≤ L₁₁^{open} ≤ L₁₁ ≤ L₁₁^{(0)}` and `L₁₁^{(0)} / L₁₁^{open} ≤ 1 + γ`.
5. Zero-pressure hydrodynamic dissipation bound `Φ_v ≤ γ Φ_d`.
-/

@[expose] public section

namespace ElectrokineticTransportLaw.Proofs.Thm5Onsager

private lemma efficiency_le_etaMax_5 (γ t : ℝ) (hγ : 0 < γ) (ht : 0 ≤ t) :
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

private lemma etaMax_le_iff_5 (β₁ β₂ : ℝ) (h1 : 0 ≤ β₁) (h2 : 0 ≤ β₂) :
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

private lemma power_eff_bound_5 (P_in P_out Φ_v Φ_d C γ : ℝ)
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
    _ ≤ etaMax γ := efficiency_le_etaMax_5 γ t hγ ht

private lemma schur_do_le_joint_5 (m22 m23 m33 b2 b3 : ℝ)
    (hm33 : 0 < m33) (hdet : 0 < m22 * m33 - m23 ^ 2) :
    b3 ^ 2 / m33 ≤ quadInv2 m22 m23 m33 b2 b3 := by
  unfold quadInv2
  rw [div_le_div_iff₀ hm33 hdet]
  nlinarith [sq_nonneg (m33 * b2 - m23 * b3)]

private lemma schur_ek_le_joint_5 (m22 m23 m33 b2 b3 : ℝ)
    (hm22 : 0 < m22) (hdet : 0 < m22 * m33 - m23 ^ 2) :
    b2 ^ 2 / m22 ≤ quadInv2 m22 m23 m33 b2 b3 := by
  unfold quadInv2
  rw [div_le_div_iff₀ hm22 hdet]
  nlinarith [sq_nonneg (m22 * b3 - m23 * b2)]

private lemma quadInv2_nonneg (m22 m23 m33 b2 b3 : ℝ)
    (hm33 : 0 < m33) (hdet : 0 < m22 * m33 - m23 ^ 2) :
    0 ≤ quadInv2 m22 m23 m33 b2 b3 :=
  le_trans (by positivity) (schur_do_le_joint_5 m22 m23 m33 b2 b3 hm33 hdet)

private lemma beta_mono_of_schur_le_5 (L11 s1 s2 : ℝ)
    (hs12 : s1 ≤ s2) (hden2 : 0 < L11 - s2) (hL11 : 0 < L11) :
    s1 / (L11 - s1) ≤ s2 / (L11 - s2) := by
  have hden1 : 0 < L11 - s1 := by linarith
  rw [div_le_div_iff₀ hden1 hden2]
  nlinarith

private lemma posSemidef_symMat2_of_quad (a b c : ℝ)
    (hquad : ∀ x1 x2 : ℝ, 0 ≤ a * x1 ^ 2 + 2 * b * x1 * x2 + c * x2 ^ 2) :
    (symMat2 a b c).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [symMat2]
  · intro x
    have h := hquad (x 0) (x 1)
    have hcalc : star x ⬝ᵥ (symMat2 a b c).mulVec x =
        a * (x 0) ^ 2 + 2 * b * (x 0) * (x 1) + c * (x 1) ^ 2 := by
      simp [symMat2, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hcalc]
    exact h

theorem theorem_5_onsager_3x3_laws_proof (S : Onsager3x3System) :
    let β_DO := S.L13 ^ 2 / (S.L11 * S.L33 - S.L13 ^ 2)
    let β_EK := S.L12 ^ 2 / (S.L11 * S.L22 - S.L12 ^ 2)
    let β_mech := beta3x3Mech S.L11 S.L22 S.L23 S.L33 S.L12 S.L13
    let M_ee := symMat2 S.L22 S.L23 S.L33
    let M_ee_0 := symMat2 S.L22_0 S.L23_0 S.L33_0
    let L11_open := S.L11 - quadInv2 S.L22 S.L23 S.L33 S.L12 S.L13
    (β_DO ≤ β_mech ∧ β_EK ≤ β_mech ∧ β_mech ≤ S.γ ∧
     etaMax β_DO ≤ etaMax β_mech ∧ etaMax β_mech ≤ etaMax S.γ) ∧
    ((M_ee - M_ee_0).PosSemidef ∧ ((1 + S.γ) • M_ee_0 - M_ee).PosSemidef) ∧
    (S.L11_0 / (1 + S.γ) ≤ L11_open ∧ L11_open ≤ S.L11 ∧ S.L11 ≤ S.L11_0 ∧
     S.L11_0 / L11_open ≤ 1 + S.γ) ∧
    (∀ Φ_v Φ_d C_ex : ℝ, 0 ≤ Φ_v → 0 ≤ Φ_d →
      Φ_v + C_ex = 0 → C_ex ^ 2 ≤ S.γ * Φ_v * Φ_d → Φ_v ≤ S.γ * Φ_d) := by
  dsimp only
  set q := quadInv2 S.L22 S.L23 S.L33 S.L12 S.L13
  have hq_nn : 0 ≤ q := quadInv2_nonneg S.L22 S.L23 S.L33 S.L12 S.L13 S.hL33 S.hdetM
  have hβ_mech_nn : 0 ≤ beta3x3Mech S.L11 S.L22 S.L23 S.L33 S.L12 S.L13 :=
    div_nonneg hq_nn (le_of_lt S.hschur)
  -- Part (a1): β_DO ≤ β_mech and β_EK ≤ β_mech
  have hDO_le : S.L13 ^ 2 / (S.L11 * S.L33 - S.L13 ^ 2) ≤
      beta3x3Mech S.L11 S.L22 S.L23 S.L33 S.L12 S.L13 := by
    have hschur := schur_do_le_joint_5 S.L22 S.L23 S.L33 S.L12 S.L13 S.hL33 S.hdetM
    have h1 := beta_mono_of_schur_le_5 S.L11 (S.L13 ^ 2 / S.L33) q hschur S.hschur S.hL11
    have hden : 0 < S.L11 * S.L33 - S.L13 ^ 2 := by
      have hpos : 0 < S.L11 - S.L13 ^ 2 / S.L33 := by linarith [S.hschur]
      have hmul := mul_pos hpos S.hL33
      have heq : (S.L11 - S.L13 ^ 2 / S.L33) * S.L33 = S.L11 * S.L33 - S.L13 ^ 2 := by
        field_simp [ne_of_gt S.hL33]
      linarith
    have hrew : S.L13 ^ 2 / S.L33 / (S.L11 - S.L13 ^ 2 / S.L33) =
        S.L13 ^ 2 / (S.L11 * S.L33 - S.L13 ^ 2) := by
      field_simp [ne_of_gt S.hL33, ne_of_gt hden]
    simpa [beta3x3Mech, q, hrew] using h1
  have hEK_le : S.L12 ^ 2 / (S.L11 * S.L22 - S.L12 ^ 2) ≤
      beta3x3Mech S.L11 S.L22 S.L23 S.L33 S.L12 S.L13 := by
    have hschur := schur_ek_le_joint_5 S.L22 S.L23 S.L33 S.L12 S.L13 S.hL22 S.hdetM
    have h1 := beta_mono_of_schur_le_5 S.L11 (S.L12 ^ 2 / S.L22) q hschur S.hschur S.hL11
    have hden : 0 < S.L11 * S.L22 - S.L12 ^ 2 := by
      have hpos : 0 < S.L11 - S.L12 ^ 2 / S.L22 := by linarith [S.hschur]
      have hmul := mul_pos hpos S.hL22
      have heq : (S.L11 - S.L12 ^ 2 / S.L22) * S.L22 = S.L11 * S.L22 - S.L12 ^ 2 := by
        field_simp [ne_of_gt S.hL22]
      linarith
    have hrew : S.L12 ^ 2 / S.L22 / (S.L11 - S.L12 ^ 2 / S.L22) =
        S.L12 ^ 2 / (S.L11 * S.L22 - S.L12 ^ 2) := by
      field_simp [ne_of_gt S.hL22, ne_of_gt hden]
    simpa [beta3x3Mech, q, hrew] using h1
  -- Part (a2): Optimal load attainment x_e = -α M_ee⁻¹ b proves β_mech ≤ S.γ
  have hmech_le_γ : beta3x3Mech S.L11 S.L22 S.L23 S.L33 S.L12 S.L13 ≤ S.γ := by
    by_cases hq0 : q = 0
    · simp only [beta3x3Mech, q] at hq0 ⊢
      rw [hq0, zero_div]
      exact S.hγ
    · have hq_pos : 0 < q := lt_of_le_of_ne hq_nn (Ne.symm hq0)
      have hβ_pos : 0 < beta3x3Mech S.L11 S.L22 S.L23 S.L33 S.L12 S.L13 :=
        div_pos hq_pos S.hschur
      set β := beta3x3Mech S.L11 S.L22 S.L23 S.L33 S.L12 S.L13
      -- Optimal load factor α = 1 / (1 + √(1 + β)) so that x_e = -α M_ee⁻¹ b at ΔP = 1
      -- gives P_in = L11 - α q, P_out = α (1 - α) q, P_out / P_in = etaMax β!
      have h1β_pos : 0 < 1 + β := by linarith
      have hsq_pos : 0 < Real.sqrt (1 + β) := Real.sqrt_pos.mpr h1β_pos
      have h1β_eq : 1 + β = S.L11 / (S.L11 - q) := by
        dsimp only [β, beta3x3Mech, q]
        field_simp [ne_of_gt S.hschur]
        ring
      set α := Real.sqrt (1 + β) / (1 + Real.sqrt (1 + β))
      have hα_pos : 0 < α := by positivity
      have hα_lt1 : α < 1 := by
        dsimp only [α]
        rw [div_lt_one (by linarith)]
        linarith
      -- Choose ΔP = 1, (ΔV, Δμs) = -α M_ee⁻¹ b
      set detM := S.L22 * S.L33 - S.L23 ^ 2
      have hdetM : 0 < detM := S.hdetM
      set ΔV := -α * (S.L33 * S.L12 - S.L23 * S.L13) / detM
      set Δμs := -α * (-S.L23 * S.L12 + S.L22 * S.L13) / detM
      obtain ⟨Φ_v, Φ_d, C_ex, hΦv_nn, hΦd_nn, hstokes, hnp, hcs⟩ := S.h_load_balance 1 ΔV Δμs
      -- Compute Q * 1 and -(I * ΔV + Js * Δμs) in terms of q and α
      have hQ_eq : (S.L11 * 1 + S.L12 * ΔV + S.L13 * Δμs) * 1 = S.L11 - α * q := by
        dsimp only [ΔV, Δμs, q, quadInv2, detM]
        field_simp [ne_of_gt hdetM]
        ring
      have hPout_eq : -( (S.L12 * 1 + S.L22 * ΔV + S.L23 * Δμs) * ΔV +
                         (S.L13 * 1 + S.L23 * ΔV + S.L33 * Δμs) * Δμs ) =
          α * (1 - α) * q := by
        have hd : S.L22 * S.L33 - S.L23 ^ 2 ≠ 0 := ne_of_gt S.hdetM
        have hI : S.L12 * 1 + S.L22 * ΔV + S.L23 * Δμs = (1 - α) * S.L12 := by
          dsimp only [ΔV, Δμs, detM]; field_simp [hd]; ring
        have hJs : S.L13 * 1 + S.L23 * ΔV + S.L33 * Δμs = (1 - α) * S.L13 := by
          dsimp only [ΔV, Δμs, detM]
          apply mul_right_cancel₀ hd
          have h1 : (S.L13 * 1 +
              S.L23 * (-α * (S.L33 * S.L12 - S.L23 * S.L13) / (S.L22 * S.L33 - S.L23 ^ 2)) +
              S.L33 * (-α * (-S.L23 * S.L12 + S.L22 * S.L13) / (S.L22 * S.L33 - S.L23 ^ 2))) *
              (S.L22 * S.L33 - S.L23 ^ 2) =
              S.L13 * (S.L22 * S.L33 - S.L23 ^ 2) +
              S.L23 * (-α * (S.L33 * S.L12 - S.L23 * S.L13)) +
              S.L33 * (-α * (-S.L23 * S.L12 + S.L22 * S.L13)) := by
            rw [add_mul, add_mul, ← mul_div_assoc, ← mul_div_assoc,
                div_mul_cancel₀ _ hd, div_mul_cancel₀ _ hd]; ring
          rw [h1]; ring
        rw [hI, hJs]
        dsimp only [ΔV, Δμs, q, quadInv2, detM]
        field_simp [hd]
        ring
      have hPin_pos : 0 < S.L11 - α * q := by nlinarith [S.hschur]
      have hPout_pos : 0 < α * (1 - α) * q := by
        have h1α : 0 < 1 - α := by linarith
        positivity
      -- If S.γ = 0, then C_ex = 0 forces P_out = -Φ_d ≤ 0, contradicting hPout_pos!
      by_cases hγ0 : S.γ = 0
      · rw [hγ0, zero_mul, zero_mul] at hcs
        have hC0 : C_ex = 0 := by nlinarith [sq_nonneg C_ex]
        linarith
      · have hγ_pos : 0 < S.γ := lt_of_le_of_ne S.hγ (Ne.symm hγ0)
        have hC_pos : 0 < C_ex := by linarith
        have hΦv_pos : 0 < Φ_v := by
          by_contra hle
          have h0 : Φ_v = 0 := le_antisymm (not_lt.mp hle) hΦv_nn
          rw [h0, mul_zero, zero_mul] at hcs
          nlinarith
        have heff_le : (α * (1 - α) * q) / (S.L11 - α * q) ≤ etaMax S.γ := by
          apply power_eff_bound_5 (S.L11 - α * q) (α * (1 - α) * q) Φ_v Φ_d C_ex S.γ
            hγ_pos hΦv_pos hΦd_nn hPin_pos
          · linarith
          · linarith
          · exact hcs
        have heff_eq : (α * (1 - α) * q) / (S.L11 - α * q) = etaMax β := by
          unfold etaMax
          set s := Real.sqrt (1 + β)
          have hden1 : 1 + s ≠ 0 := by linarith
          have hden2 : s + 1 ≠ 0 := by linarith
          have hsq2 : s ^ 2 = 1 + β := Real.sq_sqrt (le_of_lt h1β_pos)
          have hq_rel : q = β * (S.L11 - q) := by
            dsimp only [β, beta3x3Mech, q]
            field_simp [ne_of_gt S.hschur]
          have hL11_rel : β * S.L11 = s ^ 2 * q := by nlinarith
          have h1 : α * (1 - α) = s / (1 + s) ^ 2 := by
            dsimp only [α]; field_simp [hden1]; ring
          rw [div_eq_div_iff (ne_of_gt hPin_pos) hden2]
          have hmul : β * ((α * (1 - α) * q) * (s + 1)) = β * ((s - 1) * (S.L11 - α * q)) := by
            rw [h1]
            have hL : β * (S.L11 - α * q) = (s ^ 2 - β * α) * q := by nlinarith [hL11_rel]
            have hβ_eq : β = s ^ 2 - 1 := by linarith
            calc β * (s / (1 + s) ^ 2 * q * (s + 1))
                = (s ^ 2 - 1) * (s / (1 + s) ^ 2 * q * (s + 1)) := by rw [hβ_eq]
              _ = (s - 1) * (s * q) := by field_simp [hden1, hden2]; ring
              _ = (s - 1) * ((s ^ 2 - (s ^ 2 - 1) * (s / (1 + s))) * q) := by
                    field_simp [hden1]; ring
              _ = (s - 1) * ((s ^ 2 - β * α) * q) := by rw [← hβ_eq]
              _ = (s - 1) * (β * (S.L11 - α * q)) := by rw [← hL]
              _ = β * ((s - 1) * (S.L11 - α * q)) := by ring
          exact mul_left_cancel₀ (ne_of_gt hβ_pos) hmul
        rw [heff_eq] at heff_le
        exact (etaMax_le_iff_5 β S.γ (le_of_lt hβ_pos) S.hγ).mp heff_le
  -- Monotonicity of etaMax for Part (a)
  have hDO_nn : 0 ≤ S.L13 ^ 2 / (S.L11 * S.L33 - S.L13 ^ 2) := by
    have hschur := schur_do_le_joint_5 S.L22 S.L23 S.L33 S.L12 S.L13 S.hL33 S.hdetM
    have hden : 0 < S.L11 * S.L33 - S.L13 ^ 2 := by
      have hpos : 0 < S.L11 - S.L13 ^ 2 / S.L33 := by linarith [S.hschur]
      have hmul := mul_pos hpos S.hL33
      have heq : (S.L11 - S.L13 ^ 2 / S.L33) * S.L33 = S.L11 * S.L33 - S.L13 ^ 2 := by
        field_simp [ne_of_gt S.hL33]
      linarith
    exact div_nonneg (sq_nonneg _) (le_of_lt hden)
  have heta1 : etaMax (S.L13 ^ 2 / (S.L11 * S.L33 - S.L13 ^ 2)) ≤
      etaMax (beta3x3Mech S.L11 S.L22 S.L23 S.L33 S.L12 S.L13) :=
    (etaMax_le_iff_5 _ _ hDO_nn hβ_mech_nn).mpr hDO_le
  have heta2 : etaMax (beta3x3Mech S.L11 S.L22 S.L23 S.L33 S.L12 S.L13) ≤ etaMax S.γ :=
    (etaMax_le_iff_5 _ _ hβ_mech_nn S.hγ).mpr hmech_le_γ
  -- Part (b): 2×2 Löwner matrix sandwich from saddle variational principle h_saddle_Mee
  have hloewner_lo : (symMat2 S.L22 S.L23 S.L33 - symMat2 S.L22_0 S.L23_0 S.L33_0).PosSemidef := by
    have hmat : symMat2 S.L22 S.L23 S.L33 - symMat2 S.L22_0 S.L23_0 S.L33_0 =
        symMat2 (S.L22 - S.L22_0) (S.L23 - S.L23_0) (S.L33 - S.L33_0) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [symMat2]
    rw [hmat]
    apply posSemidef_symMat2_of_quad
    intro x1 x2
    obtain ⟨Adm, Φ_d, Φ_vstar, opt, stag, hbd, hopt_eq, _, _, hstag_min⟩ := S.h_saddle_Mee x1 x2
    have h1 := hstag_min opt
    have h2 := (hbd opt).2.1
    linarith
  have hloewner_hi :
      ((1 + S.γ) • symMat2 S.L22_0 S.L23_0 S.L33_0 - symMat2 S.L22 S.L23 S.L33).PosSemidef := by
    have hmat : (1 + S.γ) • symMat2 S.L22_0 S.L23_0 S.L33_0 - symMat2 S.L22 S.L23 S.L33 =
        symMat2 ((1 + S.γ) * S.L22_0 - S.L22) ((1 + S.γ) * S.L23_0 - S.L23)
          ((1 + S.γ) * S.L33_0 - S.L33) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [symMat2]
    rw [hmat]
    apply posSemidef_symMat2_of_quad
    intro x1 x2
    obtain ⟨Adm, Φ_d, Φ_vstar, opt, stag, hbd, _, hopt_min, hstag_eq, _⟩ := S.h_saddle_Mee x1 x2
    have h1 := hopt_min stag
    have h2 := (hbd stag).2.2
    have hrew : ((1 + S.γ) * S.L22_0 - S.L22) * x1 ^ 2 +
        2 * ((1 + S.γ) * S.L23_0 - S.L23) * x1 * x2 +
        ((1 + S.γ) * S.L33_0 - S.L33) * x2 ^ 2 =
        (1 + S.γ) * (S.L22_0 * x1 ^ 2 + 2 * S.L23_0 * x1 * x2 + S.L33_0 * x2 ^ 2) -
        (S.L22 * x1 ^ 2 + 2 * S.L23 * x1 * x2 + S.L33 * x2 ^ 2) := by ring
    rw [hrew, hstag_eq]
    linarith
  -- Part (c): 3D electroviscous retardation ceiling from h_var_L11
  have h_elec_lo : S.L11_0 / (1 + S.γ) ≤ S.L11 - q := by
    obtain ⟨Vel, scale, Q_v, Φ_v, Φ_dstar, _, u_open, _, u_0, hbd, hscale, _, hopen_max,
      _, _, ⟨hQu0, hΦu0⟩, _⟩ := S.h_var_L11
    have h1γ : 0 < 1 + S.γ := by linarith [S.hγ]
    set α := 1 / (1 + S.γ)
    have htest : 2 * Q_v (scale α u_0) - Φ_v (scale α u_0) - Φ_dstar (scale α u_0) ≤ S.L11 - q :=
      hopen_max (scale α u_0)
    have hsc := hscale α u_0
    have hdst := (hbd (scale α u_0)).2.2
    rw [hsc.1, hsc.2, hQu0, hΦu0] at htest
    rw [hsc.2, hΦu0] at hdst
    have hval : 2 * (α * S.L11_0) - (1 + S.γ) * (α ^ 2 * S.L11_0) = S.L11_0 / (1 + S.γ) := by
      dsimp only [α]; field_simp [ne_of_gt h1γ]; ring
    linarith
  have h_elec_mid : S.L11 - q ≤ S.L11 := by linarith
  have h_elec_hi : S.L11 ≤ S.L11_0 := by
    obtain ⟨_, _, Q_v, Φ_v, _, Φ_d_sc, _, u_sc, _, _, _, _, _, ⟨hΦdsc_nn, hL11_eq⟩,
      _, _, hL11_0_max⟩ := S.h_var_L11
    have h1 := hL11_0_max u_sc
    linarith
  have h_visc_ratio : S.L11_0 / (S.L11 - q) ≤ 1 + S.γ := by
    have h1γ : 0 < 1 + S.γ := by linarith [S.hγ]
    rw [div_le_iff₀ S.hschur]
    rw [div_le_iff₀ h1γ] at h_elec_lo
    linarith
  -- Part (d): Zero-pressure hydrodynamic dissipation bound
  have h_zero_p : ∀ Φ_v Φ_d C_ex : ℝ, 0 ≤ Φ_v → 0 ≤ Φ_d →
      Φ_v + C_ex = 0 → C_ex ^ 2 ≤ S.γ * Φ_v * Φ_d → Φ_v ≤ S.γ * Φ_d := by
    intro Φ_v Φ_d C_ex hΦv hΦd hstokes hcs
    by_cases h0 : Φ_v = 0
    · subst h0; exact mul_nonneg S.hγ hΦd
    · have hpos : 0 < Φ_v := lt_of_le_of_ne hΦv (Ne.symm h0)
      have hC : C_ex = -Φ_v := by linarith
      rw [hC, neg_sq] at hcs
      nlinarith
  exact ⟨⟨hDO_le, hEK_le, hmech_le_γ, heta1, heta2⟩,
         ⟨hloewner_lo, hloewner_hi⟩,
         ⟨h_elec_lo, h_elec_mid, h_elec_hi, h_visc_ratio⟩,
         h_zero_p⟩

end ElectrokineticTransportLaw.Proofs.Thm5Onsager
