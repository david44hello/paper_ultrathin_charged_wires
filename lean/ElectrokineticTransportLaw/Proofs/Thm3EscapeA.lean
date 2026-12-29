-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ElectrokineticTransportLaw.ChallengeDefs
public import ElectrokineticTransportLaw.Proofs.Thm3RadialCore
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section

namespace ElectrokineticTransportLaw.Proofs.Thm3EscapeA

open MeasureTheory Filter Topology
open ElectrokineticTransportLaw.Proofs.Thm3RadialCore (tendsto_etaMax_atTop)

/-! ### Theorem 3(a3): Periodic Square Lattice Troyanov Escape -/

theorem theorem_3a3_periodic_lattice_escape_proof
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
    Tendsto (fun a : ℝ => etaMax (β_EK a)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  intro β_migr β_EK
  have hpi : 0 < Real.pi := Real.pi_pos
  have hL : 0 < L := T.hL
  have hξ0 : 0 < ξ := T.hξ0
  -- 1. Uniform convective residual bound
  have h1 : ∀ a : ℝ, 0 < a → a < L / 2 →
      T.B_conv a - (T.L12 a) ^ 2 / T.L11 a ≤ T.gradFNormSq := by
    intro a ha ha2
    have hw_nn : 0 ≤ T.gradWNorm a := T.hgradW_nn a ha ha2
    have hw_le : T.gradWNorm a ≤ Real.sqrt T.gradFNormSq := by
      by_contra hlt
      push Not at hlt
      have hw_pos : 0 < T.gradWNorm a := lt_of_le_of_lt (Real.sqrt_nonneg _) hlt
      have hmul : Real.sqrt T.gradFNormSq * T.gradWNorm a < (T.gradWNorm a) ^ 2 := by
        simpa only [sq] using mul_lt_mul_of_pos_right hlt hw_pos
      linarith [T.h_weak_orth a ha ha2]
    have hw_sq : (T.gradWNorm a) ^ 2 ≤ T.gradFNormSq := by
      calc (T.gradWNorm a) ^ 2
          ≤ (Real.sqrt T.gradFNormSq) ^ 2 := pow_le_pow_left₀ hw_nn hw_le 2
        _ = T.gradFNormSq := Real.sq_sqrt T.hgradF_nn
    exact (T.h_BA_le_w a ha ha2).2.trans hw_sq
  -- Shared log(L / a) → +∞ as a → 0⁺
  have h_log_top : Tendsto (fun a : ℝ => Real.log (L / a))
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    have hLa : Tendsto (fun a : ℝ => L / a) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
      (tendsto_inv_nhdsGT_zero.const_mul_atTop hL).congr (fun a => (div_eq_mul_inv L a).symm)
    exact Real.tendsto_log_atTop.comp hLa
  -- 2. O(1) asymptotic error for β_migr
  obtain ⟨C_c, hCc_pos, hCoh_as⟩ := T.hCoh_asymp
  obtain ⟨C_11, hC11_pos, hL11_as⟩ := T.hL11_asymp
  obtain ⟨C_12, hC12_pos, hL12_as⟩ := T.hL12_asymp
  let r : ℝ := 2 - 2 * ξ
  have hr : 0 < r := by dsimp only [r]; linarith [T.hξ1]
  let M₀ : ℝ := max 1 (4 * Real.pi * C_11)
  let η_c : ℝ := (2 * Real.pi * ξ / C_c) ^ (1 / r)
  have hηc_pos : 0 < η_c := Real.rpow_pos_of_pos (by positivity) (1 / r)
  let δ₀ : ℝ := min (L / 4) (min (L * Real.exp (-M₀)) η_c)
  have hδ₀_pos : 0 < δ₀ :=
    lt_min (by positivity) (lt_min (by positivity) hηc_pos)
  let K_num : ℝ :=
    (p / 2) * (4 * ξ * C_12 + C_12 ^ 2) +
    (ξ * p / (2 * Real.pi)) * (C_c * (L ^ r / r)) +
    6 * Real.pi * ξ ^ 2 * p * C_11
  have hLr_pos : 0 < L ^ r := Real.rpow_pos_of_pos hL r
  have hKnum_pos : 0 < K_num := by dsimp only [K_num]; positivity
  let C_migr : ℝ := K_num / (ξ / 2)
  have hCmigr_pos : 0 < C_migr := by dsimp only [C_migr]; positivity
  have h_core : ∀ a : ℝ, 0 < a → a < δ₀ →
      2 * Real.pi * ξ ≤ T.C_oh a ∧
      T.C_oh a ≤ 6 * Real.pi * ξ ∧
      1 < Real.log (L / a) ∧
      |β_migr a - ξ * p * Real.log (L / a)| ≤ C_migr := by
    intro a ha haδ
    have ha_L4 : a < L / 4 := lt_of_lt_of_le haδ (min_le_left _ _)
    have ha_exp : a < L * Real.exp (-M₀) :=
      lt_of_lt_of_le haδ ((min_le_right _ _).trans (min_le_left _ _))
    have ha_η : a < η_c :=
      lt_of_lt_of_le haδ ((min_le_right _ _).trans (min_le_right _ _))
    set Λ := Real.log (L / a)
    have hexp_lt : Real.exp M₀ < L / a := by
      rw [lt_div_iff₀ ha]
      have h1' : a < L / Real.exp M₀ := by
        rwa [div_eq_mul_inv, ← Real.exp_neg]
      have h2' : a * Real.exp M₀ < L := (lt_div_iff₀ (Real.exp_pos M₀)).mp h1'
      linarith
    have hM_lt_Λ : M₀ < Λ := by
      have := Real.log_lt_log (Real.exp_pos M₀) hexp_lt
      rwa [Real.log_exp] at this
    have hΛ1 : 1 < Λ := lt_of_le_of_lt (le_max_left _ _) hM_lt_Λ
    have hΛ_pos : 0 < Λ := by linarith
    have hΛ_C11 : 4 * Real.pi * C_11 < Λ := lt_of_le_of_lt (le_max_right _ _) hM_lt_Λ
    have har_lt : C_c * a ^ r < 2 * Real.pi * ξ := by
      have hbase_nn : 0 ≤ 2 * Real.pi * ξ / C_c := by positivity
      have hpow : a ^ r < η_c ^ r := Real.rpow_lt_rpow ha.le ha_η hr
      have hη_pow : η_c ^ r = 2 * Real.pi * ξ / C_c := by
        dsimp only [η_c]
        rw [← Real.rpow_mul hbase_nn, one_div_mul_cancel hr.ne', Real.rpow_one]
      rw [hη_pow] at hpow
      have hpow2 : a ^ r * C_c < 2 * Real.pi * ξ := (lt_div_iff₀ hCc_pos).mp hpow
      linarith
    have har_Λ : a ^ r * Λ ≤ L ^ r / r := by
      have hLa_pos : 0 < L / a := div_pos hL ha
      have hLa_r_pos : 0 < (L / a) ^ r := Real.rpow_pos_of_pos hLa_pos r
      have hl1 : r * Λ = Real.log ((L / a) ^ r) := (Real.log_rpow hLa_pos r).symm
      have hl2 : Real.log ((L / a) ^ r) ≤ (L / a) ^ r - 1 :=
        Real.log_le_sub_one_of_pos hLa_r_pos
      have hl3 : (L / a) ^ r = L ^ r / a ^ r := Real.div_rpow hL.le ha.le r
      have har_pos : 0 < a ^ r := Real.rpow_pos_of_pos ha r
      have hl4 : r * Λ ≤ L ^ r / a ^ r := by linarith
      have hl5 : (r * Λ) * a ^ r ≤ L ^ r := (le_div_iff₀ har_pos).mp hl4
      exact (le_div_iff₀ hr).mpr (by linarith)
    let Ec := T.C_oh a - 4 * Real.pi * ξ
    have hEc_abs : |Ec| ≤ C_c * a ^ r := (hCoh_as a ha ha_L4).2
    have hEc_bounds := abs_le.mp (hEc_abs.trans har_lt.le)
    have hCoh_lo : 2 * Real.pi * ξ ≤ T.C_oh a := by dsimp only [Ec] at hEc_bounds; linarith
    have hCoh_hi : T.C_oh a ≤ 6 * Real.pi * ξ := by dsimp only [Ec] at hEc_bounds; linarith
    have hCoh_pos : 0 < T.C_oh a := lt_of_lt_of_le (by positivity) hCoh_lo
    let E11 := T.L11 a - (L ^ 4 / (2 * Real.pi)) * Λ
    have hE11_abs : |E11| ≤ C_11 * L ^ 4 := (hL11_as a ha ha_L4).2
    have hC11_le : C_11 * L ^ 4 ≤ (L ^ 4 / (4 * Real.pi)) * Λ := by
      have hmul : (4 * Real.pi * C_11) * (L ^ 4 / (4 * Real.pi)) ≤
          Λ * (L ^ 4 / (4 * Real.pi)) :=
        mul_le_mul_of_nonneg_right hΛ_C11.le (by positivity)
      have heq1 : (4 * Real.pi * C_11) * (L ^ 4 / (4 * Real.pi)) = C_11 * L ^ 4 := by
        field [hpi.ne']
      rw [heq1, mul_comm Λ] at hmul
      exact hmul
    have hL11_lo : (L ^ 4 / (4 * Real.pi)) * Λ ≤ T.L11 a := by
      have hE11_lo := (abs_le.mp hE11_abs).1
      have hhalf : (L ^ 4 / (2 * Real.pi)) * Λ - (L ^ 4 / (4 * Real.pi)) * Λ =
          (L ^ 4 / (4 * Real.pi)) * Λ := by field [hpi.ne']
      dsimp only [E11] at hE11_lo
      linarith
    have hL11_pos : 0 < T.L11 a := lt_of_lt_of_le (by positivity) hL11_lo
    let E12 := T.L12 a - 2 * ξ * L ^ 2 * Λ
    have hE12_abs : |E12| ≤ C_12 * L ^ 2 := hL12_as a ha ha_L4
    have h_ident : β_migr a - ξ * p * Λ =
        ((p / 2) * (4 * ξ * L ^ 2 * Λ * E12 + E12 ^ 2) -
          ξ * p * (L ^ 4 / (2 * Real.pi)) * Λ * (Λ * Ec) -
          ξ * p * Λ * E11 * T.C_oh a) / (T.L11 a * T.C_oh a) := by
      have hL12_eq : T.L12 a = 2 * ξ * L ^ 2 * Λ + E12 := by dsimp only [E12]; ring
      have hL11_eq : T.L11 a = (L ^ 4 / (2 * Real.pi)) * Λ + E11 := by dsimp only [E11]; ring
      have hCoh_eq : T.C_oh a = 4 * Real.pi * ξ + Ec := by dsimp only [Ec]; ring
      dsimp only [β_migr]
      have h1 : (p / 2) * ((T.L12 a) ^ 2 / T.L11 a) / T.C_oh a - ξ * p * Λ =
          ((p / 2) * (T.L12 a) ^ 2 - ξ * p * Λ * T.L11 a * T.C_oh a) / (T.L11 a * T.C_oh a) := by
        field [hL11_pos.ne', hCoh_pos.ne']
      rw [h1]
      congr 1
      rw [hL12_eq, hL11_eq, hCoh_eq]
      field [hpi.ne']
    -- Term-by-term numerator bound
    have ht1a : |4 * ξ * L ^ 2 * Λ * E12| ≤ (4 * ξ * C_12) * (L ^ 4 * Λ) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 4 * ξ * L ^ 2 * Λ)]
      calc 4 * ξ * L ^ 2 * Λ * |E12|
          ≤ 4 * ξ * L ^ 2 * Λ * (C_12 * L ^ 2) :=
            mul_le_mul_of_nonneg_left hE12_abs (by positivity)
        _ = (4 * ξ * C_12) * (L ^ 4 * Λ) := by ring
    have ht1b : |E12 ^ 2| ≤ C_12 ^ 2 * (L ^ 4 * Λ) := by
      rw [abs_pow]
      calc |E12| ^ 2
          ≤ (C_12 * L ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hE12_abs 2
        _ = C_12 ^ 2 * (L ^ 4 * 1) := by ring
        _ ≤ C_12 ^ 2 * (L ^ 4 * Λ) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hΛ1.le (by positivity)) (by positivity)
    have ht1 : |(p / 2) * (4 * ξ * L ^ 2 * Λ * E12 + E12 ^ 2)| ≤
        ((p / 2) * (4 * ξ * C_12 + C_12 ^ 2)) * (L ^ 4 * Λ) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < p / 2)]
      have hsum := (abs_add_le (4 * ξ * L ^ 2 * Λ * E12) (E12 ^ 2)).trans (add_le_add ht1a ht1b)
      have := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ p / 2)
      linarith
    have hΛEc : |Λ * Ec| ≤ C_c * (L ^ r / r) := by
      rw [abs_mul, abs_of_pos hΛ_pos]
      calc Λ * |Ec|
          ≤ Λ * (C_c * a ^ r) := mul_le_mul_of_nonneg_left hEc_abs hΛ_pos.le
        _ = C_c * (a ^ r * Λ) := by ring
        _ ≤ C_c * (L ^ r / r) := mul_le_mul_of_nonneg_left har_Λ hCc_pos.le
    have ht2 : |ξ * p * (L ^ 4 / (2 * Real.pi)) * Λ * (Λ * Ec)| ≤
        ((ξ * p / (2 * Real.pi)) * (C_c * (L ^ r / r))) * (L ^ 4 * Λ) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < ξ * p * (L ^ 4 / (2 * Real.pi)) * Λ)]
      calc ξ * p * (L ^ 4 / (2 * Real.pi)) * Λ * |Λ * Ec|
          ≤ ξ * p * (L ^ 4 / (2 * Real.pi)) * Λ * (C_c * (L ^ r / r)) :=
            mul_le_mul_of_nonneg_left hΛEc (by positivity)
        _ = ((ξ * p / (2 * Real.pi)) * (C_c * (L ^ r / r))) * (L ^ 4 * Λ) := by ring
    have ht3 : |ξ * p * Λ * E11 * T.C_oh a| ≤
        (6 * Real.pi * ξ ^ 2 * p * C_11) * (L ^ 4 * Λ) := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < ξ * p * Λ), abs_of_pos hCoh_pos]
      have hm1 : ξ * p * Λ * |E11| ≤ ξ * p * Λ * (C_11 * L ^ 4) :=
        mul_le_mul_of_nonneg_left hE11_abs (by positivity)
      have hm2 : (ξ * p * Λ * |E11|) * T.C_oh a ≤ (ξ * p * Λ * (C_11 * L ^ 4)) * (6 * Real.pi * ξ) :=
        mul_le_mul hm1 hCoh_hi hCoh_pos.le (by positivity)
      linarith
    have hnum_ub :
        |(p / 2) * (4 * ξ * L ^ 2 * Λ * E12 + E12 ^ 2) -
          ξ * p * (L ^ 4 / (2 * Real.pi)) * Λ * (Λ * Ec) -
          ξ * p * Λ * E11 * T.C_oh a| ≤ K_num * (L ^ 4 * Λ) := by
      have hK : K_num * (L ^ 4 * Λ) =
          ((p / 2) * (4 * ξ * C_12 + C_12 ^ 2)) * (L ^ 4 * Λ) +
          ((ξ * p / (2 * Real.pi)) * (C_c * (L ^ r / r))) * (L ^ 4 * Λ) +
          (6 * Real.pi * ξ ^ 2 * p * C_11) * (L ^ 4 * Λ) := by
        dsimp only [K_num]; ring
      obtain ⟨h1a, h1b⟩ := abs_le.mp ht1
      obtain ⟨h2a, h2b⟩ := abs_le.mp ht2
      obtain ⟨h3a, h3b⟩ := abs_le.mp ht3
      rw [hK, abs_le]
      constructor <;> linarith
    have hden_lo : (ξ / 2) * (L ^ 4 * Λ) ≤ T.L11 a * T.C_oh a := by
      have hm := mul_le_mul hL11_lo hCoh_lo (by positivity) hL11_pos.le
      have heq : ((L ^ 4 / (4 * Real.pi)) * Λ) * (2 * Real.pi * ξ) =
          (ξ / 2) * (L ^ 4 * Λ) := by field [hpi.ne']
      rwa [heq] at hm
    have hden_pos : 0 < T.L11 a * T.C_oh a := mul_pos hL11_pos hCoh_pos
    have hbm_bound : |β_migr a - ξ * p * Λ| ≤ C_migr := by
      rw [h_ident, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
      calc |(p / 2) * (4 * ξ * L ^ 2 * Λ * E12 + E12 ^ 2) -
              ξ * p * (L ^ 4 / (2 * Real.pi)) * Λ * (Λ * Ec) -
              ξ * p * Λ * E11 * T.C_oh a|
          ≤ K_num * (L ^ 4 * Λ) := hnum_ub
        _ = C_migr * ((ξ / 2) * (L ^ 4 * Λ)) := by
            dsimp only [C_migr]; field [hξ0.ne']
        _ ≤ C_migr * (T.L11 a * T.C_oh a) :=
            mul_le_mul_of_nonneg_left hden_lo hCmigr_pos.le
    exact ⟨hCoh_lo, hCoh_hi, hΛ1, hbm_bound⟩
  have h2 : ∃ C > 0, ∃ δ > 0, ∀ a : ℝ, 0 < a → a < δ →
      |β_migr a - ξ * p * Real.log (L / a)| ≤ C :=
    ⟨C_migr, hCmigr_pos, δ₀, hδ₀_pos, fun a ha haδ => (h_core a ha haδ).2.2.2⟩
  -- 3. β_migr a / (p * log(L/a)) → ξ
  have h3 : Tendsto (fun a : ℝ => β_migr a / (p * Real.log (L / a)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ξ) := by
    have h_err : Tendsto (fun a : ℝ => (C_migr / p) * (Real.log (L / a))⁻¹)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h := tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp h_log_top) (a := C_migr / p)
      rw [mul_zero] at h
      exact h
    have hlb : Tendsto (fun a : ℝ => ξ - (C_migr / p) * (Real.log (L / a))⁻¹)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ξ) := by
      have h := tendsto_const_nhds.sub h_err (a := ξ)
      rw [sub_zero] at h
      exact h
    have hub : Tendsto (fun a : ℝ => ξ + (C_migr / p) * (Real.log (L / a))⁻¹)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ξ) := by
      have h := tendsto_const_nhds.add h_err (a := ξ)
      rw [add_zero] at h
      exact h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb hub ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT hδ₀_pos] with a ⟨ha, haδ⟩
      obtain ⟨_, _, hΛ1, hbm⟩ := h_core a ha haδ
      have hpΛ : 0 < p * Real.log (L / a) := mul_pos hp (by linarith)
      have hlo := (abs_le.mp hbm).1
      rw [le_div_iff₀ hpΛ]
      have hcalc : (ξ - (C_migr / p) * (Real.log (L / a))⁻¹) * (p * Real.log (L / a)) =
          ξ * p * Real.log (L / a) - C_migr := by
        have hΛ_ne : Real.log (L / a) ≠ 0 := by linarith
        field [hp.ne', hΛ_ne]
      rw [hcalc]
      linarith
    · filter_upwards [Ioo_mem_nhdsGT hδ₀_pos] with a ⟨ha, haδ⟩
      obtain ⟨_, _, hΛ1, hbm⟩ := h_core a ha haδ
      have hpΛ : 0 < p * Real.log (L / a) := mul_pos hp (by linarith)
      have hhi := (abs_le.mp hbm).2
      rw [div_le_iff₀ hpΛ]
      have hcalc : (ξ + (C_migr / p) * (Real.log (L / a))⁻¹) * (p * Real.log (L / a)) =
          ξ * p * Real.log (L / a) + C_migr := by
        have hΛ_ne : Real.log (L / a) ≠ 0 := by linarith
        field [hp.ne', hΛ_ne]
      rw [hcalc]
      linarith
  -- 4. Two-sided Θ(log(L/a)) bounds for β_EK
  let M₁ : ℝ := 2 * C_migr / (ξ * p)
  let δ₁ : ℝ := min δ₀ (L * Real.exp (-M₁))
  have hδ₁_pos : 0 < δ₁ := lt_min hδ₀_pos (by positivity)
  let D_hi : ℝ := 6 * Real.pi * ξ + (p / 2) * T.gradFNormSq
  have hDhi_pos : 0 < D_hi := by
    have := T.hgradF_nn
    dsimp only [D_hi]
    positivity
  let c₁ : ℝ := (Real.pi * ξ ^ 2 * p) / D_hi
  let c₂ : ℝ := (9 / 2) * ξ * p
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; positivity
  have hc₂_pos : 0 < c₂ := by dsimp only [c₂]; positivity
  have h4_bounds : ∀ a : ℝ, 0 < a → a < δ₁ →
      c₁ * Real.log (L / a) ≤ β_EK a ∧ β_EK a ≤ c₂ * Real.log (L / a) := by
    intro a ha haδ₁
    have haδ₀ : a < δ₀ := lt_of_lt_of_le haδ₁ (min_le_left _ _)
    have ha_exp1 : a < L * Real.exp (-M₁) := lt_of_lt_of_le haδ₁ (min_le_right _ _)
    have ha_L2 : a < L / 2 := by
      have ha_L4 : a < L / 4 := lt_of_lt_of_le haδ₀ (min_le_left _ _)
      linarith
    obtain ⟨hCoh_lo, hCoh_hi, hΛ1, hbm⟩ := h_core a ha haδ₀
    set Λ := Real.log (L / a)
    have hexp1_lt : Real.exp M₁ < L / a := by
      rw [lt_div_iff₀ ha]
      have h1' : a < L / Real.exp M₁ := by
        rwa [div_eq_mul_inv, ← Real.exp_neg]
      have h2' : a * Real.exp M₁ < L := (lt_div_iff₀ (Real.exp_pos M₁)).mp h1'
      linarith
    have hM1_lt : M₁ < Λ := by
      have := Real.log_lt_log (Real.exp_pos M₁) hexp1_lt
      rwa [Real.log_exp] at this
    have hC_le_half : C_migr ≤ (ξ * p / 2) * Λ := by
      have hmul : M₁ * (ξ * p / 2) ≤ Λ * (ξ * p / 2) :=
        mul_le_mul_of_nonneg_right hM1_lt.le (by positivity)
      have heq : M₁ * (ξ * p / 2) = C_migr := by
        dsimp only [M₁]; field [hξ0.ne', hp.ne']
      linarith
    have hbm_lo : (ξ * p / 2) * Λ ≤ β_migr a := by
      linarith [(abs_le.mp hbm).1]
    have hbm_hi : β_migr a ≤ (3 * ξ * p / 2) * Λ := by
      linarith [(abs_le.mp hbm).2]
    have hCoh_pos : 0 < T.C_oh a := lt_of_lt_of_le (by positivity) hCoh_lo
    have hnum_eq : (p / 2) * ((T.L12 a) ^ 2 / T.L11 a) = T.C_oh a * β_migr a := by
      dsimp only [β_migr]
      field [hCoh_pos.ne']
    have hnum_lo : (Real.pi * ξ ^ 2 * p) * Λ ≤ (p / 2) * ((T.L12 a) ^ 2 / T.L11 a) := by
      rw [hnum_eq]
      have hm := mul_le_mul hCoh_lo hbm_lo (by positivity) hCoh_pos.le
      linarith [show (2 * Real.pi * ξ) * ((ξ * p / 2) * Λ) = (Real.pi * ξ ^ 2 * p) * Λ by ring]
    have hnum_hi : (p / 2) * ((T.L12 a) ^ 2 / T.L11 a) ≤ (9 * Real.pi * ξ ^ 2 * p) * Λ := by
      rw [hnum_eq]
      have hbm_nn : 0 ≤ β_migr a := le_trans (by positivity) hbm_lo
      have hm := mul_le_mul hCoh_hi hbm_hi hbm_nn (by positivity)
      linarith [show (6 * Real.pi * ξ) * ((3 * ξ * p / 2) * Λ) =
          (9 * Real.pi * ξ ^ 2 * p) * Λ by ring]
    have hres_nn : 0 ≤ T.B_conv a - (T.L12 a) ^ 2 / T.L11 a := (T.h_BA_le_w a ha ha_L2).1
    have hres_hi : T.B_conv a - (T.L12 a) ^ 2 / T.L11 a ≤ T.gradFNormSq := h1 a ha ha_L2
    set Den := T.C_oh a + (p / 2) * (T.B_conv a - (T.L12 a) ^ 2 / T.L11 a)
    have hDen_lo : 2 * Real.pi * ξ ≤ Den := by
      dsimp only [Den]
      have : 0 ≤ (p / 2) * (T.B_conv a - (T.L12 a) ^ 2 / T.L11 a) := by positivity
      linarith
    have hDen_hi : Den ≤ D_hi := by
      dsimp only [Den, D_hi]
      have : (p / 2) * (T.B_conv a - (T.L12 a) ^ 2 / T.L11 a) ≤ (p / 2) * T.gradFNormSq :=
        mul_le_mul_of_nonneg_left hres_hi (by positivity)
      linarith
    have hDen_pos : 0 < Den := lt_of_lt_of_le (by positivity) hDen_lo
    constructor
    · change c₁ * Λ ≤ ((p / 2) * ((T.L12 a) ^ 2 / T.L11 a)) / Den
      rw [le_div_iff₀ hDen_pos]
      calc c₁ * Λ * Den
          ≤ c₁ * Λ * D_hi := mul_le_mul_of_nonneg_left hDen_hi (by positivity)
        _ = (Real.pi * ξ ^ 2 * p) * Λ := by
            dsimp only [c₁]; field_simp [hDhi_pos.ne']
        _ ≤ (p / 2) * ((T.L12 a) ^ 2 / T.L11 a) := hnum_lo
    · change ((p / 2) * ((T.L12 a) ^ 2 / T.L11 a)) / Den ≤ c₂ * Λ
      rw [div_le_iff₀ hDen_pos]
      calc (p / 2) * ((T.L12 a) ^ 2 / T.L11 a)
          ≤ (9 * Real.pi * ξ ^ 2 * p) * Λ := hnum_hi
        _ = c₂ * Λ * (2 * Real.pi * ξ) := by dsimp only [c₂]; ring
        _ ≤ c₂ * Λ * Den := mul_le_mul_of_nonneg_left hDen_lo (by positivity)
  have h4 : ∃ c₁ c₂ δ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < δ ∧ ∀ a : ℝ, 0 < a → a < δ →
      c₁ * Real.log (L / a) ≤ β_EK a ∧ β_EK a ≤ c₂ * Real.log (L / a) :=
    ⟨c₁, c₂, δ₁, hc₁_pos, hc₂_pos, hδ₁_pos, h4_bounds⟩
  -- 5. β_EK → atTop and 6. etaMax ∘ β_EK → 1
  have h5 : Tendsto β_EK (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    have hev : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), c₁ * Real.log (L / a) ≤ β_EK a := by
      filter_upwards [Ioo_mem_nhdsGT hδ₁_pos] with a ⟨ha, haδ₁⟩
      exact (h4_bounds a ha haδ₁).1
    exact tendsto_atTop_mono' _ hev (h_log_top.const_mul_atTop hc₁_pos)
  exact ⟨h1, h2, h3, h4, h5, tendsto_etaMax_atTop.comp h5⟩


end ElectrokineticTransportLaw.Proofs.Thm3EscapeA
