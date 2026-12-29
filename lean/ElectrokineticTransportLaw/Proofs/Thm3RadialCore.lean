-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ElectrokineticTransportLaw.RadialDefs
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Tactic
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

namespace ElectrokineticTransportLaw.Proofs.Thm3RadialCore

open MeasureTheory Filter Topology

/-! ### Private Auxiliary Lemmas -/

private lemma ftc_Icc {a b : ℝ} (hab : a ≤ b) {F f : ℝ → ℝ}
    (hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt F (f x) x)
    (hcont : ContinuousOn f (Set.Icc a b)) :
    ∫ x in a..b, f x = F b - F a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · rwa [Set.uIcc_of_le hab]
  · exact ContinuousOn.intervalIntegrable_of_Icc hab hcont

private lemma eq_of_hasDerivAt_zero_Icc {a b : ℝ} (hab : a ≤ b) {F : ℝ → ℝ}
    (hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt F 0 x) :
    F b = F a := by
  have h := ftc_Icc hab (f := fun _ => (0 : ℝ)) hderiv continuousOn_const
  rw [intervalIntegral.integral_zero] at h
  linarith

private lemma sq_intervalIntegral_le (g : ℝ → ℝ) (hg : Continuous g) {a b : ℝ} (hab : a ≤ b) :
    (∫ t in a..b, g t) ^ 2 ≤ (b - a) * ∫ t in a..b, (g t) ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · set I := ∫ t in a..b, g t
    set L := b - a
    have hL : 0 < L := sub_pos.mpr hlt
    have hnn : 0 ≤ ∫ t in a..b, (L * g t - I) ^ 2 :=
      intervalIntegral.integral_nonneg hab (fun t _ => sq_nonneg _)
    have hexp : ∀ t, (L * g t - I) ^ 2 = (L ^ 2 * (g t) ^ 2 - (2 * L * I) * g t) + I ^ 2 := by
      intro t; ring
    simp_rw [hexp] at hnn
    have hi1 : IntervalIntegrable (fun t => L ^ 2 * (g t) ^ 2) volume a b :=
      (continuous_const.mul (hg.pow 2)).intervalIntegrable a b
    have hi2 : IntervalIntegrable (fun t => (2 * L * I) * g t) volume a b :=
      (continuous_const.mul hg).intervalIntegrable a b
    have hi3 : IntervalIntegrable (fun _ : ℝ => I ^ 2) volume a b :=
      intervalIntegrable_const
    rw [intervalIntegral.integral_add (hi1.sub hi2) hi3,
      intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul (L ^ 2),
      intervalIntegral.integral_const_mul (2 * L * I),
      intervalIntegral.integral_const (I ^ 2), smul_eq_mul] at hnn
    change 0 ≤ (L ^ 2 * (∫ t in a..b, (g t) ^ 2) - (2 * L * I) * I) + L * I ^ 2 at hnn
    have halg : (L ^ 2 * (∫ t in a..b, (g t) ^ 2) - (2 * L * I) * I) + L * I ^ 2 =
        L * (L * (∫ t in a..b, (g t) ^ 2) - I ^ 2) := by ring
    rw [halg] at hnn
    have hsub_nn : 0 ≤ L * (∫ t in a..b, (g t) ^ 2) - I ^ 2 := by
      by_contra hneg
      push Not at hneg
      have : L * (L * (∫ t in a..b, (g t) ^ 2) - I ^ 2) < 0 :=
        mul_neg_of_pos_of_neg hL hneg
      linarith
    linarith

private lemma etaMax_lower_bound (β : ℝ) (hβ : 0 ≤ β) :
    1 - 2 / Real.sqrt (1 + β) ≤ etaMax β := by
  unfold etaMax
  set s := Real.sqrt (1 + β)
  have hs : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs1 : 0 < s + 1 := by linarith
  have hdiff : (s - 1) / (s + 1) - (1 - 2 / s) = 2 / (s * (s + 1)) := by
    field_simp [hs.ne', hs1.ne']
    ring
  have hnn : 0 ≤ 2 / (s * (s + 1)) := by positivity
  linarith

lemma tendsto_etaMax_atTop : Tendsto etaMax atTop (nhds 1) := by
  have h1 : Tendsto (fun β : ℝ => Real.sqrt (1 + β) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ)
      (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id))
  have h_inv : Tendsto (fun β : ℝ => (Real.sqrt (1 + β) + 1)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp h1
  have h2 : Tendsto (fun β : ℝ => (1 : ℝ) - 2 * (Real.sqrt (1 + β) + 1)⁻¹) atTop (nhds 1) := by
    have hraw : Tendsto (fun β : ℝ => (1 : ℝ) - 2 * (Real.sqrt (1 + β) + 1)⁻¹) atTop
        (nhds ((1 : ℝ) - 2 * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul h_inv)
    norm_num at hraw
    exact hraw
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with β hβ
  unfold etaMax
  set s := Real.sqrt (1 + β)
  have hs1 : 0 < s + 1 := by
    have : 0 ≤ s := Real.sqrt_nonneg (1 + β)
    linarith
  field_simp [hs1.ne']
  ring

private lemma exp_wManning_eq {s : ℝ} (hs : s < 1) :
    Real.exp (wManning s) = 2 / (1 - s) ^ 2 := by
  have h1 : 0 < 1 - s := sub_pos.mpr hs
  unfold wManning
  rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2), two_mul,
    Real.exp_add, Real.exp_log h1]
  ring

private lemma hasDerivAt_wManning {s : ℝ} (hs : s < 1) :
    HasDerivAt wManning (2 / (1 - s)) s ∧
    HasDerivAt (fun x => 2 / (1 - x)) (Real.exp (wManning s)) s := by
  have h1 : 1 - s ≠ 0 := (sub_pos.mpr hs).ne'
  have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) s := by
    have h := (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)
    have heq : (0 : ℝ) - 1 = -1 := by ring
    rwa [heq] at h
  constructor
  · have hlog : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((-1) / (1 - s)) s :=
      hsub.log h1
    have hw : HasDerivAt wManning (0 - 2 * ((-1) / (1 - s))) s :=
      (hasDerivAt_const s (Real.log 2)).sub (hlog.const_mul 2)
    have heq : (0 : ℝ) - 2 * ((-1) / (1 - s)) = 2 / (1 - s) := by ring
    rwa [heq] at hw
  · have hdiv : HasDerivAt (fun x : ℝ => 2 / (1 - x))
        ((0 * (1 - s) - 2 * (-1)) / (1 - s) ^ 2) s :=
      (hasDerivAt_const s (2 : ℝ)).fun_div hsub h1
    have heq : (0 * (1 - s) - 2 * (-1)) / (1 - s) ^ 2 = Real.exp (wManning s) := by
      rw [exp_wManning_eq hs]
      ring
    rwa [heq] at hdiv

private lemma manning_exact_integrals (ℓ : ℝ) (hℓ : 0 < ℓ) :
    manningCoh ℓ = 2 * ℓ / (1 + ℓ) ∧
    manningCoh ℓ < 2 ∧
    manningL11 ℓ = ℓ / 4 - 3 / 16 + (1 / 4) * Real.exp (-2 * ℓ) - (1 / 16) * Real.exp (-4 * ℓ) ∧
    manningB ℓ = 4 * ℓ - 8 * Real.log (1 + ℓ) + 4 * ℓ / (1 + ℓ) := by
  have hle : -ℓ ≤ (0 : ℝ) := by linarith
  have h1l : 1 + ℓ ≠ 0 := by linarith
  have hexpw_cont : ContinuousOn (fun s => Real.exp (wManning s)) (Set.Icc (-ℓ) 0) :=
    Real.continuous_exp.comp_continuousOn
      (HasDerivAt.continuousOn fun s hs => (hasDerivAt_wManning (by linarith [hs.2])).1)
  have hCoh : manningCoh ℓ = 2 * ℓ / (1 + ℓ) := by
    unfold manningCoh
    rw [ftc_Icc hle (fun s hs => (hasDerivAt_wManning (by linarith [hs.2])).2) hexpw_cont]
    have hsub_eq : (1 : ℝ) - -ℓ = 1 + ℓ := by ring
    rw [hsub_eq]
    field_simp [h1l]
    ring
  have hCoh_lt : manningCoh ℓ < 2 := by
    rw [hCoh, div_lt_iff₀ (by linarith : 0 < 1 + ℓ)]
    linarith
  have hL11 : manningL11 ℓ =
      ℓ / 4 - 3 / 16 + (1 / 4) * Real.exp (-2 * ℓ) - (1 / 16) * Real.exp (-4 * ℓ) := by
    unfold manningL11
    let F11 : ℝ → ℝ := fun s =>
      ((2 * s + 2 * ℓ - 1) / 8) * Real.exp (2 * s) -
      (1 / 16) * Real.exp (4 * s) +
      ((1 / 8) * Real.exp (-2 * ℓ)) * Real.exp (2 * s)
    have hF11_deriv : ∀ s ∈ Set.Icc (-ℓ) 0,
        HasDerivAt F11 (uPManning ℓ s * Real.exp (2 * s)) s := by
      intro s _
      have h2s : HasDerivAt (fun x : ℝ => 2 * x) 2 s := by
        have h := (hasDerivAt_id' s).const_mul (2 : ℝ)
        have heq : (2 : ℝ) * 1 = 2 := by ring
        rwa [heq] at h
      have h4s : HasDerivAt (fun x : ℝ => 4 * x) 4 s := by
        have h := (hasDerivAt_id' s).const_mul (4 : ℝ)
        have heq : (4 : ℝ) * 1 = 4 := by ring
        rwa [heq] at h
      have he2 : HasDerivAt (fun x : ℝ => Real.exp (2 * x)) (Real.exp (2 * s) * 2) s := h2s.exp
      have he4 : HasDerivAt (fun x : ℝ => Real.exp (4 * x)) (Real.exp (4 * s) * 4) s := h4s.exp
      have hlin : HasDerivAt (fun x : ℝ => (2 * x + 2 * ℓ - 1) / 8) ((2 + 0 - 0) / 8) s :=
        (((h2s.add (hasDerivAt_const s (2 * ℓ))).sub (hasDerivAt_const s (1 : ℝ)))).div_const 8
      have hraw := ((hlin.mul he2).sub (he4.const_mul (1 / 16 : ℝ))).add
        (he2.const_mul ((1 / 8 : ℝ) * Real.exp (-2 * ℓ)))
      have he42 : Real.exp (4 * s) = Real.exp (2 * s) * Real.exp (2 * s) := by
        rw [← Real.exp_add]; congr 1; ring
      have hd_eq :
          (((2 + 0 - 0) / 8) * Real.exp (2 * s) +
            ((2 * s + 2 * ℓ - 1) / 8) * (Real.exp (2 * s) * 2) -
            (1 / 16 : ℝ) * (Real.exp (4 * s) * 4)) +
          ((1 / 8 : ℝ) * Real.exp (-2 * ℓ)) * (Real.exp (2 * s) * 2) =
          uPManning ℓ s * Real.exp (2 * s) := by
        unfold uPManning
        rw [he42]
        ring
      rwa [hd_eq] at hraw
    have hL11_cont : ContinuousOn (fun s => uPManning ℓ s * Real.exp (2 * s)) (Set.Icc (-ℓ) 0) := by
      unfold uPManning
      have hc1 : Continuous (fun s : ℝ => (s + ℓ) / 2 - (Real.exp (2 * s) - Real.exp (-2 * ℓ)) / 4) :=
        (((continuous_id.add continuous_const).div_const 2).sub
          (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
            continuous_const).div_const 4))
      exact (hc1.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
    rw [ftc_Icc hle hF11_deriv hL11_cont]
    dsimp only [F11]
    have he4_neg : Real.exp (-2 * ℓ) * Real.exp (-2 * ℓ) = Real.exp (-4 * ℓ) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [show (2 : ℝ) * 0 = 0 by ring, show (4 : ℝ) * 0 = 0 by ring,
      show (2 : ℝ) * (-ℓ) = -2 * ℓ by ring, show (4 : ℝ) * (-ℓ) = -4 * ℓ by ring,
      Real.exp_zero]
    linarith [he4_neg]
  have hB : manningB ℓ = 4 * ℓ - 8 * Real.log (1 + ℓ) + 4 * ℓ / (1 + ℓ) := by
    unfold manningB
    let FB : ℝ → ℝ := fun s => 4 * s + 8 * Real.log (1 - s) + 4 / (1 - s)
    have hFB_deriv : ∀ s ∈ Set.Icc (-ℓ) 0, HasDerivAt FB ((2 - 2 / (1 - s)) ^ 2) s := by
      intro s hs
      have h1s : 1 - s ≠ 0 := by linarith [hs.2]
      have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) s := by
        have h := (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)
        have heq : (0 : ℝ) - 1 = -1 := by ring
        rwa [heq] at h
      have h4x : HasDerivAt (fun x : ℝ => 4 * x) (4 * 1) s := (hasDerivAt_id' s).const_mul 4
      have h8log : HasDerivAt (fun x : ℝ => 8 * Real.log (1 - x)) (8 * ((-1) / (1 - s))) s :=
        (hsub.log h1s).const_mul 8
      have h4div : HasDerivAt (fun x : ℝ => 4 / (1 - x))
          ((0 * (1 - s) - 4 * (-1)) / (1 - s) ^ 2) s :=
        (hasDerivAt_const s (4 : ℝ)).fun_div hsub h1s
      have hraw := (h4x.add h8log).add h4div
      have hd_eq : (4 * 1 + 8 * ((-1) / (1 - s))) + (0 * (1 - s) - 4 * (-1)) / (1 - s) ^ 2 =
          (2 - 2 / (1 - s)) ^ 2 := by
        field_simp [h1s]
        ring
      rwa [hd_eq] at hraw
    have h1s_cont : ContinuousOn (fun s : ℝ => 1 - s) (Set.Icc (-ℓ) 0) :=
      (continuous_const.sub continuous_id).continuousOn
    have hdiv_cont : ContinuousOn (fun s : ℝ => 2 / (1 - s)) (Set.Icc (-ℓ) 0) :=
      continuousOn_const.div h1s_cont (fun s hs => by linarith [hs.2])
    have hB_cont : ContinuousOn (fun s : ℝ => (2 - 2 / (1 - s)) ^ 2) (Set.Icc (-ℓ) 0) :=
      (continuousOn_const.sub hdiv_cont).pow 2
    rw [ftc_Icc hle hFB_deriv hB_cont]
    dsimp only [FB]
    rw [show (1 : ℝ) - 0 = 1 by ring, show (1 : ℝ) - (-ℓ) = 1 + ℓ by ring, Real.log_one]
    field_simp [h1l]
    ring
  exact ⟨hCoh, hCoh_lt, hL11, hB⟩

private lemma exp_neg_Ioi_props (a : ℝ) :
    IntegrableOn (fun t : ℝ => Real.exp (-t)) (Set.Ioi a) volume ∧
    ∫ t in Set.Ioi a, Real.exp (-t) = Real.exp (-a) := by
  let g : ℝ → ℝ := fun t => -Real.exp (-t)
  have hg_deriv : ∀ t ∈ Set.Ici a, HasDerivAt g (Real.exp (-t)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => -x) (-1) t := (hasDerivAt_id' t).neg
    have h2 : HasDerivAt (fun x : ℝ => -Real.exp (-x)) (-(Real.exp (-t) * (-1))) t :=
      h1.exp.neg
    have heq : -(Real.exp (-t) * (-1)) = Real.exp (-t) := by ring
    rwa [heq] at h2
  have hg_pos : ∀ t ∈ Set.Ioi a, (0 : ℝ) ≤ Real.exp (-t) :=
    fun t _ => (Real.exp_pos (-t)).le
  have hg_lim : Tendsto g atTop (nhds 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.neg
    norm_num at h
    exact h
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hg_deriv hg_pos hg_lim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hg_deriv hg_pos hg_lim]
  dsimp only [g]
  ring

/-! ### Theorem 3(a1): Split-at-`s_m` Kuwabara Integral Hardy Bound -/

theorem theorem_3a1_kuwabara_upper_bound_proof
    (ℓ : ℝ) (hℓ : 0 < ℓ) (w dw : ℝ → ℝ)
    (hw_diff : ∀ s ∈ Set.Icc (-ℓ) 0, HasDerivAt w (dw s) s)
    (hdw_diff : ∀ s ∈ Set.Icc (-ℓ) 0, HasDerivAt dw (Real.exp (w s)) s)
    (hbc : dw 0 = 2)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) (hf0 : f (-ℓ) = 0) :
    ∫ s in (-ℓ)..(0 : ℝ), Real.exp (w s) * (f s) ^ 2 ≤
      (2 * ℓ + 8) * ∫ s in (-ℓ)..(0 : ℝ), (deriv f s) ^ 2 := by
  have hle0 : -ℓ ≤ (0 : ℝ) := by linarith
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (deriv f t) t :=
    fun t => (hf.differentiable one_ne_zero t).hasDerivAt
  have hdf_cont : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hdf2_int : ∀ a b : ℝ, IntervalIntegrable (fun t => (deriv f t) ^ 2) volume a b :=
    fun a b => (hdf_cont.pow 2).intervalIntegrable a b
  set Df := ∫ t in (-ℓ)..(0 : ℝ), (deriv f t) ^ 2
  have hDf_nn : 0 ≤ Df :=
    intervalIntegral.integral_nonneg hle0 (fun t _ => sq_nonneg _)
  have hf_sq_le : ∀ s ∈ Set.Icc (-ℓ) 0, (f s) ^ 2 ≤ ℓ * Df := by
    intro s hs
    have hftc : ∫ t in (-ℓ)..s, deriv f t = f s - f (-ℓ) :=
      ftc_Icc hs.1 (fun t _ => hf_deriv t) hdf_cont.continuousOn
    rw [hf0, sub_zero] at hftc
    have hcs : (∫ t in (-ℓ)..s, deriv f t) ^ 2 ≤
        (s - (-ℓ)) * ∫ t in (-ℓ)..s, (deriv f t) ^ 2 :=
      sq_intervalIntegral_le (deriv f) hdf_cont hs.1
    rw [hftc] at hcs
    have hmono : (∫ t in (-ℓ)..s, (deriv f t) ^ 2) ≤ Df :=
      intervalIntegral.integral_mono_interval (le_refl (-ℓ)) hs.1 hs.2
        (Filter.Eventually.of_forall fun t => sq_nonneg _) (hdf2_int (-ℓ) 0)
    have h_int_s_nn : 0 ≤ ∫ t in (-ℓ)..s, (deriv f t) ^ 2 :=
      intervalIntegral.integral_nonneg hs.1 (fun t _ => sq_nonneg _)
    have hsl : s - (-ℓ) ≤ ℓ := by linarith [hs.2]
    calc (f s) ^ 2
        ≤ (s - (-ℓ)) * ∫ t in (-ℓ)..s, (deriv f t) ^ 2 := hcs
      _ ≤ ℓ * ∫ t in (-ℓ)..s, (deriv f t) ^ 2 :=
          mul_le_mul_of_nonneg_right hsl h_int_s_nn
      _ ≤ ℓ * Df :=
          mul_le_mul_of_nonneg_left hmono hℓ.le
  have hw_cont : ContinuousOn w (Set.Icc (-ℓ) 0) := HasDerivAt.continuousOn hw_diff
  have hdw_cont : ContinuousOn dw (Set.Icc (-ℓ) 0) := HasDerivAt.continuousOn hdw_diff
  have hexpw_cont : ContinuousOn (fun s => Real.exp (w s)) (Set.Icc (-ℓ) 0) :=
    Real.continuous_exp.comp_continuousOn hw_cont
  have hexpwf_cont : ContinuousOn (fun s => Real.exp (w s) * (f s) ^ 2) (Set.Icc (-ℓ) 0) :=
    hexpw_cont.mul (hf.continuous.pow 2).continuousOn
  have h_right_bound : ∀ a ∈ Set.Icc (-ℓ) 0, dw 0 - dw a ≤ 2 →
      ∫ s in a..(0 : ℝ), Real.exp (w s) * (f s) ^ 2 ≤ 2 * ℓ * Df := by
    intro a ha hdwa
    have hsub : Set.Icc a 0 ⊆ Set.Icc (-ℓ) 0 := fun s hs => ⟨ha.1.trans hs.1, hs.2⟩
    have hi_lhs : IntervalIntegrable (fun s => Real.exp (w s) * (f s) ^ 2) volume a 0 :=
      ContinuousOn.intervalIntegrable_of_Icc ha.2 (hexpwf_cont.mono hsub)
    have hi_rhs : IntervalIntegrable (fun s => Real.exp (w s) * (ℓ * Df)) volume a 0 :=
      ContinuousOn.intervalIntegrable_of_Icc ha.2 ((hexpw_cont.mono hsub).mul continuousOn_const)
    have h1 : ∫ s in a..(0 : ℝ), Real.exp (w s) * (f s) ^ 2 ≤
        ∫ s in a..(0 : ℝ), Real.exp (w s) * (ℓ * Df) :=
      intervalIntegral.integral_mono_on ha.2 hi_lhs hi_rhs
        (fun s hs => mul_le_mul_of_nonneg_left (hf_sq_le s (hsub hs)) (Real.exp_pos _).le)
    rw [intervalIntegral.integral_mul_const,
      ftc_Icc ha.2 (fun s hs => hdw_diff s (hsub hs)) (hexpw_cont.mono hsub)] at h1
    have h2 : (dw 0 - dw a) * (ℓ * Df) ≤ 2 * (ℓ * Df) :=
      mul_le_mul_of_nonneg_right hdwa (mul_nonneg hℓ.le hDf_nn)
    linarith
  by_cases hcase : 0 ≤ dw (-ℓ)
  · have h1 := h_right_bound (-ℓ) ⟨le_refl _, hle0⟩ (by linarith)
    linarith
  · push Not at hcase
    obtain ⟨s_m, hs_m, hdw_sm⟩ : ∃ s_m ∈ Set.Icc (-ℓ) 0, dw s_m = 0 :=
      intermediate_value_Icc hle0 hdw_cont
        (show (0 : ℝ) ∈ Set.Icc (dw (-ℓ)) (dw 0) from ⟨hcase.le, by linarith⟩)
    have h_right : ∫ s in s_m..(0 : ℝ), Real.exp (w s) * (f s) ^ 2 ≤ 2 * ℓ * Df :=
      h_right_bound s_m hs_m (by linarith)
    let E : ℝ → ℝ := fun s => (dw s) ^ 2 - 2 * Real.exp (w s)
    have hE_deriv : ∀ x ∈ Set.Icc (-ℓ) 0, HasDerivAt E 0 x := by
      intro x hx
      have h1 : HasDerivAt (fun y => dw y * dw y)
          (Real.exp (w x) * dw x + dw x * Real.exp (w x)) x :=
        (hdw_diff x hx).mul (hdw_diff x hx)
      have h1' : HasDerivAt (fun y => (dw y) ^ 2)
          (Real.exp (w x) * dw x + dw x * Real.exp (w x)) x := by
        simpa only [sq] using h1
      have h2 : HasDerivAt (fun y => 2 * Real.exp (w y))
          (2 * (Real.exp (w x) * dw x)) x :=
        ((hw_diff x hx).exp).const_mul 2
      have h3 := h1'.sub h2
      have hzero : (Real.exp (w x) * dw x + dw x * Real.exp (w x)) -
          2 * (Real.exp (w x) * dw x) = 0 := by ring
      rwa [hzero] at h3
    have hdw_sq_le : ∀ s ∈ Set.Icc (-ℓ) s_m, (dw s) ^ 2 ≤ 2 * Real.exp (w s) := by
      intro s hs
      have hEq : E s_m = E s :=
        eq_of_hasDerivAt_zero_Icc hs.2
          (fun x hx => hE_deriv x ⟨hs.1.trans hx.1, hx.2.trans hs_m.2⟩)
      dsimp only [E] at hEq
      have hpos : 0 < Real.exp (w s_m) := Real.exp_pos (w s_m)
      rw [hdw_sm] at hEq
      linarith
    let F : ℝ → ℝ := fun s => (-(1 / 4 : ℝ) * dw s) * (f s) ^ 2
    let dF : ℝ → ℝ := fun s =>
      (-(1 / 4 : ℝ) * Real.exp (w s)) * (f s) ^ 2 +
      (-(1 / 4 : ℝ) * dw s) * (2 * f s * deriv f s)
    have hsub_L : Set.Icc (-ℓ) s_m ⊆ Set.Icc (-ℓ) 0 :=
      fun s hs => ⟨hs.1, hs.2.trans hs_m.2⟩
    have hF_deriv : ∀ s ∈ Set.Icc (-ℓ) s_m, HasDerivAt F (dF s) s := by
      intro s hs
      have h1 : HasDerivAt (fun x => -(1 / 4 : ℝ) * dw x) (-(1 / 4 : ℝ) * Real.exp (w s)) s :=
        (hdw_diff s (hsub_L hs)).const_mul (-(1 / 4 : ℝ))
      have h2_raw : HasDerivAt (fun x => f x * f x) (deriv f s * f s + f s * deriv f s) s :=
        (hf_deriv s).mul (hf_deriv s)
      have h2 : HasDerivAt (fun x => (f x) ^ 2) (2 * f s * deriv f s) s := by
        have h2' : HasDerivAt (fun x => (f x) ^ 2) (deriv f s * f s + f s * deriv f s) s := by
          simpa only [sq] using h2_raw
        have heq : deriv f s * f s + f s * deriv f s = 2 * f s * deriv f s := by ring
        rwa [heq] at h2'
      exact h1.mul h2
    have hdF_cont : ContinuousOn dF (Set.Icc (-ℓ) s_m) := by
      have hc1 : ContinuousOn (fun s => (-(1 / 4 : ℝ) * Real.exp (w s)) * (f s) ^ 2)
          (Set.Icc (-ℓ) s_m) :=
        (continuousOn_const.mul (hexpw_cont.mono hsub_L)).mul (hf.continuous.pow 2).continuousOn
      have hc2 : ContinuousOn (fun s => (-(1 / 4 : ℝ) * dw s) * (2 * f s * deriv f s))
          (Set.Icc (-ℓ) s_m) :=
        (continuousOn_const.mul (hdw_cont.mono hsub_L)).mul
          ((continuous_const.mul hf.continuous).mul hdf_cont).continuousOn
      exact hc1.add hc2
    have hF_int : ∫ s in (-ℓ)..s_m, dF s = 0 := by
      rw [ftc_Icc hs_m.1 hF_deriv hdF_cont]
      dsimp only [F]
      rw [hdw_sm, hf0]
      ring
    have hdF_le : ∀ s ∈ Set.Icc (-ℓ) s_m,
        dF s ≤ (deriv f s) ^ 2 - (1 / 8 : ℝ) * (Real.exp (w s) * (f s) ^ 2) := by
      intro s hs
      have hid : dF s = (deriv f s) ^ 2 - (deriv f s + (1 / 4 : ℝ) * dw s * f s) ^ 2 +
          ((1 / 16 : ℝ) * (dw s) ^ 2 - (1 / 4 : ℝ) * Real.exp (w s)) * (f s) ^ 2 := by
        dsimp only [dF]
        ring
      have hsq1 : 0 ≤ (deriv f s + (1 / 4 : ℝ) * dw s * f s) ^ 2 := sq_nonneg _
      have hsq2 : 0 ≤ (f s) ^ 2 := sq_nonneg _
      have hcoeff : (1 / 16 : ℝ) * (dw s) ^ 2 - (1 / 4 : ℝ) * Real.exp (w s) ≤
          -(1 / 8 : ℝ) * Real.exp (w s) := by
        linarith [hdw_sq_le s hs]
      have hmul : ((1 / 16 : ℝ) * (dw s) ^ 2 - (1 / 4 : ℝ) * Real.exp (w s)) * (f s) ^ 2 ≤
          (-(1 / 8 : ℝ) * Real.exp (w s)) * (f s) ^ 2 :=
        mul_le_mul_of_nonneg_right hcoeff hsq2
      linarith
    have hi_dF : IntervalIntegrable dF volume (-ℓ) s_m :=
      ContinuousOn.intervalIntegrable_of_Icc hs_m.1 hdF_cont
    have hi_expwf_L : IntervalIntegrable (fun s => Real.exp (w s) * (f s) ^ 2) volume (-ℓ) s_m :=
      ContinuousOn.intervalIntegrable_of_Icc hs_m.1 (hexpwf_cont.mono hsub_L)
    have hi_df2_L : IntervalIntegrable (fun s => (deriv f s) ^ 2) volume (-ℓ) s_m :=
      hdf2_int (-ℓ) s_m
    have h_int_le := intervalIntegral.integral_mono_on hs_m.1 hi_dF
      (hi_df2_L.sub (hi_expwf_L.const_mul (1 / 8 : ℝ))) hdF_le
    rw [hF_int, intervalIntegral.integral_sub hi_df2_L (hi_expwf_L.const_mul (1 / 8 : ℝ)),
      intervalIntegral.integral_const_mul (1 / 8 : ℝ)] at h_int_le
    have h_df_mono : (∫ s in (-ℓ)..s_m, (deriv f s) ^ 2) ≤ Df :=
      intervalIntegral.integral_mono_interval (le_refl (-ℓ)) hs_m.1 hs_m.2
        (Filter.Eventually.of_forall fun t => sq_nonneg _) (hdf2_int (-ℓ) 0)
    have h_left : ∫ s in (-ℓ)..s_m, Real.exp (w s) * (f s) ^ 2 ≤ 8 * Df := by
      linarith
    have hi_expwf_R : IntervalIntegrable (fun s => Real.exp (w s) * (f s) ^ 2) volume s_m 0 :=
      ContinuousOn.intervalIntegrable_of_Icc hs_m.2
        (hexpwf_cont.mono fun s hs => ⟨hs_m.1.trans hs.1, hs.2⟩)
    rw [← intervalIntegral.integral_add_adjacent_intervals hi_expwf_L hi_expwf_R]
    linarith

/-! ### Theorem 3(a2): Critical Manning Escape -/

theorem theorem_3a2_manning_escape_proof :
    (∀ s : ℝ, s < 1 →
      HasDerivAt wManning (2 / (1 - s)) s ∧
      HasDerivAt (fun x => 2 / (1 - x)) (Real.exp (wManning s)) s) ∧
    ((2 : ℝ) / (1 - 0) = 2) ∧
    (∀ ℓ : ℝ, 0 < ℓ →
      manningCoh ℓ = 2 * ℓ / (1 + ℓ) ∧
      manningCoh ℓ < 2 ∧
      manningL11 ℓ = ℓ / 4 - 3 / 16 + (1 / 4) * Real.exp (-2 * ℓ) - (1 / 16) * Real.exp (-4 * ℓ) ∧
      manningB ℓ = 4 * ℓ - 8 * Real.log (1 + ℓ) + 4 * ℓ / (1 + ℓ)) ∧
    (manningI0 = Real.exp 2 * ∫ t in Set.Ioi (2 : ℝ), Real.exp (-t) / t) ∧
    (0 < manningC0) ∧
    (∃ C > 0, ∀ ℓ : ℝ, 1 ≤ ℓ →
      |manningL12 ℓ - (ℓ - Real.log (1 + ℓ) - 1 / 2 + manningI0)| ≤ C * ℓ * Real.exp (-2 * ℓ)) ∧
    (∀ p : ℝ, 0 < p →
      let D := 1 + p * manningC0 / 4
      let β_migr := fun ℓ : ℝ =>
        (p / 2) * ((manningL12 ℓ) ^ 2 / manningL11 ℓ) / manningCoh ℓ
      let β_EK := fun ℓ : ℝ =>
        ((p / 2) * ((manningL12 ℓ) ^ 2 / manningL11 ℓ)) /
        (manningCoh ℓ + (p / 2) * (manningB ℓ - (manningL12 ℓ) ^ 2 / manningL11 ℓ))
      Tendsto (fun ℓ : ℝ => β_migr ℓ / (p * ℓ)) atTop (nhds 1) ∧
      Tendsto (fun ℓ : ℝ => β_EK ℓ / ((p / D) * ℓ)) atTop (nhds 1) ∧
      Tendsto β_EK atTop atTop ∧
      Tendsto (fun ℓ : ℝ => etaMax (β_EK ℓ)) atTop (nhds 1)) ∧
    (∀ β : ℝ, 0 ≤ β → 1 - 2 / Real.sqrt (1 + β) ≤ etaMax β) := by
  have h1 : ∀ s : ℝ, s < 1 →
      HasDerivAt wManning (2 / (1 - s)) s ∧
      HasDerivAt (fun x => 2 / (1 - x)) (Real.exp (wManning s)) s :=
    fun s hs => hasDerivAt_wManning hs
  have h2 : (2 : ℝ) / (1 - 0) = 2 := by norm_num
  have h3 : ∀ ℓ : ℝ, 0 < ℓ →
      manningCoh ℓ = 2 * ℓ / (1 + ℓ) ∧
      manningCoh ℓ < 2 ∧
      manningL11 ℓ = ℓ / 4 - 3 / 16 + (1 / 4) * Real.exp (-2 * ℓ) - (1 / 16) * Real.exp (-4 * ℓ) ∧
      manningB ℓ = 4 * ℓ - 8 * Real.log (1 + ℓ) + 4 * ℓ / (1 + ℓ) :=
    manning_exact_integrals
  -- Bounds and integrability on (0, ∞) for log(1 + u) * exp(-2u) and exp(-2u) / (1 + u)
  have h_log_ub : ∀ u : ℝ, 0 ≤ u →
      0 ≤ Real.log (1 + u) * Real.exp (-2 * u) ∧
      Real.log (1 + u) * Real.exp (-2 * u) ≤ u * Real.exp (-2 * u) ∧
      u * Real.exp (-2 * u) ≤ Real.exp (-u) := by
    intro u hu
    have hlog_nn : 0 ≤ Real.log (1 + u) := Real.log_nonneg (by linarith)
    have hlog_le : Real.log (1 + u) ≤ u := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + u)]
    have hu_exp : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    refine ⟨by positivity, mul_le_mul_of_nonneg_right hlog_le (Real.exp_pos _).le, ?_⟩
    calc u * Real.exp (-2 * u)
        ≤ Real.exp u * Real.exp (-2 * u) :=
          mul_le_mul_of_nonneg_right hu_exp (Real.exp_pos _).le
      _ = Real.exp (-u) := by rw [← Real.exp_add]; congr 1; ring
  have hint_log : IntegrableOn (fun u : ℝ => Real.log (1 + u) * Real.exp (-2 * u))
      (Set.Ioi 0) volume := by
    refine (exp_neg_Ioi_props 0).1.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      have h1u_cont : ContinuousOn (fun u : ℝ => 1 + u) (Set.Ioi 0) :=
        (continuous_const.add continuous_id).continuousOn
      have hlog_cont : ContinuousOn (fun u : ℝ => Real.log (1 + u)) (Set.Ioi 0) :=
        h1u_cont.log (fun u (hu : 0 < u) => by linarith)
      exact hlog_cont.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u (hu : 0 < u) => ?_)
      have hb := h_log_ub u hu.le
      rw [Real.norm_of_nonneg hb.1]
      exact hb.2.1.trans hb.2.2
  have hint_inv : IntegrableOn (fun u : ℝ => Real.exp (-2 * u) / (1 + u))
      (Set.Ioi 0) volume := by
    refine (exp_neg_Ioi_props 0).1.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.div
        (continuousOn_const.add continuousOn_id) (fun u (hu : 0 < u) => by linarith)
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u (hu : 0 < u) => ?_)
      have hnn : 0 ≤ Real.exp (-2 * u) / (1 + u) := by positivity
      rw [Real.norm_of_nonneg hnn]
      have hle1 : Real.exp (-2 * u) / (1 + u) ≤ Real.exp (-2 * u) := by
        rw [div_le_iff₀ (by linarith : 0 < 1 + u)]
        have : Real.exp (-2 * u) * 1 ≤ Real.exp (-2 * u) * (1 + u) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
        linarith
      exact hle1.trans (Real.exp_le_exp.mpr (by linarith))
  have hint_E1 : ∀ a : ℝ, 0 < a →
      IntegrableOn (fun t : ℝ => Real.exp (-t) / t) (Set.Ioi a) volume := by
    intro a ha
    refine ((exp_neg_Ioi_props a).1.const_mul (1 / a)).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact (Real.continuous_exp.comp continuous_neg).continuousOn.div
        continuousOn_id (fun t (ht : a < t) => by linarith)
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t (ht : a < t) => ?_)
      have ht_pos : 0 < t := ha.trans ht
      have hnn : 0 ≤ Real.exp (-t) / t := by positivity
      rw [Real.norm_of_nonneg hnn, div_le_iff₀ ht_pos]
      have : Real.exp (-t) * 1 ≤ ((1 / a) * t) * Real.exp (-t) := by
        have h1 : (1 : ℝ) ≤ (1 / a) * t := by
          rw [one_div, inv_mul_eq_div, one_le_div ha]
          exact ht.le
        nlinarith [Real.exp_pos (-t)]
      linarith
  have h4 : manningI0 = Real.exp 2 * ∫ t in Set.Ioi (2 : ℝ), Real.exp (-t) / t := by
    let G : ℝ → ℝ := fun u => -(Real.log (1 + u) * Real.exp (-2 * u))
    let G' : ℝ → ℝ := fun u =>
      2 * (Real.log (1 + u) * Real.exp (-2 * u)) - Real.exp (-2 * u) / (1 + u)
    have hG_deriv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt G (G' u) u := by
      intro u (hu : 0 ≤ u)
      have h1u : 1 + u ≠ 0 := by linarith
      have hadd : HasDerivAt (fun x : ℝ => 1 + x) 1 u := by
        have h := (hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id' u)
        have heq : (0 : ℝ) + 1 = 1 := by ring
        rwa [heq] at h
      have hlog : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + u)) u := hadd.log h1u
      have hexp : HasDerivAt (fun x : ℝ => Real.exp (-2 * x)) (Real.exp (-2 * u) * (-2)) u := by
        have hm : HasDerivAt (fun x : ℝ => -2 * x) (-2) u := by
          have h := (hasDerivAt_id' u).const_mul (-2 : ℝ)
          have heq : (-2 : ℝ) * 1 = -2 := by ring
          rwa [heq] at h
        exact hm.exp
      have hraw := (hlog.mul hexp).neg
      have hd_eq : -((1 / (1 + u)) * Real.exp (-2 * u) +
          Real.log (1 + u) * (Real.exp (-2 * u) * (-2))) = G' u := by
        dsimp only [G']
        ring
      rwa [hd_eq] at hraw
    have hG_lim : Tendsto G atTop (nhds 0) := by
      have hneg_exp : Tendsto (fun u : ℝ => -Real.exp (-u)) atTop (nhds 0) := by
        have h := Real.tendsto_exp_neg_atTop_nhds_zero.neg
        norm_num at h
        exact h
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg_exp tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
        have hb := h_log_ub u hu
        dsimp only [G]
        linarith [hb.2.1, hb.2.2]
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
        have hb := h_log_ub u hu
        dsimp only [G]
        linarith [hb.1]
    have hG_ftc := integral_Ioi_of_hasDerivAt_of_tendsto' hG_deriv
      ((hint_log.const_mul 2).sub hint_inv) hG_lim
    have hG0 : G 0 = 0 := by
      dsimp only [G]
      rw [show (1 : ℝ) + 0 = 1 by ring, Real.log_one]
      ring
    rw [hG0, sub_zero] at hG_ftc
    dsimp only [G'] at hG_ftc
    rw [integral_sub (hint_log.const_mul 2) hint_inv, integral_const_mul] at hG_ftc
    have hI0_inv : manningI0 = ∫ u in Set.Ioi (0 : ℝ), Real.exp (-2 * u) / (1 + u) := by
      unfold manningI0
      linarith
    -- Change of variable t = 2 * u + 2 on Set.Ioi 0
    let f_cv : ℝ → ℝ := fun u => 2 * u + 2
    let g_cv : ℝ → ℝ := fun t => Real.exp (-t) / t
    have hf_cont : ContinuousOn f_cv (Set.Ici 0) :=
      ((continuous_const.mul continuous_id).add continuous_const).continuousOn
    have hf_top : Tendsto f_cv atTop atTop :=
      tendsto_atTop_add_const_right atTop (2 : ℝ) (tendsto_id.const_mul_atTop zero_lt_two)
    have hff' : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt f_cv 2 (Set.Ioi x) x := by
      intro x _
      have hd : HasDerivAt f_cv 2 x := by
        have h := ((hasDerivAt_id' x).const_mul (2 : ℝ)).add (hasDerivAt_const x (2 : ℝ))
        have heq : (2 : ℝ) * 1 + 0 = 2 := by ring
        rwa [heq] at h
      exact hd.hasDerivWithinAt
    have hg_cont : ContinuousOn g_cv (f_cv '' Set.Ioi 0) := by
      refine (Real.continuous_exp.comp continuous_neg).continuousOn.div continuousOn_id ?_
      rintro t ⟨u, hu : 0 < u, rfl⟩
      dsimp only [f_cv]
      linarith
    have hg1 : IntegrableOn g_cv (f_cv '' Set.Ici 0) volume := by
      refine (hint_E1 1 zero_lt_one).mono_set ?_
      rintro t ⟨u, hu : 0 ≤ u, rfl⟩
      change 1 < 2 * u + 2
      linarith
    have hcomp_eq : (fun u : ℝ => (g_cv ∘ f_cv) u * 2) =
        (fun u : ℝ => Real.exp (-2) * (Real.exp (-2 * u) / (1 + u))) := by
      ext u
      dsimp only [Function.comp_apply, g_cv, f_cv]
      by_cases h1u : 1 + u = 0
      · have h2u : 2 * u + 2 = 0 := by linarith
        simp [h1u, h2u]
      · rw [show -(2 * u + 2) = -2 + (-2 * u) by ring,
          show 2 * u + 2 = 2 * (1 + u) by ring, Real.exp_add]
        field [h1u]
    have hg2 : IntegrableOn (fun u : ℝ => (g_cv ∘ f_cv) u * 2) (Set.Ici 0) volume := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi, hcomp_eq]
      exact hint_inv.const_mul (Real.exp (-2))
    have hcv := integral_comp_mul_deriv_Ioi (f' := fun _ => (2 : ℝ))
      hf_cont hf_top hff' hg_cont hg1 hg2
    have hf0_eq : f_cv 0 = 2 := by dsimp only [f_cv]; ring
    rw [hcomp_eq, integral_const_mul, hf0_eq] at hcv
    rw [hI0_inv, ← hcv, ← mul_assoc, ← Real.exp_add]
    simp
  have h5 : 0 < manningC0 := by
    have h_mono : (∫ t in Set.Ioi (2 : ℝ), Real.exp (-t) / t) ≤
        ∫ t in Set.Ioi (2 : ℝ), (1 / 2 : ℝ) * Real.exp (-t) := by
      refine setIntegral_mono_on (hint_E1 2 zero_lt_two)
        ((exp_neg_Ioi_props 2).1.const_mul (1 / 2 : ℝ)) measurableSet_Ioi ?_
      intro t (ht : 2 < t)
      have ht_pos : 0 < t := by linarith
      rw [div_le_iff₀ ht_pos]
      nlinarith [Real.exp_pos (-t)]
    rw [integral_const_mul, (exp_neg_Ioi_props 2).2] at h_mono
    have hI0_le : manningI0 ≤ 1 / 2 := by
      rw [h4]
      calc Real.exp 2 * (∫ t in Set.Ioi (2 : ℝ), Real.exp (-t) / t)
          ≤ Real.exp 2 * ((1 / 2 : ℝ) * Real.exp (-2)) :=
            mul_le_mul_of_nonneg_left h_mono (Real.exp_pos 2).le
        _ = (1 / 2 : ℝ) * (Real.exp 2 * Real.exp (-2)) := by ring
        _ = 1 / 2 := by rw [← Real.exp_add]; simp
    unfold manningC0
    linarith
  have h6 : ∃ C > 0, ∀ ℓ : ℝ, 1 ≤ ℓ →
      |manningL12 ℓ - (ℓ - Real.log (1 + ℓ) - 1 / 2 + manningI0)| ≤
        C * ℓ * Real.exp (-2 * ℓ) := by
    refine ⟨3, by norm_num, ?_⟩
    intro ℓ hℓ1
    have hℓ_pos : 0 < ℓ := by linarith
    have hle : -ℓ ≤ (0 : ℝ) := by linarith
    -- Split uEOManning ℓ s * exp(2s) on [-ℓ, 0]
    have hcongr : ∫ s in (-ℓ)..(0 : ℝ), uEOManning ℓ s * Real.exp (2 * s) =
        ∫ s in (-ℓ)..(0 : ℝ),
          ((2 * (ℓ + s) - 2 * Real.log (1 + ℓ)) * Real.exp (2 * s) +
            2 * Real.log (1 - s) * Real.exp (2 * s)) := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le hle]
      intro s hs
      dsimp only
      unfold uEOManning
      rw [Real.log_div (by linarith : 1 + ℓ ≠ 0) (by linarith [hs.2] : 1 - s ≠ 0)]
      ring
    have hcA : ContinuousOn
        (fun s : ℝ => (2 * (ℓ + s) - 2 * Real.log (1 + ℓ)) * Real.exp (2 * s))
        (Set.Icc (-ℓ) 0) :=
      (((continuous_const.mul (continuous_const.add continuous_id)).sub continuous_const).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
    have hcB : ContinuousOn (fun s : ℝ => 2 * Real.log (1 - s) * Real.exp (2 * s))
        (Set.Icc (-ℓ) 0) := by
      have h1s_cont : ContinuousOn (fun s : ℝ => 1 - s) (Set.Icc (-ℓ) 0) :=
        (continuous_const.sub continuous_id).continuousOn
      have hlog_cont : ContinuousOn (fun s : ℝ => Real.log (1 - s)) (Set.Icc (-ℓ) 0) :=
        h1s_cont.log (fun s hs => by linarith [hs.2])
      exact (continuousOn_const.mul hlog_cont).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have hL12_split : manningL12 ℓ =
        (∫ s in (-ℓ)..(0 : ℝ), (2 * (ℓ + s) - 2 * Real.log (1 + ℓ)) * Real.exp (2 * s)) +
        (∫ s in (-ℓ)..(0 : ℝ), 2 * Real.log (1 - s) * Real.exp (2 * s)) := by
      unfold manningL12
      rw [hcongr, intervalIntegral.integral_add
        (ContinuousOn.intervalIntegrable_of_Icc hle hcA)
        (ContinuousOn.intervalIntegrable_of_Icc hle hcB)]
    -- Term A via FTC
    let FA : ℝ → ℝ := fun s => (ℓ + s - 1 / 2 - Real.log (1 + ℓ)) * Real.exp (2 * s)
    have hFA_deriv : ∀ s ∈ Set.Icc (-ℓ) 0,
        HasDerivAt FA ((2 * (ℓ + s) - 2 * Real.log (1 + ℓ)) * Real.exp (2 * s)) s := by
      intro s _
      have hlin : HasDerivAt (fun x : ℝ => ℓ + x - 1 / 2 - Real.log (1 + ℓ))
          (((0 + 1) - 0) - 0) s :=
        (((hasDerivAt_const s ℓ).add (hasDerivAt_id' s)).sub
          (hasDerivAt_const s (1 / 2 : ℝ))).sub (hasDerivAt_const s (Real.log (1 + ℓ)))
      have he2 : HasDerivAt (fun x : ℝ => Real.exp (2 * x)) (Real.exp (2 * s) * 2) s := by
        have h2x : HasDerivAt (fun x : ℝ => 2 * x) 2 s := by
          have h := (hasDerivAt_id' s).const_mul (2 : ℝ)
          have heq : (2 : ℝ) * 1 = 2 := by ring
          rwa [heq] at h
        exact h2x.exp
      have hraw := hlin.mul he2
      have hd_eq : (((0 + 1) - 0) - 0) * Real.exp (2 * s) +
          (ℓ + s - 1 / 2 - Real.log (1 + ℓ)) * (Real.exp (2 * s) * 2) =
          (2 * (ℓ + s) - 2 * Real.log (1 + ℓ)) * Real.exp (2 * s) := by ring
      rwa [hd_eq] at hraw
    have hPieceA : ∫ s in (-ℓ)..(0 : ℝ),
        (2 * (ℓ + s) - 2 * Real.log (1 + ℓ)) * Real.exp (2 * s) =
        (ℓ - Real.log (1 + ℓ) - 1 / 2) + (1 / 2 + Real.log (1 + ℓ)) * Real.exp (-2 * ℓ) := by
      rw [ftc_Icc hle hFA_deriv hcA]
      dsimp only [FA]
      rw [show (2 : ℝ) * 0 = 0 by ring, show (2 : ℝ) * (-ℓ) = -2 * ℓ by ring, Real.exp_zero]
      ring
    -- Term B via u = -s and splitting Set.Ioi 0 at ℓ
    have hPieceB_neg : ∫ s in (-ℓ)..(0 : ℝ), 2 * Real.log (1 - s) * Real.exp (2 * s) =
        2 * ∫ u in (0 : ℝ)..ℓ, Real.log (1 + u) * Real.exp (-2 * u) := by
      let hfun : ℝ → ℝ := fun u => 2 * (Real.log (1 + u) * Real.exp (-2 * u))
      have heq : (fun s : ℝ => 2 * Real.log (1 - s) * Real.exp (2 * s)) =
          (fun s : ℝ => hfun (-s)) := by
        ext s; dsimp only [hfun]; rw [show 1 + -s = 1 - s by ring, show -2 * -s = 2 * s by ring]; ring
      rw [heq, intervalIntegral.integral_comp_neg, neg_zero, neg_neg]
      dsimp only [hfun]
      rw [intervalIntegral.integral_const_mul]
    have hint_log_l : IntegrableOn (fun u : ℝ => Real.log (1 + u) * Real.exp (-2 * u))
        (Set.Ioi ℓ) volume :=
      hint_log.mono_set (Set.Ioi_subset_Ioi hℓ_pos.le)
    have hsplit_Ioi := intervalIntegral.integral_interval_add_Ioi hint_log hint_log_l
    have hPieceB : ∫ s in (-ℓ)..(0 : ℝ), 2 * Real.log (1 - s) * Real.exp (2 * s) =
        manningI0 - 2 * ∫ u in Set.Ioi ℓ, Real.log (1 + u) * Real.exp (-2 * u) := by
      rw [hPieceB_neg]
      unfold manningI0
      linarith
    -- Tail bound on Set.Ioi ℓ
    let G_tail : ℝ → ℝ := fun u => -((2 * u + 1) / 4) * Real.exp (-2 * u)
    have hGt_deriv : ∀ u ∈ Set.Ici ℓ, HasDerivAt G_tail (u * Real.exp (-2 * u)) u := by
      intro u _
      have hlin : HasDerivAt (fun x : ℝ => -((2 * x + 1) / 4)) (-((2 * 1 + 0) / 4)) u :=
        ((((hasDerivAt_id' u).const_mul 2).add (hasDerivAt_const u (1 : ℝ))).div_const 4).neg
      have he2 : HasDerivAt (fun x : ℝ => Real.exp (-2 * x)) (Real.exp (-2 * u) * (-2)) u := by
        have hm : HasDerivAt (fun x : ℝ => -2 * x) (-2) u := by
          have h := (hasDerivAt_id' u).const_mul (-2 : ℝ)
          have heq : (-2 : ℝ) * 1 = -2 := by ring
          rwa [heq] at h
        exact hm.exp
      have hraw := hlin.mul he2
      have hd_eq : (-((2 * 1 + 0) / 4)) * Real.exp (-2 * u) +
          (-((2 * u + 1) / 4)) * (Real.exp (-2 * u) * (-2)) = u * Real.exp (-2 * u) := by ring
      rwa [hd_eq] at hraw
    have hGt_pos : ∀ u ∈ Set.Ioi ℓ, 0 ≤ u * Real.exp (-2 * u) := by
      intro u (hu : ℓ < u)
      have : 0 < u := hℓ_pos.trans hu
      positivity
    have hGt_lim : Tendsto G_tail atTop (nhds 0) := by
      have hneg_exp : Tendsto (fun u : ℝ => -Real.exp (-u)) atTop (nhds 0) := by
        have h := Real.tendsto_exp_neg_atTop_nhds_zero.neg
        norm_num at h
        exact h
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg_exp tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
        have hb := (h_log_ub u (by linarith)).2.2
        have hlin_le : (2 * u + 1) / 4 ≤ u := by linarith
        have hmul : ((2 * u + 1) / 4) * Real.exp (-2 * u) ≤ u * Real.exp (-2 * u) :=
          mul_le_mul_of_nonneg_right hlin_le (Real.exp_pos _).le
        dsimp only [G_tail]
        linarith
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
        have : 0 ≤ ((2 * u + 1) / 4) * Real.exp (-2 * u) := by positivity
        dsimp only [G_tail]
        linarith
    have hint_uexp : IntegrableOn (fun u : ℝ => u * Real.exp (-2 * u)) (Set.Ioi ℓ) volume :=
      integrableOn_Ioi_deriv_of_nonneg' hGt_deriv hGt_pos hGt_lim
    have h_uexp_val : ∫ u in Set.Ioi ℓ, u * Real.exp (-2 * u) =
        ((2 * ℓ + 1) / 4) * Real.exp (-2 * ℓ) := by
      rw [integral_Ioi_of_hasDerivAt_of_nonneg' hGt_deriv hGt_pos hGt_lim]
      dsimp only [G_tail]
      ring
    have h_tail_nn : 0 ≤ 2 * ∫ u in Set.Ioi ℓ, Real.log (1 + u) * Real.exp (-2 * u) := by
      have : 0 ≤ ∫ u in Set.Ioi ℓ, Real.log (1 + u) * Real.exp (-2 * u) :=
        setIntegral_nonneg measurableSet_Ioi fun u (hu : ℓ < u) =>
          (h_log_ub u (hℓ_pos.trans hu).le).1
      linarith
    have h_tail_ub : 2 * (∫ u in Set.Ioi ℓ, Real.log (1 + u) * Real.exp (-2 * u)) ≤
        3 * ℓ * Real.exp (-2 * ℓ) := by
      have hm := setIntegral_mono_on hint_log_l hint_uexp measurableSet_Ioi
        (fun u (hu : ℓ < u) => (h_log_ub u (hℓ_pos.trans hu).le).2.1)
      rw [h_uexp_val] at hm
      have hcoef : 2 * ((2 * ℓ + 1) / 4) ≤ 3 * ℓ := by linarith
      calc 2 * (∫ u in Set.Ioi ℓ, Real.log (1 + u) * Real.exp (-2 * u))
          ≤ 2 * (((2 * ℓ + 1) / 4) * Real.exp (-2 * ℓ)) := by linarith
        _ = (2 * ((2 * ℓ + 1) / 4)) * Real.exp (-2 * ℓ) := by ring
        _ ≤ (3 * ℓ) * Real.exp (-2 * ℓ) :=
            mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le
    have h_remA_nn : 0 ≤ (1 / 2 + Real.log (1 + ℓ)) * Real.exp (-2 * ℓ) := by
      have : 0 ≤ Real.log (1 + ℓ) := Real.log_nonneg (by linarith)
      positivity
    have h_remA_ub : (1 / 2 + Real.log (1 + ℓ)) * Real.exp (-2 * ℓ) ≤
        3 * ℓ * Real.exp (-2 * ℓ) := by
      have hlog_l : Real.log (1 + ℓ) ≤ ℓ := by
        linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + ℓ)]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    have hdiff_eq : manningL12 ℓ - (ℓ - Real.log (1 + ℓ) - 1 / 2 + manningI0) =
        (1 / 2 + Real.log (1 + ℓ)) * Real.exp (-2 * ℓ) -
        2 * ∫ u in Set.Ioi ℓ, Real.log (1 + u) * Real.exp (-2 * u) := by
      rw [hL12_split, hPieceA, hPieceB]
      ring
    rw [hdiff_eq, abs_le]
    constructor <;> linarith
  have h7 : ∀ p : ℝ, 0 < p →
      let D := 1 + p * manningC0 / 4
      let β_migr := fun ℓ : ℝ =>
        (p / 2) * ((manningL12 ℓ) ^ 2 / manningL11 ℓ) / manningCoh ℓ
      let β_EK := fun ℓ : ℝ =>
        ((p / 2) * ((manningL12 ℓ) ^ 2 / manningL11 ℓ)) /
        (manningCoh ℓ + (p / 2) * (manningB ℓ - (manningL12 ℓ) ^ 2 / manningL11 ℓ))
      Tendsto (fun ℓ : ℝ => β_migr ℓ / (p * ℓ)) atTop (nhds 1) ∧
      Tendsto (fun ℓ : ℝ => β_EK ℓ / ((p / D) * ℓ)) atTop (nhds 1) ∧
      Tendsto β_EK atTop atTop ∧
      Tendsto (fun ℓ : ℝ => etaMax (β_EK ℓ)) atTop (nhds 1) := by
    intro p hp D β_migr β_EK
    obtain ⟨C12, hC12_pos, hC12⟩ := h6
    have h_inv : Tendsto (fun ℓ : ℝ => 1 / ℓ) atTop (nhds 0) := by
      simpa only [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun ℓ : ℝ => ℓ⁻¹) atTop (nhds 0))
    have h_exp2 : Tendsto (fun ℓ : ℝ => Real.exp (-2 * ℓ)) atTop (nhds 0) := by
      refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop zero_lt_two)).congr (fun ℓ => ?_)
      dsimp; congr 1; ring
    have h_exp4 : Tendsto (fun ℓ : ℝ => Real.exp (-4 * ℓ)) atTop (nhds 0) := by
      refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4))).congr (fun ℓ => ?_)
      dsimp; congr 1; ring
    have h_lexp2 : Tendsto (fun ℓ : ℝ => ℓ * Real.exp (-2 * ℓ)) atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        Real.tendsto_exp_neg_atTop_nhds_zero ?_ ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with ℓ hℓ
        positivity
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with ℓ hℓ
        exact (h_log_ub ℓ hℓ).2.2
    have h_log_pow : ∀ n : ℕ, Tendsto (fun ℓ : ℝ => Real.log (1 + ℓ) ^ n / ℓ) atTop (nhds 0) := by
      intro n
      refine ((Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) n one_ne_zero).comp
        (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)).congr (fun ℓ => ?_)
      dsimp
      rw [show (1 : ℝ) * (1 + ℓ) + -1 = ℓ by ring]
    have h_log1 : Tendsto (fun ℓ : ℝ => Real.log (1 + ℓ) / ℓ) atTop (nhds 0) := by
      simpa only [pow_one] using h_log_pow 1
    have h_log2 : Tendsto (fun ℓ : ℝ => Real.log (1 + ℓ) ^ 2 / ℓ) atTop (nhds 0) :=
      h_log_pow 2
    have h_frac : Tendsto (fun ℓ : ℝ => ℓ / (1 + ℓ)) atTop (nhds 1) := by
      have hraw : Tendsto (fun ℓ : ℝ => (1 : ℝ) / (1 / ℓ + 1)) atTop
          (nhds ((1 : ℝ) / (0 + 1))) :=
        tendsto_const_nhds.div (h_inv.add tendsto_const_nhds) (by norm_num)
      norm_num at hraw
      refine hraw.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with ℓ hℓ
      have h1l : 1 + ℓ ≠ 0 := by linarith
      field_simp [hℓ.ne', h1l]
    have h_Coh_lim : Tendsto manningCoh atTop (nhds 2) := by
      have hraw : Tendsto (fun ℓ : ℝ => 2 * (ℓ / (1 + ℓ))) atTop (nhds (2 * (1 : ℝ))) :=
        tendsto_const_nhds.mul h_frac
      norm_num at hraw
      refine hraw.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with ℓ hℓ
      rw [(h3 ℓ hℓ).1]
      ring
    have h_brem_lim : Tendsto (fun ℓ : ℝ => 4 * ℓ / (1 + ℓ)) atTop (nhds 4) := by
      have hraw : Tendsto (fun ℓ : ℝ => 4 * (ℓ / (1 + ℓ))) atTop (nhds (4 * (1 : ℝ))) :=
        tendsto_const_nhds.mul h_frac
      norm_num at hraw
      exact hraw.congr (fun ℓ => by ring)
    have h_L11_div : Tendsto (fun ℓ : ℝ => manningL11 ℓ / ℓ) atTop (nhds (1 / 4 : ℝ)) := by
      have hraw : Tendsto (fun ℓ : ℝ =>
          (1 / 4 : ℝ) - (3 / 16 : ℝ) * (1 / ℓ) +
          (1 / 4 : ℝ) * Real.exp (-2 * ℓ) * (1 / ℓ) -
          (1 / 16 : ℝ) * Real.exp (-4 * ℓ) * (1 / ℓ)) atTop
          (nhds ((1 / 4 : ℝ) - (3 / 16 : ℝ) * 0 + (1 / 4 : ℝ) * 0 * 0 - (1 / 16 : ℝ) * 0 * 0)) :=
        (((tendsto_const_nhds.sub (tendsto_const_nhds.mul h_inv)).add
          ((tendsto_const_nhds.mul h_exp2).mul h_inv)).sub
          ((tendsto_const_nhds.mul h_exp4).mul h_inv))
      norm_num at hraw
      refine hraw.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with ℓ hℓ
      rw [(h3 ℓ hℓ).2.2.1]
      field_simp [hℓ.ne']
    let r12 : ℝ → ℝ := fun ℓ => manningL12 ℓ - (ℓ - Real.log (1 + ℓ) - 1 / 2 + manningI0)
    have h_r12_lim : Tendsto r12 atTop (nhds 0) := by
      have hub : Tendsto (fun ℓ : ℝ => C12 * (ℓ * Real.exp (-2 * ℓ))) atTop (nhds 0) := by
        have h := tendsto_const_nhds.mul h_lexp2 (a := C12)
        rw [mul_zero] at h
        exact h
      have hlb : Tendsto (fun ℓ : ℝ => -(C12 * (ℓ * Real.exp (-2 * ℓ)))) atTop (nhds 0) := by
        have h := hub.neg
        rw [neg_zero] at h
        exact h
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb hub ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with ℓ hℓ
        have hb := (abs_le.mp (hC12 ℓ hℓ)).1
        dsimp only [r12]
        linarith
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with ℓ hℓ
        have hb := (abs_le.mp (hC12 ℓ hℓ)).2
        dsimp only [r12]
        linarith
    have h_L12_div : Tendsto (fun ℓ : ℝ => manningL12 ℓ / ℓ) atTop (nhds 1) := by
      have hraw : Tendsto (fun ℓ : ℝ =>
          (1 : ℝ) - Real.log (1 + ℓ) / ℓ + (-1 / 2 + manningI0) * (1 / ℓ) + r12 ℓ * (1 / ℓ)) atTop
          (nhds ((1 : ℝ) - 0 + (-1 / 2 + manningI0) * 0 + 0 * 0)) :=
        (((tendsto_const_nhds.sub h_log1).add (tendsto_const_nhds.mul h_inv)).add
          (h_r12_lim.mul h_inv))
      have hlim_eq : (1 : ℝ) - 0 + (-1 / 2 + manningI0) * 0 + 0 * 0 = 1 := by ring
      rw [hlim_eq] at hraw
      refine hraw.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with ℓ hℓ
      dsimp only [r12]
      field_simp [hℓ.ne']
      ring
    have hL11_pos_ev : ∀ ℓ : ℝ, 2 ≤ ℓ → 0 < manningL11 ℓ := by
      intro ℓ hℓ2
      rw [(h3 ℓ (by linarith)).2.2.1]
      have he_le : Real.exp (-4 * ℓ) ≤ Real.exp (-2 * ℓ) :=
        Real.exp_le_exp.mpr (by linarith)
      have he_pos : 0 < Real.exp (-4 * ℓ) := Real.exp_pos _
      linarith
    -- Limit 1: β_migr ℓ / (p * ℓ) → 1
    have h_bmigr_lim : Tendsto (fun ℓ : ℝ => β_migr ℓ / (p * ℓ)) atTop (nhds 1) := by
      have hraw : Tendsto (fun ℓ : ℝ =>
          ((1 / 2 : ℝ) * (manningL12 ℓ / ℓ) ^ 2) / ((manningL11 ℓ / ℓ) * manningCoh ℓ)) atTop
          (nhds (((1 / 2 : ℝ) * (1 : ℝ) ^ 2) / ((1 / 4 : ℝ) * 2))) :=
        (tendsto_const_nhds.mul (h_L12_div.pow 2)).div
          (h_L11_div.mul h_Coh_lim) (by norm_num)
      norm_num at hraw
      refine hraw.congr' ?_
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with ℓ hℓ2
      have hℓ_pos : 0 < ℓ := by linarith
      have hL11_pos : 0 < manningL11 ℓ := hL11_pos_ev ℓ hℓ2
      have hCoh_pos : 0 < manningCoh ℓ := by
        rw [(h3 ℓ hℓ_pos).1]; positivity
      dsimp only [β_migr]
      field_simp [hp.ne', hℓ_pos.ne', hL11_pos.ne', hCoh_pos.ne']
    -- Schur difference manningB ℓ - (manningL12 ℓ)^2 / manningL11 ℓ → manningC0
    have h_schur_lim : Tendsto
        (fun ℓ : ℝ => manningB ℓ - (manningL12 ℓ) ^ 2 / manningL11 ℓ) atTop
        (nhds manningC0) := by
      let erem : ℝ → ℝ := fun ℓ => Real.exp (-2 * ℓ) - (1 / 4 : ℝ) * Real.exp (-4 * ℓ)
      have h_erem : Tendsto erem atTop (nhds 0) := by
        have h := h_exp2.sub ((tendsto_const_nhds (x := (1 / 4 : ℝ))).mul h_exp4)
        simpa only [sub_zero, mul_zero] using h
      let c12 : ℝ := -1 / 2 + manningI0
      let num_div : ℝ → ℝ := fun ℓ =>
        (-(3 : ℝ) + (4 * ℓ / (1 + ℓ)) - 8 * c12) +
        4 * erem ℓ +
        6 * (Real.log (1 + ℓ) / ℓ) -
        8 * (Real.log (1 + ℓ) / ℓ) * erem ℓ +
        (4 * ℓ / (1 + ℓ)) * (-(3 / 4 : ℝ) + erem ℓ) * (1 / ℓ) -
        4 * (Real.log (1 + ℓ) ^ 2 / ℓ) -
        8 * r12 ℓ +
        8 * (Real.log (1 + ℓ) / ℓ) * (c12 + r12 ℓ) -
        4 * (c12 + r12 ℓ) ^ 2 * (1 / ℓ)
      have h_num_lim : Tendsto num_div atTop (nhds manningC0) := by
        have hraw : Tendsto num_div atTop (nhds
            ((-(3 : ℝ) + 4 - 8 * c12) + 4 * 0 + 6 * 0 - 8 * 0 * 0 +
              4 * (-(3 / 4 : ℝ) + 0) * 0 - 4 * 0 - 8 * 0 +
              8 * 0 * (c12 + 0) - 4 * (c12 + 0) ^ 2 * 0)) :=
          (((((((((tendsto_const_nhds.add h_brem_lim).sub tendsto_const_nhds).add
            (tendsto_const_nhds.mul h_erem)).add
            (tendsto_const_nhds.mul h_log1)).sub
            ((tendsto_const_nhds.mul h_log1).mul h_erem)).add
            ((h_brem_lim.mul (tendsto_const_nhds.add h_erem)).mul h_inv)).sub
            (tendsto_const_nhds.mul h_log2)).sub
            (tendsto_const_nhds.mul h_r12_lim)).add
            ((tendsto_const_nhds.mul h_log1).mul (tendsto_const_nhds.add h_r12_lim))).sub
            ((tendsto_const_nhds.mul ((tendsto_const_nhds.add h_r12_lim).pow 2)).mul h_inv)
        have hlim_eq : (-(3 : ℝ) + 4 - 8 * c12) + 4 * 0 + 6 * 0 - 8 * 0 * 0 +
            4 * (-(3 / 4 : ℝ) + 0) * 0 - 4 * 0 - 8 * 0 +
            8 * 0 * (c12 + 0) - 4 * (c12 + 0) ^ 2 * 0 = manningC0 := by
          dsimp only [c12]
          unfold manningC0
          ring
        rwa [hlim_eq] at hraw
      have hraw2 : Tendsto (fun ℓ : ℝ => num_div ℓ / (4 * (manningL11 ℓ / ℓ))) atTop
          (nhds (manningC0 / (4 * (1 / 4 : ℝ)))) :=
        h_num_lim.div (tendsto_const_nhds.mul h_L11_div) (by norm_num)
      have hlim2 : manningC0 / (4 * (1 / 4 : ℝ)) = manningC0 := by ring
      rw [hlim2] at hraw2
      refine hraw2.congr' ?_
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with ℓ hℓ2
      have hℓ_pos : 0 < ℓ := by linarith
      have hL11_pos : 0 < manningL11 ℓ := hL11_pos_ev ℓ hℓ2
      have hB_eq := (h3 ℓ hℓ_pos).2.2.2
      have hL11_4 : 4 * manningL11 ℓ = ℓ - 3 / 4 + erem ℓ := by
        rw [(h3 ℓ hℓ_pos).2.2.1]; dsimp only [erem]; ring
      have hL12_eq : manningL12 ℓ = ℓ - Real.log (1 + ℓ) + c12 + r12 ℓ := by
        dsimp only [c12, r12]; ring
      have hnum_eq : num_div ℓ =
          (manningB ℓ * (4 * manningL11 ℓ) - 4 * (manningL12 ℓ) ^ 2) / ℓ := by
        dsimp only [num_div]
        rw [hB_eq, hL11_4, hL12_eq]
        generalize 4 * ℓ / (1 + ℓ) = b_t
        generalize Real.log (1 + ℓ) = L_t
        field [hℓ_pos.ne']
      rw [hnum_eq]
      field [hℓ_pos.ne', hL11_pos.ne']
    -- Limit 2: β_EK ℓ / ((p / D) * ℓ) → 1
    have hD_pos : 0 < D := by dsimp only [D]; positivity
    have hpD_pos : 0 < p / D := div_pos hp hD_pos
    have h_bEK_div_l : Tendsto (fun ℓ : ℝ => β_EK ℓ / ℓ) atTop (nhds (p / D)) := by
      have h_denom : Tendsto
          (fun ℓ : ℝ => manningCoh ℓ + (p / 2) * (manningB ℓ - (manningL12 ℓ) ^ 2 / manningL11 ℓ))
          atTop (nhds (2 * D)) := by
        have hraw := h_Coh_lim.add ((tendsto_const_nhds (x := p / 2)).mul h_schur_lim)
        have heq : (2 : ℝ) + (p / 2) * manningC0 = 2 * D := by dsimp only [D]; ring
        rwa [heq] at hraw
      have h_num : Tendsto
          (fun ℓ : ℝ => ((p / 2) * (manningL12 ℓ / ℓ) ^ 2) / (manningL11 ℓ / ℓ))
          atTop (nhds (2 * p)) := by
        have hraw := ((tendsto_const_nhds (x := p / 2)).mul (h_L12_div.pow 2)).div
          h_L11_div (by norm_num)
        have heq : ((p / 2) * (1 : ℝ) ^ 2) / (1 / 4 : ℝ) = 2 * p := by ring
        rwa [heq] at hraw
      have h2D_ne : 2 * D ≠ 0 := by positivity
      have hraw := h_num.div h_denom h2D_ne
      have heq : (2 * p) / (2 * D) = p / D := by field [hD_pos.ne']
      rw [heq] at hraw
      refine hraw.congr' ?_
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with ℓ hℓ2
      have hℓ_pos : 0 < ℓ := by linarith
      have hL11_pos : 0 < manningL11 ℓ := hL11_pos_ev ℓ hℓ2
      dsimp only [β_EK]
      simp only [Pi.div_apply]
      rw [div_right_comm ((p / 2) * ((manningL12 ℓ) ^ 2 / manningL11 ℓ))]
      congr 1
      field_simp [hℓ_pos.ne', hL11_pos.ne']
    have h_bEK_lim : Tendsto (fun ℓ : ℝ => β_EK ℓ / ((p / D) * ℓ)) atTop (nhds 1) := by
      have hraw : Tendsto (fun ℓ : ℝ => (β_EK ℓ / ℓ) / (p / D)) atTop
          (nhds ((p / D) / (p / D))) :=
        h_bEK_div_l.div tendsto_const_nhds hpD_pos.ne'
      rw [div_self hpD_pos.ne'] at hraw
      exact hraw.congr (fun ℓ => by rw [mul_comm (p / D) ℓ, ← div_div])
    -- Limit 3: β_EK → atTop
    have h_bEK_top : Tendsto β_EK atTop atTop := by
      have hhalf_pos : 0 < (p / D) / 2 := by positivity
      have hhalf_lt : (p / D) / 2 < p / D := by linarith
      have hev : ∀ᶠ ℓ : ℝ in atTop, ((p / D) / 2) * ℓ ≤ β_EK ℓ := by
        filter_upwards [h_bEK_div_l.eventually (Ioi_mem_nhds hhalf_lt),
          eventually_gt_atTop (0 : ℝ)] with ℓ hlt hℓ
        exact ((lt_div_iff₀ hℓ).mp hlt).le
      exact tendsto_atTop_mono' atTop hev (tendsto_id.const_mul_atTop hhalf_pos)
    -- Limit 4: etaMax ∘ β_EK → 1
    exact ⟨h_bmigr_lim, h_bEK_lim, h_bEK_top, tendsto_etaMax_atTop.comp h_bEK_top⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, etaMax_lower_bound⟩

/-! ### Theorem 3(a4): Finite-Salt Kuwabara ODE Comparison & Escape -/

private lemma ode_max_principle_Icc
    {a b : ℝ} (hab : a < b) (δ dδ d2δ : ℝ → ℝ)
    (hδ : ∀ s ∈ Set.Icc a b, HasDerivAt δ (dδ s) s)
    (hdδ : ∀ s ∈ Set.Icc a b, HasDerivAt dδ (d2δ s) s)
    (ha : δ a ≤ 0) (hb : dδ b ≤ 0)
    (hpos : ∀ s ∈ Set.Icc a b, 0 < δ s → 0 < d2δ s) :
    ∀ s ∈ Set.Icc a b, δ s ≤ 0 := by
  have hδ_cont : ContinuousOn δ (Set.Icc a b) := HasDerivAt.continuousOn hδ
  obtain ⟨s₀, hs₀, hs₀_max⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab.le) hδ_cont
  by_cases hle : δ s₀ ≤ 0
  · intro s hs
    exact (hs₀_max hs).trans hle
  · exfalso
    have hδ_pos : 0 < δ s₀ := lt_of_not_ge hle
    have hd2_pos : 0 < d2δ s₀ := hpos s₀ hs₀ hδ_pos
    have ha_lt : a < s₀ := lt_of_le_of_ne hs₀.1 (fun h => by rw [← h] at hδ_pos; linarith)
    have hdδ_le : dδ s₀ ≤ 0 := by
      rcases eq_or_lt_of_le hs₀.2 with rfl | hb_lt
      · exact hb
      · have hloc : IsLocalMax δ s₀ := hs₀_max.isLocalMax (Icc_mem_nhds ha_lt hb_lt)
        linarith [hloc.hasDerivAt_eq_zero (hδ s₀ hs₀)]
    have h_slope : Tendsto (slope dδ s₀) (nhdsWithin s₀ (Set.Iio s₀)) (nhds (d2δ s₀)) :=
      (hasDerivAt_iff_tendsto_slope_left_right.mp (hdδ s₀ hs₀)).1
    obtain ⟨c, hc_lt, hc⟩ :=
      (nhdsLT_basis s₀).eventually_iff.mp (h_slope.eventually (Ioi_mem_nhds hd2_pos))
    let s₁ := max a c
    have hs₁_a : a ≤ s₁ := le_max_left a c
    have hs₁_lt : s₁ < s₀ := max_lt ha_lt hc_lt
    have hsub : Set.Icc s₁ s₀ ⊆ Set.Icc a b :=
      fun x hx => ⟨hs₁_a.trans hx.1, hx.2.trans hs₀.2⟩
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope δ dδ hs₁_lt (hδ_cont.mono hsub)
      (fun x hx => hδ x (hsub ⟨hx.1.le, hx.2.le⟩))
    have hξ_c : ξ ∈ Set.Ioo c s₀ := ⟨lt_of_le_of_lt (le_max_right a c) hξ.1, hξ.2⟩
    have hsl_pos : 0 < (dδ ξ - dδ s₀) / (ξ - s₀) := by
      have hm : slope dδ s₀ ξ ∈ Set.Ioi (0 : ℝ) := hc hξ_c
      rwa [Set.mem_Ioi, slope_def_field] at hm
    have hneg_denom : ξ - s₀ < 0 := sub_neg.mpr hξ.2
    have hnum_neg : dδ ξ - dδ s₀ < 0 := by
      have hmul := mul_lt_mul_of_neg_right hsl_pos hneg_denom
      rwa [zero_mul, div_mul_cancel₀ _ hneg_denom.ne] at hmul
    have hs₁_mem : s₁ ∈ Set.Icc a b := ⟨hs₁_a, hs₁_lt.le.trans hs₀.2⟩
    have h_diff_nn : 0 ≤ (δ s₀ - δ s₁) / (s₀ - s₁) :=
      div_nonneg (sub_nonneg.mpr (hs₀_max hs₁_mem)) (sub_nonneg.mpr hs₁_lt.le)
    linarith

private lemma thm3a4_core_bounds
    (R κ ℓ : ℝ) (hR : 0 < R) (hκ : 0 < κ) (hκR : κ * R ≤ 1) (hℓ : 0 < ℓ)
    (u du : ℝ → ℝ)
    (hu : ∀ s ∈ Set.Icc (-ℓ) 0, HasDerivAt u (du s) s)
    (hdu : ∀ s ∈ Set.Icc (-ℓ) 0,
      HasDerivAt du (Real.exp (u s) - ((κ * R) ^ 4 / 4) * Real.exp (4 * s - u s)) s)
    (hbc_l : u (-ℓ) = wManning (-ℓ))
    (hbc_0 : du 0 = 2) :
    let ε_κ := (κ * R) ^ 4 / 16
    let ρ := fun s : ℝ => Real.exp (u s) - ((κ * R) ^ 4 / 4) * Real.exp (4 * s - u s)
    let Q_tot := ∫ s in (-ℓ)..(0 : ℝ), ρ s
    let uEO' := fun s : ℝ => Q_tot - ∫ τ in (-ℓ)..s, ρ τ
    let uP' := fun s : ℝ => (1 / 2 : ℝ) * (1 - Real.exp (2 * s))
    (∀ s ∈ Set.Icc (-ℓ) 0,
      Real.exp (wManning s) ≤ Real.exp (u s) ∧
      Real.exp (u s) ≤ (1 - ε_κ)⁻¹ * Real.exp (wManning s)) ∧
    (∀ s ∈ Set.Icc (-ℓ) 0,
      ((κ * R) ^ 4 / 4) * Real.exp (4 * s - u s) ≤ ε_κ * Real.exp (u s)) ∧
    (∀ s ∈ Set.Icc (-ℓ) 0, uEO' s = 2 - du s) ∧
    ∫ s in (-ℓ)..(0 : ℝ), (uEO' s - 2 * Q_tot * uP' s) ^ 2 < 6 := by
  intro ε_κ ρ Q_tot uEO' uP'
  have hlt0 : -ℓ < (0 : ℝ) := by linarith
  have hle0 : -ℓ ≤ (0 : ℝ) := hlt0.le
  have hκR_pos : 0 < κ * R := mul_pos hκ hR
  have hκR4_le : (κ * R) ^ 4 ≤ 1 := by
    have h := pow_le_pow_left₀ hκR_pos.le hκR 4
    norm_num at h
    exact h
  have hε_pos : 0 < ε_κ := by dsimp only [ε_κ]; positivity
  have hε_le : ε_κ ≤ 1 / 16 := by dsimp only [ε_κ]; linarith
  have h1mε_pos : 0 < 1 - ε_κ := by linarith
  have h1mε_inv : (1 - ε_κ)⁻¹ ≤ 16 / 15 := by
    rw [inv_eq_one_div, div_le_div_iff₀ h1mε_pos (by norm_num)]
    linarith
  -- 1. Lower bound wManning ≤ u via ode_max_principle_Icc
  let δ₁ : ℝ → ℝ := fun s => wManning s - u s
  let dδ₁ : ℝ → ℝ := fun s => 2 / (1 - s) - du s
  let d2δ₁ : ℝ → ℝ := fun s => Real.exp (wManning s) - ρ s
  have hw_le_u : ∀ s ∈ Set.Icc (-ℓ) 0, wManning s ≤ u s := by
    have hmax := ode_max_principle_Icc hlt0 δ₁ dδ₁ d2δ₁
      (fun s hs => ((hasDerivAt_wManning (by linarith [hs.2])).1).sub (hu s hs))
      (fun s hs => ((hasDerivAt_wManning (by linarith [hs.2])).2).sub (hdu s hs))
      (by dsimp only [δ₁]; linarith [hbc_l])
      (by dsimp only [dδ₁]; rw [hbc_0]; norm_num)
      (fun s _ hpos => by
        dsimp only [δ₁, d2δ₁, ρ] at hpos ⊢
        have hexp_lt : Real.exp (u s) < Real.exp (wManning s) :=
          Real.exp_lt_exp.mpr (by linarith)
        have hco_nn : 0 ≤ ((κ * R) ^ 4 / 4) * Real.exp (4 * s - u s) := by positivity
        linarith)
    intro s hs
    have := hmax s hs
    dsimp only [δ₁] at this
    linarith
  have hexp_lo : ∀ s ∈ Set.Icc (-ℓ) 0, Real.exp (wManning s) ≤ Real.exp (u s) :=
    fun s hs => Real.exp_le_exp.mpr (hw_le_u s hs)
  -- 2. Co-ion bound ((κ R)^4 / 4) exp(4s - u s) ≤ ε_κ exp(u s)
  have h_coion : ∀ s ∈ Set.Icc (-ℓ) 0,
      ((κ * R) ^ 4 / 4) * Real.exp (4 * s - u s) ≤ ε_κ * Real.exp (u s) := by
    intro s hs
    have hs1 : 0 < 1 - s := by linarith [hs.2]
    have h1 : 1 - s ≤ Real.exp (-s) := by linarith [Real.add_one_le_exp (-s)]
    have h2 : (1 - s) ^ 4 ≤ Real.exp (-s) ^ 4 := pow_le_pow_left₀ hs1.le h1 4
    have h3 : Real.exp (-s) ^ 4 = Real.exp (-4 * s) := by
      rw [← Real.exp_natCast_mul]
      congr 1; push_cast; ring
    rw [h3] at h2
    have h4 : Real.exp (4 * s) * (1 - s) ^ 4 ≤ 1 := by
      calc Real.exp (4 * s) * (1 - s) ^ 4
          ≤ Real.exp (4 * s) * Real.exp (-4 * s) :=
            mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
        _ = Real.exp 0 := by rw [← Real.exp_add]; congr 1; ring
        _ = 1 := Real.exp_zero
    have h5 : Real.exp (4 * s) ≤ (1 / 4 : ℝ) * Real.exp (wManning s) ^ 2 := by
      rw [exp_wManning_eq (by linarith [hs.2] : s < 1)]
      have h14 : 0 < (1 - s) ^ 4 := pow_pos hs1 4
      rw [show (1 / 4 : ℝ) * (2 / (1 - s) ^ 2) ^ 2 = 1 / (1 - s) ^ 4 by
        field [hs1.ne']]
      exact (le_div_iff₀ h14).mpr h4
    have h6 : Real.exp (wManning s) ^ 2 ≤ Real.exp (u s) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos _).le (hexp_lo s hs) 2
    have h7 : Real.exp (4 * s) ≤ (1 / 4 : ℝ) * Real.exp (u s) ^ 2 :=
      h5.trans (mul_le_mul_of_nonneg_left h6 (by norm_num))
    have h8 : Real.exp (4 * s - u s) ≤ (1 / 4 : ℝ) * Real.exp (u s) := by
      rw [Real.exp_sub, div_le_iff₀ (Real.exp_pos (u s))]
      linarith [h7, show (1 / 4 : ℝ) * Real.exp (u s) ^ 2 =
        (1 / 4 : ℝ) * Real.exp (u s) * Real.exp (u s) by ring]
    have h9 := mul_le_mul_of_nonneg_left h8 (show (0 : ℝ) ≤ (κ * R) ^ 4 / 4 by positivity)
    dsimp only [ε_κ]
    linarith
  -- 3. Upper bound u ≤ wManning - log(1 - ε_κ) via ode_max_principle_Icc
  let δ₂ : ℝ → ℝ := fun s => u s - (wManning s - Real.log (1 - ε_κ))
  let dδ₂ : ℝ → ℝ := fun s => du s - 2 / (1 - s)
  let d2δ₂ : ℝ → ℝ := fun s => ρ s - Real.exp (wManning s)
  have hu_le_w : ∀ s ∈ Set.Icc (-ℓ) 0, u s ≤ wManning s - Real.log (1 - ε_κ) := by
    have hmax := ode_max_principle_Icc hlt0 δ₂ dδ₂ d2δ₂
      (fun s hs => by
        have hw' : HasDerivAt (fun x => wManning x - Real.log (1 - ε_κ)) (2 / (1 - s)) s := by
          have h := ((hasDerivAt_wManning (by linarith [hs.2])).1).sub
            (hasDerivAt_const s (Real.log (1 - ε_κ)))
          rwa [sub_zero] at h
        exact (hu s hs).sub hw')
      (fun s hs => (hdu s hs).sub (hasDerivAt_wManning (by linarith [hs.2])).2)
      (by
        dsimp only [δ₂]
        rw [hbc_l]
        have hlog_np : Real.log (1 - ε_κ) ≤ 0 :=
          Real.log_nonpos h1mε_pos.le (by linarith)
        linarith)
      (by dsimp only [dδ₂]; rw [hbc_0]; norm_num)
      (fun s hs hpos => by
        dsimp only [δ₂, d2δ₂, ρ] at hpos ⊢
        have hexp_lt : Real.exp (wManning s - Real.log (1 - ε_κ)) < Real.exp (u s) :=
          Real.exp_lt_exp.mpr (by linarith)
        rw [Real.exp_sub, Real.exp_log h1mε_pos, div_lt_iff₀ h1mε_pos] at hexp_lt
        linarith [h_coion s hs])
    intro s hs
    have := hmax s hs
    dsimp only [δ₂] at this
    linarith
  have hexp_hi : ∀ s ∈ Set.Icc (-ℓ) 0,
      Real.exp (u s) ≤ (1 - ε_κ)⁻¹ * Real.exp (wManning s) := by
    intro s hs
    calc Real.exp (u s)
        ≤ Real.exp (wManning s - Real.log (1 - ε_κ)) := Real.exp_le_exp.mpr (hu_le_w s hs)
      _ = (1 - ε_κ)⁻¹ * Real.exp (wManning s) := by
          rw [Real.exp_sub, Real.exp_log h1mε_pos, div_eq_inv_mul]
  -- 4. FTC identity uEO' s = 2 - du s and uniform mismatch bound < 6
  have hu_cont : ContinuousOn u (Set.Icc (-ℓ) 0) := HasDerivAt.continuousOn hu
  have hdu_cont : ContinuousOn du (Set.Icc (-ℓ) 0) := HasDerivAt.continuousOn hdu
  have hρ_cont : ContinuousOn ρ (Set.Icc (-ℓ) 0) := by
    dsimp only [ρ]
    exact (Real.continuous_exp.comp_continuousOn hu_cont).sub
      (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
        ((continuousOn_const.mul continuousOn_id).sub hu_cont)))
  have h_int_ρ : ∀ s ∈ Set.Icc (-ℓ) 0, ∫ τ in (-ℓ)..s, ρ τ = du s - du (-ℓ) := by
    intro s hs
    have hsub : Set.Icc (-ℓ) s ⊆ Set.Icc (-ℓ) 0 := fun τ hτ => ⟨hτ.1, hτ.2.trans hs.2⟩
    exact ftc_Icc hs.1 (fun τ hτ => hdu τ (hsub hτ)) (hρ_cont.mono hsub)
  have hQ_eq : Q_tot = 2 - du (-ℓ) := by
    dsimp only [Q_tot]
    rw [h_int_ρ 0 ⟨hle0, le_refl 0⟩, hbc_0]
  have huEO'_eq : ∀ s ∈ Set.Icc (-ℓ) 0, uEO' s = 2 - du s := by
    intro s hs
    dsimp only [uEO']
    rw [hQ_eq, h_int_ρ s hs]
    ring
  have hρ_bounds : ∀ s ∈ Set.Icc (-ℓ) 0,
      0 ≤ ρ s ∧ ρ s ≤ (16 / 15 : ℝ) * Real.exp (wManning s) := by
    intro s hs
    have hlo : (1 - ε_κ) * Real.exp (u s) ≤ ρ s := by
      dsimp only [ρ]; linarith [h_coion s hs]
    have hnn : 0 ≤ ρ s := le_trans (by positivity) hlo
    have hco_nn : 0 ≤ ((κ * R) ^ 4 / 4) * Real.exp (4 * s - u s) := by positivity
    have hhi : ρ s ≤ (16 / 15 : ℝ) * Real.exp (wManning s) := by
      calc ρ s
          ≤ Real.exp (u s) := by dsimp only [ρ]; linarith
        _ ≤ (1 - ε_κ)⁻¹ * Real.exp (wManning s) := hexp_hi s hs
        _ ≤ (16 / 15 : ℝ) * Real.exp (wManning s) :=
            mul_le_mul_of_nonneg_right h1mε_inv (Real.exp_pos _).le
    exact ⟨hnn, hhi⟩
  have hexpw_cont : ContinuousOn (fun s => Real.exp (wManning s)) (Set.Icc (-ℓ) 0) :=
    Real.continuous_exp.comp_continuousOn
      (HasDerivAt.continuousOn fun s hs => (hasDerivAt_wManning (by linarith [hs.2])).1)
  have h_J_bounds : ∀ s ∈ Set.Icc (-ℓ) 0,
      0 ≤ ∫ τ in (-ℓ)..s, ρ τ ∧ ∫ τ in (-ℓ)..s, ρ τ ≤ (32 / 15 : ℝ) / (1 - s) := by
    intro s hs
    have hsub : Set.Icc (-ℓ) s ⊆ Set.Icc (-ℓ) 0 := fun τ hτ => ⟨hτ.1, hτ.2.trans hs.2⟩
    have hnn : 0 ≤ ∫ τ in (-ℓ)..s, ρ τ :=
      intervalIntegral.integral_nonneg hs.1 (fun τ hτ => (hρ_bounds τ (hsub hτ)).1)
    have hi_ρ : IntervalIntegrable ρ volume (-ℓ) s :=
      ContinuousOn.intervalIntegrable_of_Icc hs.1 (hρ_cont.mono hsub)
    have hi_w : IntervalIntegrable
        (fun τ => (16 / 15 : ℝ) * Real.exp (wManning τ)) volume (-ℓ) s :=
      ContinuousOn.intervalIntegrable_of_Icc hs.1
        (continuousOn_const.mul (hexpw_cont.mono hsub))
    have hmono := intervalIntegral.integral_mono_on hs.1 hi_ρ hi_w
      (fun τ hτ => (hρ_bounds τ (hsub hτ)).2)
    rw [intervalIntegral.integral_const_mul,
      ftc_Icc hs.1 (fun τ hτ => (hasDerivAt_wManning (by linarith [(hsub hτ).2])).2)
        (hexpw_cont.mono hsub)] at hmono
    have hpos_l : 0 < 2 / (1 - (-ℓ)) := by
      have : 0 < 1 - (-ℓ) := by linarith
      positivity
    have hhi : ∫ τ in (-ℓ)..s, ρ τ ≤ (32 / 15 : ℝ) / (1 - s) := by
      calc ∫ τ in (-ℓ)..s, ρ τ
          ≤ (16 / 15 : ℝ) * (2 / (1 - s) - 2 / (1 - (-ℓ))) := hmono
        _ ≤ (16 / 15 : ℝ) * (2 / (1 - s)) := by linarith
        _ = (32 / 15 : ℝ) / (1 - s) := by ring
    exact ⟨hnn, hhi⟩
  have hQ_nn : 0 ≤ Q_tot := (h_J_bounds 0 ⟨hle0, le_refl 0⟩).1
  have hQ_hi : Q_tot ≤ 32 / 15 := by
    have h : Q_tot ≤ (32 / 15 : ℝ) / (1 - 0) := (h_J_bounds 0 ⟨hle0, le_refl 0⟩).2
    rw [sub_zero, div_one] at h
    exact h
  have h_congr_mis : ∫ s in (-ℓ)..(0 : ℝ), (uEO' s - 2 * Q_tot * uP' s) ^ 2 =
      ∫ s in (-ℓ)..(0 : ℝ), ((2 - du s) - 2 * Q_tot * uP' s) ^ 2 := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hle0]
    intro s hs
    dsimp only
    rw [huEO'_eq s hs]
  let g_ub : ℝ → ℝ := fun s => (32 / 15 : ℝ) ^ 2 * (Real.exp (4 * s) + 1 / (1 - s) ^ 2)
  have h_pt_mis : ∀ s ∈ Set.Icc (-ℓ) 0,
      ((2 - du s) - 2 * Q_tot * uP' s) ^ 2 ≤ g_ub s := by
    intro s hs
    rw [← huEO'_eq s hs]
    have hrew : uEO' s - 2 * Q_tot * uP' s =
        Q_tot * Real.exp (2 * s) - ∫ τ in (-ℓ)..s, ρ τ := by
      dsimp only [uEO', uP']
      ring
    rw [hrew]
    set x := Q_tot * Real.exp (2 * s)
    set y := ∫ τ in (-ℓ)..s, ρ τ
    have hx_nn : 0 ≤ x := mul_nonneg hQ_nn (Real.exp_pos _).le
    have hy_nn : 0 ≤ y := (h_J_bounds s hs).1
    have hx_hi : x ≤ (32 / 15 : ℝ) * Real.exp (2 * s) :=
      mul_le_mul_of_nonneg_right hQ_hi (Real.exp_pos _).le
    have hy_hi : y ≤ (32 / 15 : ℝ) / (1 - s) := (h_J_bounds s hs).2
    have hxy_sq : (x - y) ^ 2 ≤ x ^ 2 + y ^ 2 := by nlinarith
    have hx_sq : x ^ 2 ≤ (32 / 15 : ℝ) ^ 2 * Real.exp (4 * s) := by
      calc x ^ 2
          ≤ ((32 / 15 : ℝ) * Real.exp (2 * s)) ^ 2 := pow_le_pow_left₀ hx_nn hx_hi 2
        _ = (32 / 15 : ℝ) ^ 2 * (Real.exp (2 * s) * Real.exp (2 * s)) := by ring
        _ = (32 / 15 : ℝ) ^ 2 * Real.exp (4 * s) := by
            rw [← Real.exp_add]; congr 2; ring
    have hy_sq : y ^ 2 ≤ (32 / 15 : ℝ) ^ 2 * (1 / (1 - s) ^ 2) := by
      calc y ^ 2
          ≤ ((32 / 15 : ℝ) / (1 - s)) ^ 2 := pow_le_pow_left₀ hy_nn hy_hi 2
        _ = (32 / 15 : ℝ) ^ 2 * (1 / (1 - s) ^ 2) := by rw [div_pow]; ring
    dsimp only [g_ub]
    linarith
  have hc_mis : ContinuousOn (fun s => ((2 - du s) - 2 * Q_tot * uP' s) ^ 2) (Set.Icc (-ℓ) 0) := by
    have hc_uP' : Continuous uP' := by
      dsimp only [uP']
      exact continuous_const.mul (continuous_const.sub
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
    exact ((continuousOn_const.sub hdu_cont).sub
      (continuousOn_const.mul hc_uP'.continuousOn)).pow 2
  have hc_gub : ContinuousOn g_ub (Set.Icc (-ℓ) 0) := by
    dsimp only [g_ub]
    have h1s_cont : ContinuousOn (fun s : ℝ => (1 - s) ^ 2) (Set.Icc (-ℓ) 0) :=
      ((continuous_const.sub continuous_id).pow 2).continuousOn
    have hdiv_cont : ContinuousOn (fun s : ℝ => 1 / (1 - s) ^ 2) (Set.Icc (-ℓ) 0) :=
      continuousOn_const.div h1s_cont (fun s hs => pow_ne_zero 2 (by linarith [hs.2]))
    exact continuousOn_const.mul
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.add hdiv_cont)
  let G_ub : ℝ → ℝ := fun s => (32 / 15 : ℝ) ^ 2 * ((1 / 4 : ℝ) * Real.exp (4 * s) + 1 / (1 - s))
  have hGub_deriv : ∀ s ∈ Set.Icc (-ℓ) 0, HasDerivAt G_ub (g_ub s) s := by
    intro s hs
    have h1s : 1 - s ≠ 0 := by linarith [hs.2]
    have h4s : HasDerivAt (fun x : ℝ => 4 * x) 4 s := by
      have h := (hasDerivAt_id' s).const_mul (4 : ℝ)
      have heq : (4 : ℝ) * 1 = 4 := by ring
      rwa [heq] at h
    have he4 : HasDerivAt (fun x : ℝ => (1 / 4 : ℝ) * Real.exp (4 * x))
        ((1 / 4 : ℝ) * (Real.exp (4 * s) * 4)) s :=
      h4s.exp.const_mul (1 / 4 : ℝ)
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) s := by
      have h := (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)
      have heq : (0 : ℝ) - 1 = -1 := by ring
      rwa [heq] at h
    have hdiv : HasDerivAt (fun x : ℝ => 1 / (1 - x))
        ((0 * (1 - s) - 1 * (-1)) / (1 - s) ^ 2) s :=
      (hasDerivAt_const s (1 : ℝ)).fun_div hsub h1s
    have hraw := (he4.add hdiv).const_mul ((32 / 15 : ℝ) ^ 2)
    have hd_eq : (32 / 15 : ℝ) ^ 2 *
        ((1 / 4 : ℝ) * (Real.exp (4 * s) * 4) + (0 * (1 - s) - 1 * (-1)) / (1 - s) ^ 2) =
        g_ub s := by dsimp only [g_ub]; ring
    rwa [hd_eq] at hraw
  have h_mis_le := intervalIntegral.integral_mono_on hle0
    (ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hle0 hc_mis)
    (ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hle0 hc_gub)
    h_pt_mis
  rw [ftc_Icc hle0 hGub_deriv hc_gub] at h_mis_le
  have hGub_lt : G_ub 0 - G_ub (-ℓ) < 6 := by
    dsimp only [G_ub]
    rw [show (4 : ℝ) * 0 = 0 by ring, show (1 : ℝ) - 0 = 1 by ring,
      show (1 : ℝ) - (-ℓ) = 1 + ℓ by ring, Real.exp_zero]
    have hpos1 : 0 < (1 / 4 : ℝ) * Real.exp (4 * (-ℓ)) := by positivity
    have hpos2 : 0 < 1 / (1 + ℓ) := by positivity
    linarith
  have h_mis_lt : ∫ s in (-ℓ)..(0 : ℝ), (uEO' s - 2 * Q_tot * uP' s) ^ 2 < 6 := by
    rw [h_congr_mis]
    exact lt_of_le_of_lt h_mis_le hGub_lt
  exact ⟨fun s hs => ⟨hexp_lo s hs, hexp_hi s hs⟩, h_coion, huEO'_eq, h_mis_lt⟩

theorem theorem_3a4_finite_salt_escape_proof :
    (∀ (R κ ℓ : ℝ), 0 < R → 0 < κ → κ * R ≤ 1 → 0 < ℓ →
      ∀ (u du : ℝ → ℝ),
        (∀ s ∈ Set.Icc (-ℓ) 0, HasDerivAt u (du s) s) →
        (∀ s ∈ Set.Icc (-ℓ) 0,
          HasDerivAt du (Real.exp (u s) - ((κ * R) ^ 4 / 4) * Real.exp (4 * s - u s)) s) →
        u (-ℓ) = wManning (-ℓ) →
        du 0 = 2 →
        let ε_κ := (κ * R) ^ 4 / 16
        (∀ s ∈ Set.Icc (-ℓ) 0,
          Real.exp (wManning s) ≤ Real.exp (u s) ∧
          Real.exp (u s) ≤ (1 - ε_κ)⁻¹ * Real.exp (wManning s)) ∧
        let ρ := fun s : ℝ => Real.exp (u s) - ((κ * R) ^ 4 / 4) * Real.exp (4 * s - u s)
        let Q_tot := ∫ s in (-ℓ)..(0 : ℝ), ρ s
        let uEO' := fun s : ℝ => Q_tot - ∫ τ in (-ℓ)..s, ρ τ
        let uP' := fun s : ℝ => (1 / 2 : ℝ) * (1 - Real.exp (2 * s))
        ∫ s in (-ℓ)..(0 : ℝ), (uEO' s - 2 * Q_tot * uP' s) ^ 2 < 6) ∧
    (∀ (p D_ratio : ℝ), 0 < p → 0 < D_ratio →
      ∃ c₁ c₂ ℓ₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 1 ≤ ℓ₀ ∧
        ∀ (R κ ℓ : ℝ), 0 < R → 0 < κ → κ * R ≤ 1 → ℓ₀ ≤ ℓ →
        ∀ (u du : ℝ → ℝ),
          (∀ s ∈ Set.Icc (-ℓ) 0, HasDerivAt u (du s) s) →
          (∀ s ∈ Set.Icc (-ℓ) 0,
            HasDerivAt du (Real.exp (u s) - ((κ * R) ^ 4 / 4) * Real.exp (4 * s - u s)) s) →
          u (-ℓ) = wManning (-ℓ) →
          du 0 = 2 →
          let ρ := fun s : ℝ => Real.exp (u s) - ((κ * R) ^ 4 / 4) * Real.exp (4 * s - u s)
          let C_oh := ∫ s in (-ℓ)..(0 : ℝ),
            (Real.exp (u s) + D_ratio * ((κ * R) ^ 4 / 4) * Real.exp (4 * s - u s))
          let L11 := manningL11 ℓ
          let L12 := ∫ s in (-ℓ)..(0 : ℝ), ρ s * uPManning ℓ s
          let Q_tot := ∫ s in (-ℓ)..(0 : ℝ), ρ s
          let uEO' := fun s : ℝ => Q_tot - ∫ τ in (-ℓ)..s, ρ τ
          let B := ∫ s in (-ℓ)..(0 : ℝ), (uEO' s) ^ 2
          let β_EK := ((p / 2) * (L12 ^ 2 / L11)) / (C_oh + (p / 2) * (B - L12 ^ 2 / L11))
          c₁ * (p * ℓ) ≤ β_EK ∧ β_EK ≤ c₂ * (p * ℓ)) := by
  constructor
  · intro R κ ℓ hR hκ hκR hℓ u du hu hdu hbc_l hbc_0
    have hcore := thm3a4_core_bounds R κ ℓ hR hκ hκR hℓ u du hu hdu hbc_l hbc_0
    exact ⟨hcore.1, hcore.2.2.2⟩
  · intro p D_ratio hp hDr
    let c₁ : ℝ := (1 / 40 : ℝ) / (3 * (1 + D_ratio) + 3 * p)
    let c₂ : ℝ := 5
    refine ⟨c₁, c₂, 4, by dsimp only [c₁]; positivity, by norm_num, by norm_num, ?_⟩
    intro R κ ℓ hR hκ hκR hℓ4 u du hu hdu hbc_l hbc_0 ρ C_oh L11 L12 Q_tot uEO' B β_EK
    have hℓ_pos : 0 < ℓ := by linarith
    have hle0 : -ℓ ≤ (0 : ℝ) := by linarith
    obtain ⟨hsand, h_coion, huEO'_eq, h_mis_lt⟩ :=
      thm3a4_core_bounds R κ ℓ hR hκ hκR hℓ_pos u du hu hdu hbc_l hbc_0
    let ε_κ := (κ * R) ^ 4 / 16
    have hκR_pos : 0 < κ * R := mul_pos hκ hR
    have hκR4_le : (κ * R) ^ 4 ≤ 1 := by
      have h := pow_le_pow_left₀ hκR_pos.le hκR 4
      norm_num at h
      exact h
    have hε_le : ε_κ ≤ 1 / 16 := by dsimp only [ε_κ]; linarith
    have h1mε_pos : 0 < 1 - ε_κ := by linarith
    have h1mε_inv : (1 - ε_κ)⁻¹ ≤ 16 / 15 := by
      rw [inv_eq_one_div, div_le_div_iff₀ h1mε_pos (by norm_num)]
      linarith
    have h_mann := manning_exact_integrals ℓ hℓ_pos
    -- 1. Bounds on L11 = manningL11 ℓ for ℓ ≥ 4: ℓ / 8 ≤ L11 ≤ ℓ / 2
    have hL11_bounds : ℓ / 8 ≤ L11 ∧ L11 ≤ ℓ / 2 := by
      change ℓ / 8 ≤ manningL11 ℓ ∧ manningL11 ℓ ≤ ℓ / 2
      rw [h_mann.2.2.1]
      have he4_le_e2 : Real.exp (-4 * ℓ) ≤ Real.exp (-2 * ℓ) :=
        Real.exp_le_exp.mpr (by linarith)
      have he2_le_1 : Real.exp (-2 * ℓ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith)
      have he4_pos : 0 < Real.exp (-4 * ℓ) := Real.exp_pos _
      constructor <;> linarith
    have hL11_pos : 0 < L11 := lt_of_lt_of_le (by positivity) hL11_bounds.1
    -- 2. Bounds on ρ and uPManning on [-ℓ, 0]
    have hρ_sand : ∀ s ∈ Set.Icc (-ℓ) 0,
        (15 / 16 : ℝ) * Real.exp (wManning s) ≤ ρ s ∧
        ρ s ≤ (16 / 15 : ℝ) * Real.exp (wManning s) := by
      intro s hs
      have hlo1 : (1 - ε_κ) * Real.exp (u s) ≤ ρ s := by
        have hco := h_coion s hs
        dsimp only [ρ, ε_κ] at hco ⊢; linarith
      have hlo2 : (15 / 16 : ℝ) * Real.exp (wManning s) ≤ (1 - ε_κ) * Real.exp (u s) :=
        mul_le_mul (by linarith) (hsand s hs).1 (Real.exp_pos _).le h1mε_pos.le
      have hco_nn : 0 ≤ ((κ * R) ^ 4 / 4) * Real.exp (4 * s - u s) := by positivity
      have hhi : ρ s ≤ (16 / 15 : ℝ) * Real.exp (wManning s) := by
        calc ρ s
            ≤ Real.exp (u s) := by dsimp only [ρ]; linarith
          _ ≤ (1 - ε_κ)⁻¹ * Real.exp (wManning s) := (hsand s hs).2
          _ ≤ (16 / 15 : ℝ) * Real.exp (wManning s) :=
              mul_le_mul_of_nonneg_right h1mε_inv (Real.exp_pos _).le
      exact ⟨hlo2.trans hlo1, hhi⟩
    have huP_bounds : ∀ s ∈ Set.Icc (-ℓ) 0,
        0 ≤ uPManning ℓ s ∧ uPManning ℓ s ≤ ℓ / 2 := by
      intro s hs
      unfold uPManning
      have he_le1 : Real.exp (2 * s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.2])
      have he_ge : Real.exp (-2 * ℓ) ≤ Real.exp (2 * s) :=
        Real.exp_le_exp.mpr (by linarith [hs.1])
      have hdiff_eq : Real.exp (2 * s) - Real.exp (-2 * ℓ) =
          Real.exp (2 * s) * (1 - Real.exp (-2 * (s + ℓ))) := by
        rw [mul_sub, mul_one, ← Real.exp_add]
        congr 2; ring
      have h1_sub : 1 - Real.exp (-2 * (s + ℓ)) ≤ 2 * (s + ℓ) := by
        linarith [Real.add_one_le_exp (-2 * (s + ℓ))]
      have hdiff_le : Real.exp (2 * s) - Real.exp (-2 * ℓ) ≤ 2 * (s + ℓ) := by
        rw [hdiff_eq]
        calc Real.exp (2 * s) * (1 - Real.exp (-2 * (s + ℓ)))
            ≤ Real.exp (2 * s) * (2 * (s + ℓ)) :=
              mul_le_mul_of_nonneg_left h1_sub (Real.exp_pos _).le
          _ ≤ 1 * (2 * (s + ℓ)) :=
              mul_le_mul_of_nonneg_right he_le1 (by linarith [hs.1])
          _ = 2 * (s + ℓ) := one_mul _
      constructor <;> linarith [hs.2]
    -- Continuity of functions on [-ℓ, 0]
    have hu_cont : ContinuousOn u (Set.Icc (-ℓ) 0) := HasDerivAt.continuousOn hu
    have hdu_cont : ContinuousOn du (Set.Icc (-ℓ) 0) := HasDerivAt.continuousOn hdu
    have hρ_cont : ContinuousOn ρ (Set.Icc (-ℓ) 0) := by
      dsimp only [ρ]
      exact (Real.continuous_exp.comp_continuousOn hu_cont).sub
        (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
          ((continuousOn_const.mul continuousOn_id).sub hu_cont)))
    have huP_cont : Continuous (uPManning ℓ) := by
      unfold uPManning
      exact (((continuous_id.add continuous_const).div_const 2).sub
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
          continuous_const).div_const 4))
    have hexpw_cont : ContinuousOn (fun s => Real.exp (wManning s)) (Set.Icc (-ℓ) 0) :=
      Real.continuous_exp.comp_continuousOn
        (HasDerivAt.continuousOn fun s hs => (hasDerivAt_wManning (by linarith [hs.2])).1)
    -- 3. Bounds on L12: (45 / 256) * ℓ ≤ L12 ≤ (16 / 15) * ℓ
    have hL12_hi : L12 ≤ (16 / 15 : ℝ) * ℓ := by
      have hi_lhs : IntervalIntegrable (fun s => ρ s * uPManning ℓ s) volume (-ℓ) 0 :=
        ContinuousOn.intervalIntegrable_of_Icc hle0 (hρ_cont.mul huP_cont.continuousOn)
      have hi_rhs : IntervalIntegrable
          (fun s => ((8 / 15 : ℝ) * ℓ) * Real.exp (wManning s)) volume (-ℓ) 0 :=
        ContinuousOn.intervalIntegrable_of_Icc hle0 (continuousOn_const.mul hexpw_cont)
      have hm := intervalIntegral.integral_mono_on hle0 hi_lhs hi_rhs
        (fun s hs => by
          have := mul_le_mul (hρ_sand s hs).2 (huP_bounds s hs).2
            (huP_bounds s hs).1 (by positivity)
          linarith [show ((16 / 15 : ℝ) * Real.exp (wManning s)) * (ℓ / 2) =
            ((8 / 15 : ℝ) * ℓ) * Real.exp (wManning s) by ring])
      rw [intervalIntegral.integral_const_mul] at hm
      change L12 ≤ ((8 / 15 : ℝ) * ℓ) * manningCoh ℓ at hm
      have hCoh_lt2 : manningCoh ℓ ≤ 2 := h_mann.2.1.le
      have hm2 : ((8 / 15 : ℝ) * ℓ) * manningCoh ℓ ≤ ((8 / 15 : ℝ) * ℓ) * 2 :=
        mul_le_mul_of_nonneg_left hCoh_lt2 (by positivity)
      linarith
    have hL12_lo : (45 / 256 : ℝ) * ℓ ≤ L12 := by
      have hmid1 : -ℓ ≤ -(ℓ / 2) := by linarith
      have hmid2 : -(ℓ / 2) ≤ (0 : ℝ) := by linarith
      have hsub1 : Set.Icc (-ℓ) (-(ℓ / 2)) ⊆ Set.Icc (-ℓ) 0 :=
        fun s hs => ⟨hs.1, hs.2.trans hmid2⟩
      have hsub2 : Set.Icc (-(ℓ / 2)) 0 ⊆ Set.Icc (-ℓ) 0 :=
        fun s hs => ⟨hmid1.trans hs.1, hs.2⟩
      have hc_prod : ContinuousOn (fun s => ρ s * uPManning ℓ s) (Set.Icc (-ℓ) 0) :=
        hρ_cont.mul huP_cont.continuousOn
      have hi1 : IntervalIntegrable (fun s => ρ s * uPManning ℓ s) volume (-ℓ) (-(ℓ / 2)) :=
        ContinuousOn.intervalIntegrable_of_Icc hmid1 (hc_prod.mono hsub1)
      have hi2 : IntervalIntegrable (fun s => ρ s * uPManning ℓ s) volume (-(ℓ / 2)) 0 :=
        ContinuousOn.intervalIntegrable_of_Icc hmid2 (hc_prod.mono hsub2)
      have hsplit : L12 = (∫ s in (-ℓ)..(-(ℓ / 2)), ρ s * uPManning ℓ s) +
          (∫ s in (-(ℓ / 2))..(0 : ℝ), ρ s * uPManning ℓ s) :=
        (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
      have hleft_nn : 0 ≤ ∫ s in (-ℓ)..(-(ℓ / 2)), ρ s * uPManning ℓ s :=
        intervalIntegral.integral_nonneg hmid1 (fun s hs => by
          have hs0 := hsub1 hs
          have hρ_nn : 0 ≤ ρ s := le_trans (by positivity) (hρ_sand s hs0).1
          exact mul_nonneg hρ_nn (huP_bounds s hs0).1)
      have hi_lo : IntervalIntegrable
          (fun s => ((45 / 256 : ℝ) * ℓ) * Real.exp (wManning s)) volume (-(ℓ / 2)) 0 :=
        ContinuousOn.intervalIntegrable_of_Icc hmid2
          (continuousOn_const.mul (hexpw_cont.mono hsub2))
      have hm := intervalIntegral.integral_mono_on hmid2 hi_lo hi2
        (fun s hs => by
          have hs0 := hsub2 hs
          have huP_mid : (3 / 16 : ℝ) * ℓ ≤ uPManning ℓ s := by
            unfold uPManning
            have he_le1 : Real.exp (2 * s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.2])
            have he_nn : 0 ≤ Real.exp (-2 * ℓ) := (Real.exp_pos _).le
            linarith [hs.1]
          have hmul := mul_le_mul (hρ_sand s hs0).1 huP_mid (by positivity)
            (le_trans (by positivity) (hρ_sand s hs0).1)
          linarith [show ((15 / 16 : ℝ) * Real.exp (wManning s)) * ((3 / 16 : ℝ) * ℓ) =
            ((45 / 256 : ℝ) * ℓ) * Real.exp (wManning s) by ring])
      rw [intervalIntegral.integral_const_mul] at hm
      have hCoh_half : 1 ≤ ∫ s in (-(ℓ / 2))..(0 : ℝ), Real.exp (wManning s) := by
        change 1 ≤ manningCoh (ℓ / 2)
        rw [(manning_exact_integrals (ℓ / 2) (by linarith)).1,
          le_div_iff₀ (by linarith : 0 < 1 + ℓ / 2)]
        linarith
      have hm2 : (45 / 256 : ℝ) * ℓ * 1 ≤
          ((45 / 256 : ℝ) * ℓ) * ∫ s in (-(ℓ / 2))..(0 : ℝ), Real.exp (wManning s) :=
        mul_le_mul_of_nonneg_left hCoh_half (by positivity)
      linarith
    have hL12_sq_L11_lo : (1 / 20 : ℝ) * ℓ ≤ L12 ^ 2 / L11 := by
      rw [le_div_iff₀ hL11_pos]
      have hsq : ((45 / 256 : ℝ) * ℓ) ^ 2 ≤ L12 ^ 2 :=
        pow_le_pow_left₀ (by positivity) hL12_lo 2
      calc (1 / 20 : ℝ) * ℓ * L11
          ≤ (1 / 20 : ℝ) * ℓ * (ℓ / 2) :=
            mul_le_mul_of_nonneg_left hL11_bounds.2 (by positivity)
        _ = (1 / 40 : ℝ) * ℓ ^ 2 := by ring
        _ ≤ (45 / 256 : ℝ) ^ 2 * ℓ ^ 2 :=
            mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg ℓ)
        _ = ((45 / 256 : ℝ) * ℓ) ^ 2 := by ring
        _ ≤ L12 ^ 2 := hsq
    have hL12_sq_L11_hi : L12 ^ 2 / L11 ≤ 10 * ℓ := by
      rw [div_le_iff₀ hL11_pos]
      have hL12_nn : 0 ≤ L12 := le_trans (by positivity) hL12_lo
      have hsq : L12 ^ 2 ≤ ((16 / 15 : ℝ) * ℓ) ^ 2 :=
        pow_le_pow_left₀ hL12_nn hL12_hi 2
      calc L12 ^ 2
          ≤ ((16 / 15 : ℝ) * ℓ) ^ 2 := hsq
        _ = (16 / 15 : ℝ) ^ 2 * ℓ ^ 2 := by ring
        _ ≤ (5 / 4 : ℝ) * ℓ ^ 2 :=
            mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg ℓ)
        _ = 10 * ℓ * (ℓ / 8) := by ring
        _ ≤ 10 * ℓ * L11 := mul_le_mul_of_nonneg_left hL11_bounds.1 (by positivity)
    -- 4. Bounds on C_oh: 1 ≤ C_oh ≤ 3 * (1 + D_ratio)
    have hc_Coh_int : ContinuousOn
        (fun s => Real.exp (u s) + D_ratio * ((κ * R) ^ 4 / 4) * Real.exp (4 * s - u s))
        (Set.Icc (-ℓ) 0) :=
      (Real.continuous_exp.comp_continuousOn hu_cont).add
        ((continuousOn_const.mul continuousOn_const).mul
          (Real.continuous_exp.comp_continuousOn
            ((continuousOn_const.mul continuousOn_id).sub hu_cont)))
    have hCoh_lo : 1 ≤ C_oh := by
      have hm := intervalIntegral.integral_mono_on hle0
        (ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hle0 hexpw_cont)
        (ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hle0 hc_Coh_int)
        (fun s hs => by
          have hco_nn : 0 ≤ D_ratio * ((κ * R) ^ 4 / 4) * Real.exp (4 * s - u s) := by positivity
          linarith [(hsand s hs).1])
      change manningCoh ℓ ≤ C_oh at hm
      have h1_le_mann : 1 ≤ manningCoh ℓ := by
        rw [h_mann.1, le_div_iff₀ (by linarith : 0 < 1 + ℓ)]
        linarith
      exact h1_le_mann.trans hm
    have hCoh_hi : C_oh ≤ 3 * (1 + D_ratio) := by
      have hi_rhs_coh : IntervalIntegrable
          (fun s => ((16 / 15 : ℝ) * (1 + D_ratio)) * Real.exp (wManning s)) volume (-ℓ) 0 :=
        ContinuousOn.intervalIntegrable_of_Icc hle0 (continuousOn_const.mul hexpw_cont)
      have hm := intervalIntegral.integral_mono_on hle0
        (ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hle0 hc_Coh_int)
        hi_rhs_coh
        (fun s hs => by
          have hco1 : ((κ * R) ^ 4 / 4) * Real.exp (4 * s - u s) ≤ Real.exp (u s) := by
            have hco := h_coion s hs
            have hle1 : ε_κ * Real.exp (u s) ≤ 1 * Real.exp (u s) :=
              mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
            dsimp only [ε_κ] at hco hle1
            linarith
          have hsum1 : Real.exp (u s) + D_ratio * ((κ * R) ^ 4 / 4) * Real.exp (4 * s - u s) ≤
              (1 + D_ratio) * Real.exp (u s) := by
            have := mul_le_mul_of_nonneg_left hco1 hDr.le
            linarith
          have hsum2 : (1 + D_ratio) * Real.exp (u s) ≤
              (1 + D_ratio) * ((16 / 15 : ℝ) * Real.exp (wManning s)) :=
            mul_le_mul_of_nonneg_left
              ((hsand s hs).2.trans (mul_le_mul_of_nonneg_right h1mε_inv (Real.exp_pos _).le))
              (by positivity)
          linarith [show (1 + D_ratio) * ((16 / 15 : ℝ) * Real.exp (wManning s)) =
            ((16 / 15 : ℝ) * (1 + D_ratio)) * Real.exp (wManning s) by ring])
      rw [intervalIntegral.integral_const_mul] at hm
      change C_oh ≤ ((16 / 15 : ℝ) * (1 + D_ratio)) * manningCoh ℓ at hm
      have hm2 : ((16 / 15 : ℝ) * (1 + D_ratio)) * manningCoh ℓ ≤
          ((16 / 15 : ℝ) * (1 + D_ratio)) * 2 :=
        mul_le_mul_of_nonneg_left h_mann.2.1.le (by positivity)
      linarith
    -- 5. Bounds on B - L12^2 / L11 via IBP: 0 ≤ B - L12^2 / L11 ≤ 6
    let uP' : ℝ → ℝ := fun s => (1 / 2 : ℝ) * (1 - Real.exp (2 * s))
    have hc_uP' : Continuous uP' := by
      dsimp only [uP']
      exact continuous_const.mul (continuous_const.sub
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
    have huP_deriv : ∀ s : ℝ, HasDerivAt (uPManning ℓ) (uP' s) s := by
      intro s
      unfold uPManning
      have h1 : HasDerivAt (fun x : ℝ => (x + ℓ) / 2) ((1 + 0) / 2) s :=
        ((hasDerivAt_id' s).add (hasDerivAt_const s ℓ)).div_const 2
      have h2x : HasDerivAt (fun x : ℝ => 2 * x) 2 s := by
        have h := (hasDerivAt_id' s).const_mul (2 : ℝ)
        have heq : (2 : ℝ) * 1 = 2 := by ring
        rwa [heq] at h
      have h2 : HasDerivAt (fun x : ℝ => (Real.exp (2 * x) - Real.exp (-2 * ℓ)) / 4)
          ((Real.exp (2 * s) * 2 - 0) / 4) s :=
        (h2x.exp.sub (hasDerivAt_const s (Real.exp (-2 * ℓ)))).div_const 4
      have hraw := h1.sub h2
      have hd_eq : (1 + 0) / 2 - (Real.exp (2 * s) * 2 - 0) / 4 = uP' s := by
        dsimp only [uP']; ring
      rwa [hd_eq] at hraw
    have huP_neg_l : uPManning ℓ (-ℓ) = 0 := by
      unfold uPManning
      rw [show (2 : ℝ) * (-ℓ) = -2 * ℓ by ring]
      ring
    have hB_eq : B = ∫ s in (-ℓ)..(0 : ℝ), (2 - du s) ^ 2 := by
      dsimp only [B]
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le hle0]
      intro s hs
      have huEO'_s : uEO' s = 2 - du s := huEO'_eq s hs
      change (uEO' s) ^ 2 = (2 - du s) ^ 2
      rw [huEO'_s]
    have hL12_ibp : L12 = ∫ s in (-ℓ)..(0 : ℝ), (2 - du s) * uP' s := by
      let G12 : ℝ → ℝ := fun s => (2 - du s) * uPManning ℓ s
      have hG12_deriv : ∀ s ∈ Set.Icc (-ℓ) 0,
          HasDerivAt G12 ((2 - du s) * uP' s - ρ s * uPManning ℓ s) s := by
        intro s hs
        have h1 : HasDerivAt (fun x => 2 - du x) (0 - ρ s) s :=
          (hasDerivAt_const s (2 : ℝ)).sub (hdu s hs)
        have hraw := h1.mul (huP_deriv s)
        have hd_eq : (0 - ρ s) * uPManning ℓ s + (2 - du s) * uP' s =
            (2 - du s) * uP' s - ρ s * uPManning ℓ s := by ring
        rwa [hd_eq] at hraw
      have hc_b12 : ContinuousOn (fun s => (2 - du s) * uP' s) (Set.Icc (-ℓ) 0) :=
        (continuousOn_const.sub hdu_cont).mul hc_uP'.continuousOn
      have hc_a12 : ContinuousOn (fun s => ρ s * uPManning ℓ s) (Set.Icc (-ℓ) 0) :=
        hρ_cont.mul huP_cont.continuousOn
      have hi_b12 : IntervalIntegrable (fun s => (2 - du s) * uP' s) volume (-ℓ) 0 :=
        ContinuousOn.intervalIntegrable_of_Icc hle0 hc_b12
      have hi_a12 : IntervalIntegrable (fun s => ρ s * uPManning ℓ s) volume (-ℓ) 0 :=
        ContinuousOn.intervalIntegrable_of_Icc hle0 hc_a12
      have hftc := ftc_Icc hle0 hG12_deriv (hc_b12.sub hc_a12)
      dsimp only [G12] at hftc
      rw [hbc_0, huP_neg_l, intervalIntegral.integral_sub hi_b12 hi_a12] at hftc
      dsimp only [L12]
      linarith
    have hL11_ibp : L11 = ∫ s in (-ℓ)..(0 : ℝ), (uP' s) ^ 2 := by
      let G11 : ℝ → ℝ := fun s => uP' s * uPManning ℓ s
      have hG11_deriv : ∀ s ∈ Set.Icc (-ℓ) 0,
          HasDerivAt G11 ((uP' s) ^ 2 - uPManning ℓ s * Real.exp (2 * s)) s := by
        intro s _
        have h2x : HasDerivAt (fun x : ℝ => 2 * x) 2 s := by
          have h := (hasDerivAt_id' s).const_mul (2 : ℝ)
          have heq : (2 : ℝ) * 1 = 2 := by ring
          rwa [heq] at h
        have huP'_d : HasDerivAt uP' ((1 / 2 : ℝ) * (0 - Real.exp (2 * s) * 2)) s :=
          ((hasDerivAt_const s (1 : ℝ)).sub h2x.exp).const_mul (1 / 2 : ℝ)
        have hraw := huP'_d.mul (huP_deriv s)
        have hd_eq : ((1 / 2 : ℝ) * (0 - Real.exp (2 * s) * 2)) * uPManning ℓ s +
            uP' s * uP' s = (uP' s) ^ 2 - uPManning ℓ s * Real.exp (2 * s) := by ring
        rwa [hd_eq] at hraw
      have hc_b11 : ContinuousOn (fun s => (uP' s) ^ 2) (Set.Icc (-ℓ) 0) :=
        (hc_uP'.pow 2).continuousOn
      have hc_a11 : ContinuousOn (fun s => uPManning ℓ s * Real.exp (2 * s)) (Set.Icc (-ℓ) 0) :=
        (huP_cont.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
      have hi_b11 : IntervalIntegrable (fun s => (uP' s) ^ 2) volume (-ℓ) 0 :=
        ContinuousOn.intervalIntegrable_of_Icc hle0 hc_b11
      have hi_a11 : IntervalIntegrable
          (fun s => uPManning ℓ s * Real.exp (2 * s)) volume (-ℓ) 0 :=
        ContinuousOn.intervalIntegrable_of_Icc hle0 hc_a11
      have hftc := ftc_Icc hle0 hG11_deriv (hc_b11.sub hc_a11)
      dsimp only [G11] at hftc
      have huP'_0 : uP' 0 = 0 := by
        dsimp only [uP']
        rw [show (2 : ℝ) * 0 = 0 by ring, Real.exp_zero]
        ring
      rw [huP'_0, huP_neg_l, intervalIntegral.integral_sub hi_b11 hi_a11] at hftc
      change manningL11 ℓ = ∫ s in (-ℓ)..(0 : ℝ), (uP' s) ^ 2
      unfold manningL11
      linarith
    have h_quad : ∀ α : ℝ,
        ∫ s in (-ℓ)..(0 : ℝ), ((2 - du s) - α * uP' s) ^ 2 =
          B - 2 * α * L12 + α ^ 2 * L11 := by
      intro α
      have hexp : ∀ s : ℝ, ((2 - du s) - α * uP' s) ^ 2 =
          ((2 - du s) ^ 2 - (2 * α) * ((2 - du s) * uP' s)) + α ^ 2 * (uP' s) ^ 2 := by
        intro s; ring
      simp_rw [hexp]
      have hi1 : IntervalIntegrable (fun s => (2 - du s) ^ 2) volume (-ℓ) 0 :=
        ContinuousOn.intervalIntegrable_of_Icc hle0 ((continuousOn_const.sub hdu_cont).pow 2)
      have hi2 : IntervalIntegrable (fun s => (2 * α) * ((2 - du s) * uP' s)) volume (-ℓ) 0 :=
        ContinuousOn.intervalIntegrable_of_Icc hle0
          (continuousOn_const.mul ((continuousOn_const.sub hdu_cont).mul hc_uP'.continuousOn))
      have hi3 : IntervalIntegrable (fun s => α ^ 2 * (uP' s) ^ 2) volume (-ℓ) 0 :=
        (continuous_const.mul (hc_uP'.pow 2)).intervalIntegrable (-ℓ) 0
      rw [intervalIntegral.integral_add (hi1.sub hi2) hi3,
        intervalIntegral.integral_sub hi1 hi2,
        intervalIntegral.integral_const_mul (2 * α),
        intervalIntegral.integral_const_mul (α ^ 2),
        ← hB_eq, ← hL12_ibp, ← hL11_ibp]
    have h_schur_nn : 0 ≤ B - L12 ^ 2 / L11 := by
      have hnn : 0 ≤ ∫ s in (-ℓ)..(0 : ℝ), ((2 - du s) - (L12 / L11) * uP' s) ^ 2 :=
        intervalIntegral.integral_nonneg hle0 (fun s _ => sq_nonneg _)
      rw [h_quad (L12 / L11)] at hnn
      have halg : B - 2 * (L12 / L11) * L12 + (L12 / L11) ^ 2 * L11 = B - L12 ^ 2 / L11 := by
        field [hL11_pos.ne']
      rwa [halg] at hnn
    have h_schur_hi : B - L12 ^ 2 / L11 ≤ 6 := by
      have hcongr : ∫ s in (-ℓ)..(0 : ℝ), ((2 - du s) - (2 * Q_tot) * uP' s) ^ 2 =
          ∫ s in (-ℓ)..(0 : ℝ), (uEO' s - 2 * Q_tot * uP' s) ^ 2 := by
        apply intervalIntegral.integral_congr
        rw [Set.uIcc_of_le hle0]
        intro s hs
        have huEO'_s : uEO' s = 2 - du s := huEO'_eq s hs
        change ((2 - du s) - (2 * Q_tot) * uP' s) ^ 2 = (uEO' s - 2 * Q_tot * uP' s) ^ 2
        rw [huEO'_s]
      have hq := h_quad (2 * Q_tot)
      rw [hcongr] at hq
      have halg : B - 2 * (2 * Q_tot) * L12 + (2 * Q_tot) ^ 2 * L11 =
          (B - L12 ^ 2 / L11) + L11 * (2 * Q_tot - L12 / L11) ^ 2 := by
        field [hL11_pos.ne']
      have hextra_nn : 0 ≤ L11 * (2 * Q_tot - L12 / L11) ^ 2 :=
        mul_nonneg hL11_pos.le (sq_nonneg _)
      linarith
    -- 6. Combine bounds for β_EK
    set Den := C_oh + (p / 2) * (B - L12 ^ 2 / L11)
    have hDen_lo : 1 ≤ Den := by
      dsimp only [Den]
      have : 0 ≤ (p / 2) * (B - L12 ^ 2 / L11) := by positivity
      linarith
    have hDen_hi : Den ≤ 3 * (1 + D_ratio) + 3 * p := by
      dsimp only [Den]
      have : (p / 2) * (B - L12 ^ 2 / L11) ≤ (p / 2) * 6 :=
        mul_le_mul_of_nonneg_left h_schur_hi (by positivity)
      linarith
    have hDen_pos : 0 < Den := lt_of_lt_of_le zero_lt_one hDen_lo
    have hnum_lo : (1 / 40 : ℝ) * (p * ℓ) ≤ (p / 2) * (L12 ^ 2 / L11) := by
      have hm := mul_le_mul_of_nonneg_left hL12_sq_L11_lo (by positivity : 0 ≤ p / 2)
      linarith
    have hnum_hi : (p / 2) * (L12 ^ 2 / L11) ≤ 5 * (p * ℓ) := by
      have hm := mul_le_mul_of_nonneg_left hL12_sq_L11_hi (by positivity : 0 ≤ p / 2)
      linarith
    constructor
    · change c₁ * (p * ℓ) ≤ ((p / 2) * (L12 ^ 2 / L11)) / Den
      rw [le_div_iff₀ hDen_pos]
      have hDmax_pos : 0 < 3 * (1 + D_ratio) + 3 * p := by positivity
      calc c₁ * (p * ℓ) * Den
          ≤ c₁ * (p * ℓ) * (3 * (1 + D_ratio) + 3 * p) :=
            mul_le_mul_of_nonneg_left hDen_hi (by dsimp only [c₁]; positivity)
        _ = (1 / 40 : ℝ) * (p * ℓ) := by
            dsimp only [c₁]; field [hDmax_pos.ne']
        _ ≤ (p / 2) * (L12 ^ 2 / L11) := hnum_lo
    · change ((p / 2) * (L12 ^ 2 / L11)) / Den ≤ c₂ * (p * ℓ)
      rw [div_le_iff₀ hDen_pos]
      calc (p / 2) * (L12 ^ 2 / L11)
          ≤ 5 * (p * ℓ) := hnum_hi
        _ = c₂ * (p * ℓ) * 1 := by dsimp only [c₂]; ring
        _ ≤ c₂ * (p * ℓ) * Den :=
            mul_le_mul_of_nonneg_left hDen_lo (by dsimp only [c₂]; positivity)

end ElectrokineticTransportLaw.Proofs.Thm3RadialCore
