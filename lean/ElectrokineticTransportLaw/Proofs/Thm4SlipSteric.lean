-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ElectrokineticTransportLaw.ChallengeDefs
public import Mathlib.Tactic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

namespace ElectrokineticTransportLaw.Proofs.Thm4SlipSteric

open MeasureTheory Filter Topology

/-! ## General Algebraic, Calculus, and Integral Helpers -/

private lemma div_eq_div_of_mul_eq {x y z w : ℝ} (hy : y ≠ 0) (hw : w ≠ 0)
    (h : x * w = z * y) : x / y = z / w := by
  rw [div_eq_iff hy, eq_comm]
  calc z / w * y = (z * y) / w := div_mul_eq_mul_div z w y
    _ = (w * x) / (w * 1) := by rw [← h, mul_comm x w, mul_one]
    _ = x / 1 := mul_div_mul_left x 1 hw
    _ = x := div_one x

private lemma quad_discriminant_le {A B C : ℝ} (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (h : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + B) : C ^ 2 ≤ A * B := by
  rcases eq_or_lt_of_le hA with hA0 | hA_pos
  · by_cases hC : C = 0
    · simp [← hA0, hC]
    · exfalso
      have h2C : 2 * C ≠ 0 := mul_ne_zero two_ne_zero hC
      have ht := h ((B + 1) / (2 * C))
      have h1 : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by
        calc 2 * ((B + 1) / (2 * C)) * C = ((B + 1) / (2 * C)) * (2 * C) := by ring
          _ = B + 1 := div_mul_cancel₀ (B + 1) h2C
      rw [← hA0, mul_zero, h1] at ht
      linarith
  · have hA_mul : 0 ≤ A * ((C / A) ^ 2 * A - 2 * (C / A) * C + B) :=
      mul_nonneg hA_pos.le (h (C / A))
    have hCA : (C / A) * A = C := div_mul_cancel₀ C hA_pos.ne'
    have hid : A * ((C / A) ^ 2 * A - 2 * (C / A) * C + B) = A * B - C ^ 2 := by
      calc A * ((C / A) ^ 2 * A - 2 * (C / A) * C + B)
          = ((C / A) * A) ^ 2 - 2 * ((C / A) * A) * C + A * B := by ring
        _ = C ^ 2 - 2 * C * C + A * B := by rw [hCA]
        _ = A * B - C ^ 2 := by ring
    rw [hid] at hA_mul
    linarith

private lemma nonneg_of_second_deriv_nonpos {a b : ℝ} {φ φ' φ'' : ℝ → ℝ}
    (hφ : ∀ x ∈ Set.Icc a b, HasDerivAt φ (φ' x) x)
    (hφ' : ∀ x ∈ Set.Icc a b, HasDerivAt φ' (φ'' x) x)
    (hφ'' : ∀ x ∈ Set.Icc a b, φ'' x ≤ 0)
    (ha : 0 ≤ φ a) (hb : 0 ≤ φ b) :
    ∀ x ∈ Set.Icc a b, 0 ≤ φ x := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with hax_eq | hax
  · rw [← hax_eq]; exact ha
  rcases eq_or_lt_of_le hx.2 with hxb_eq | hxb
  · rw [hxb_eq]; exact hb
  by_contra hlt
  push Not at hlt
  have hcont : ContinuousOn φ (Set.Icc a b) :=
    fun y hy => (hφ y hy).continuousAt.continuousWithinAt
  have hcont' : ContinuousOn φ' (Set.Icc a b) :=
    fun y hy => (hφ' y hy).continuousAt.continuousWithinAt
  have hsub1 : Set.Icc a x ⊆ Set.Icc a b := fun y hy => ⟨hy.1, hy.2.trans hxb.le⟩
  have hsub2 : Set.Icc x b ⊆ Set.Icc a b := fun y hy => ⟨hax.le.trans hy.1, hy.2⟩
  obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope φ φ' hax (hcont.mono hsub1)
    (fun y hy => hφ y (hsub1 ⟨hy.1.le, hy.2.le⟩))
  obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope φ φ' hxb (hcont.mono hsub2)
    (fun y hy => hφ y (hsub2 ⟨hy.1.le, hy.2.le⟩))
  have hc₁_neg : φ' c₁ < 0 := by
    rw [hslope₁]
    exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hc₂_pos : 0 < φ' c₂ := by
    rw [hslope₂]
    exact div_pos (by linarith) (by linarith)
  have hc₁₂ : c₁ < c₂ := hc₁.2.trans hc₂.1
  have hsub3 : Set.Icc c₁ c₂ ⊆ Set.Icc a b :=
    fun y hy => ⟨hc₁.1.le.trans hy.1, hy.2.trans hc₂.2.le⟩
  obtain ⟨d, hd, hslope₃⟩ := exists_hasDerivAt_eq_slope φ' φ'' hc₁₂ (hcont'.mono hsub3)
    (fun y hy => hφ' y (hsub3 ⟨hy.1.le, hy.2.le⟩))
  have hd_mem : d ∈ Set.Icc a b := hsub3 ⟨hd.1.le, hd.2.le⟩
  have hd_pos : 0 < φ'' d := by
    rw [hslope₃]
    exact div_pos (by linarith) (by linarith)
  linarith [hφ'' d hd_mem]

private lemma ftc_of_le {a b : ℝ} (hab : a ≤ b) {F f : ℝ → ℝ}
    (hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt F (f x) x)
    (hcont : ContinuousOn f (Set.Icc a b)) :
    ∫ x in a..b, f x = F b - F a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · rwa [Set.uIcc_of_le hab]
  · exact ContinuousOn.intervalIntegrable_of_Icc hab hcont

private lemma interval_cauchy_schwarz {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) :
    (∫ x in a..b, g x) ^ 2 ≤ (b - a) * ∫ x in a..b, (g x) ^ 2 := by
  rcases eq_or_lt_of_le hab with hab_eq | hlt
  · rw [← hab_eq]; simp
  · set I₁ := ∫ x in a..b, g x
    set I₂ := ∫ x in a..b, (g x) ^ 2
    set μ := I₁ / (b - a)
    have hba : 0 < b - a := sub_pos.mpr hlt
    have hint_g : IntervalIntegrable g volume a b :=
      ContinuousOn.intervalIntegrable_of_Icc hab hg
    have hint_g2 : IntervalIntegrable (fun x => (g x) ^ 2) volume a b :=
      ContinuousOn.intervalIntegrable_of_Icc hab (hg.pow 2)
    have hint_lin : IntervalIntegrable (fun x => (-2 * μ) * g x) volume a b :=
      hint_g.const_mul (-2 * μ)
    have hint_c : IntervalIntegrable (fun _ : ℝ => μ ^ 2) volume a b :=
      intervalIntegrable_const
    have hnn : 0 ≤ ∫ x in a..b, (g x - μ) ^ 2 :=
      intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)
    have hexp : (∫ x in a..b, (g x - μ) ^ 2) = I₂ + ((-2 * μ) * I₁ + (b - a) * μ ^ 2) := by
      have hcongr : (fun x => (g x - μ) ^ 2) =
          (fun x => (g x) ^ 2 + ((-2 * μ) * g x + μ ^ 2)) := by
        ext x; ring
      rw [hcongr, intervalIntegral.integral_add hint_g2 (hint_lin.add hint_c),
        intervalIntegral.integral_add hint_lin hint_c,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    rw [hexp] at hnn
    have hmul : 0 ≤ (b - a) * (I₂ + ((-2 * μ) * I₁ + (b - a) * μ ^ 2)) :=
      mul_nonneg hba.le hnn
    have hμ : μ * (b - a) = I₁ := div_mul_cancel₀ I₁ hba.ne'
    have hid : (b - a) * (I₂ + ((-2 * μ) * I₁ + (b - a) * μ ^ 2)) =
        (b - a) * I₂ - I₁ ^ 2 := by
      calc (b - a) * (I₂ + ((-2 * μ) * I₁ + (b - a) * μ ^ 2))
          = (b - a) * I₂ - 2 * (μ * (b - a)) * I₁ + (μ * (b - a)) ^ 2 := by ring
        _ = (b - a) * I₂ - 2 * I₁ * I₁ + I₁ ^ 2 := by rw [hμ]
        _ = (b - a) * I₂ - I₁ ^ 2 := by ring
    rw [hid] at hmul
    linarith

/-! ## Private Lemmas for Theorem 4(a) -/

private lemma thm4a_part1 {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (I : NavierSlip3DInputs d Ω) :
    let b_eff := (I.b⁻¹ - I.κ_max)⁻¹
    0 < b_eff ∧
    ∫ x in Ω, I.W_PB x * ‖I.u x‖ ^ 2 ≤ (I.Λ0_scal + b_eff * I.S_eff) * I.Φ_slip_dimless := by
  dsimp only
  have hb_sub : 0 < I.b⁻¹ - I.κ_max := by
    have h1 : I.b * I.b⁻¹ = 1 := mul_inv_cancel₀ I.hb.ne'
    nlinarith [I.hb, I.hbκ, h1]
  have hbeff_pos : 0 < (I.b⁻¹ - I.κ_max)⁻¹ := inv_pos.mpr hb_sub
  refine ⟨hbeff_pos, ?_⟩
  set A := ∫ x in Ω, I.W_PB x * ‖I.u0 x‖ ^ 2
  set B := ∫ x in Ω, I.W_PB x * ‖I.uh x‖ ^ 2
  set C := ∫ x in Ω, I.W_PB x * ‖I.u0 x‖ * ‖I.uh x‖
  have hA_nn : 0 ≤ A :=
    setIntegral_nonneg I.hΩ (fun x hx => mul_nonneg (I.hW_nn x hx) (sq_nonneg _))
  have hB_nn : 0 ≤ B :=
    setIntegral_nonneg I.hΩ (fun x hx => mul_nonneg (I.hW_nn x hx) (sq_nonneg _))
  have hint_2cross : Integrable (fun x => 2 * (I.W_PB x * ‖I.u0 x‖ * ‖I.uh x‖))
      (volume.restrict Ω) :=
    Integrable.const_mul I.hint_Wcross 2
  have hint_sum1 : Integrable
      (fun x => I.W_PB x * ‖I.u0 x‖ ^ 2 + 2 * (I.W_PB x * ‖I.u0 x‖ * ‖I.uh x‖))
      (volume.restrict Ω) :=
    Integrable.fun_add I.hint_Wu0 hint_2cross
  have hint_rhs : IntegrableOn
      (fun x => (I.W_PB x * ‖I.u0 x‖ ^ 2 + 2 * (I.W_PB x * ‖I.u0 x‖ * ‖I.uh x‖)) +
        I.W_PB x * ‖I.uh x‖ ^ 2) Ω volume :=
    Integrable.fun_add hint_sum1 I.hint_Wuh
  have h_int_u : ∫ x in Ω, I.W_PB x * ‖I.u x‖ ^ 2 ≤ A + 2 * C + B := by
    have hmono : ∫ x in Ω, I.W_PB x * ‖I.u x‖ ^ 2 ≤
        ∫ x in Ω, ((I.W_PB x * ‖I.u0 x‖ ^ 2 + 2 * (I.W_PB x * ‖I.u0 x‖ * ‖I.uh x‖)) +
          I.W_PB x * ‖I.uh x‖ ^ 2) := by
      refine setIntegral_mono_on I.hint_Wu hint_rhs I.hΩ (fun x hx => ?_)
      rw [I.hu_decomp x hx]
      have htri : ‖I.u0 x + I.uh x‖ ≤ ‖I.u0 x‖ + ‖I.uh x‖ := norm_add_le (I.u0 x) (I.uh x)
      have hnn : 0 ≤ ‖I.u0 x + I.uh x‖ := norm_nonneg _
      have hW : 0 ≤ I.W_PB x := I.hW_nn x hx
      have hsq : ‖I.u0 x + I.uh x‖ ^ 2 ≤ (‖I.u0 x‖ + ‖I.uh x‖) ^ 2 := by nlinarith
      calc I.W_PB x * ‖I.u0 x + I.uh x‖ ^ 2
          ≤ I.W_PB x * (‖I.u0 x‖ + ‖I.uh x‖) ^ 2 := mul_le_mul_of_nonneg_left hsq hW
        _ = (I.W_PB x * ‖I.u0 x‖ ^ 2 + 2 * (I.W_PB x * ‖I.u0 x‖ * ‖I.uh x‖)) +
              I.W_PB x * ‖I.uh x‖ ^ 2 := by ring
    have hrhs : (∫ x in Ω, ((I.W_PB x * ‖I.u0 x‖ ^ 2 + 2 * (I.W_PB x * ‖I.u0 x‖ * ‖I.uh x‖)) +
        I.W_PB x * ‖I.uh x‖ ^ 2)) = (A + 2 * C) + B := by
      rw [integral_add hint_sum1 I.hint_Wuh, integral_add I.hint_Wu0 hint_2cross,
        integral_const_mul]
    linarith
  have hCS : C ^ 2 ≤ A * B := by
    refine quad_discriminant_le hA_nn hB_nn (fun t => ?_)
    have hq1 : Integrable (fun x => t ^ 2 * (I.W_PB x * ‖I.u0 x‖ ^ 2)) (volume.restrict Ω) :=
      Integrable.const_mul I.hint_Wu0 (t ^ 2)
    have hq2 : Integrable (fun x => (2 * t) * (I.W_PB x * ‖I.u0 x‖ * ‖I.uh x‖))
        (volume.restrict Ω) :=
      Integrable.const_mul I.hint_Wcross (2 * t)
    have hq12 : Integrable
        (fun x => t ^ 2 * (I.W_PB x * ‖I.u0 x‖ ^ 2) -
          (2 * t) * (I.W_PB x * ‖I.u0 x‖ * ‖I.uh x‖)) (volume.restrict Ω) :=
      Integrable.sub' hq1 hq2
    have hnn : 0 ≤ ∫ x in Ω, ((t ^ 2 * (I.W_PB x * ‖I.u0 x‖ ^ 2) -
        (2 * t) * (I.W_PB x * ‖I.u0 x‖ * ‖I.uh x‖)) + I.W_PB x * ‖I.uh x‖ ^ 2) := by
      refine setIntegral_nonneg I.hΩ (fun x hx => ?_)
      have hid : (t ^ 2 * (I.W_PB x * ‖I.u0 x‖ ^ 2) -
          (2 * t) * (I.W_PB x * ‖I.u0 x‖ * ‖I.uh x‖)) + I.W_PB x * ‖I.uh x‖ ^ 2 =
          I.W_PB x * (t * ‖I.u0 x‖ - ‖I.uh x‖) ^ 2 := by ring
      rw [hid]
      exact mul_nonneg (I.hW_nn x hx) (sq_nonneg _)
    rw [integral_add hq12 I.hint_Wuh, integral_sub hq1 hq2,
      integral_const_mul, integral_const_mul] at hnn
    linarith
  set a := ∫ x in Ω, I.gradU0NormSq x
  set g_h := ∫ x in Ω, I.gradUhNormSq x
  set c := (I.b⁻¹ - I.κ_max) * I.surfUtNormSq
  set b_eff := (I.b⁻¹ - I.κ_max)⁻¹
  set α := b_eff * I.S_eff
  have ha_nn : 0 ≤ a := setIntegral_nonneg I.hΩ I.hgradU0_nn
  have hgh_nn : 0 ≤ g_h := setIntegral_nonneg I.hΩ I.hgradUh_nn
  have hc_nn : 0 ≤ c := mul_nonneg hb_sub.le I.hsurf_nn
  have hα_nn : 0 ≤ α := mul_nonneg hbeff_pos.le I.hSeff_nn
  have hA_le : A ≤ I.Λ0_scal * a := I.h_rayleigh_u0
  have hαc : α * c = I.S_eff * I.surfUtNormSq := by
    calc α * c = ((I.b⁻¹ - I.κ_max)⁻¹ * (I.b⁻¹ - I.κ_max)) * (I.S_eff * I.surfUtNormSq) := by
          ring
      _ = 1 * (I.S_eff * I.surfUtNormSq) := by rw [inv_mul_cancel₀ hb_sub.ne']
      _ = I.S_eff * I.surfUtNormSq := one_mul _
  have hB_le : B ≤ α * c := by rw [hαc]; exact I.h_green_uh
  have hAB_le : A * B ≤ (I.Λ0_scal * a) * (α * c) :=
    mul_le_mul hA_le hB_le hB_nn (mul_nonneg I.hΛ0_nn ha_nn)
  have hC2_le : C ^ 2 ≤ (I.Λ0_scal * a) * (α * c) := hCS.trans hAB_le
  have h2C_le : 2 * C ≤ I.Λ0_scal * c + α * a := by
    have hsum_nn : 0 ≤ I.Λ0_scal * c + α * a :=
      add_nonneg (mul_nonneg I.hΛ0_nn hc_nn) (mul_nonneg hα_nn ha_nn)
    have hdiff_sq : 0 ≤ (I.Λ0_scal * c - α * a) ^ 2 := sq_nonneg _
    nlinarith
  have hac_le : a + c ≤ I.Φ_slip_dimless := by linarith [I.h_korn_slip]
  have htot_le : (I.Λ0_scal + α) * (a + c) ≤ (I.Λ0_scal + α) * I.Φ_slip_dimless :=
    mul_le_mul_of_nonneg_left hac_le (add_nonneg I.hΛ0_nn hα_nn)
  linarith

private lemma thm4a_part4 (B θ : ℝ) (_hB : 0 < B) (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) :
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
      θ ^ 6 / (8 * (Real.cos θ) ^ 8) := by
  dsimp only
  set uP := fun x : ℝ => (1 / 2 : ℝ) * (1 - x ^ 2) + B
  set w := fun x : ℝ => 2 * θ ^ 2 / (Real.cos (θ * x)) ^ 2
  set L11 := ∫ x in (-1 : ℝ)..1, uP x
  set C_oh := ∫ x in (-1 : ℝ)..1, w x
  set L12 := ∫ x in (-1 : ℝ)..1, w x * uP x
  set yθ := I1_slit θ / (θ ^ 2 * Real.tan θ)
  have hθ_pos : 0 < θ := hθ.1
  have hcosθ : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, hθ.2], hθ.2⟩
  have htanθ : 0 < Real.tan θ :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2
  have hcos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < Real.cos (θ * x) := by
    intro x hx
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> nlinarith [hθ.1, hθ.2, hx.1, hx.2]
  have htan_d : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivAt (fun y : ℝ => Real.tan (θ * y)) (θ / (Real.cos (θ * x)) ^ 2) x := by
    intro x hx
    have hlin : HasDerivAt (fun y : ℝ => θ * y) θ x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul θ
    have h1 : HasDerivAt (fun y : ℝ => Real.tan (θ * y))
        ((1 / (Real.cos (θ * x)) ^ 2) * θ) x :=
      (Real.hasDerivAt_tan (hcos x hx).ne').comp x hlin
    have heq : (1 / (Real.cos (θ * x)) ^ 2) * θ = θ / (Real.cos (θ * x)) ^ 2 := by ring
    rwa [heq] at h1
  have htan_cont : ContinuousOn (fun x : ℝ => Real.tan (θ * x)) (Set.Icc (-1 : ℝ) 1) :=
    fun x hx => (htan_d x hx).continuousAt.continuousWithinAt
  have huP_cont : ContinuousOn uP (Set.Icc (-1 : ℝ) 1) :=
    ((continuous_const.mul (continuous_const.sub (continuous_id.pow 2))).add
      continuous_const).continuousOn
  have hw_cont : ContinuousOn w (Set.Icc (-1 : ℝ) 1) := by
    refine continuousOn_const.div ?_ (fun x hx => pow_ne_zero 2 (hcos x hx).ne')
    exact ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2).continuousOn
  have hL11 : L11 = (2 / 3 : ℝ) * (1 + 3 * B) := by
    let F1 := fun x : ℝ => (1 / 2 : ℝ) * (x - (1 / 3 : ℝ) * x ^ 3) + B * x
    have hF1 : ∀ x ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt F1 (uP x) x := by
      intro x _
      have hd1 := ((hasDerivAt_id' x).fun_sub
        (((hasDerivAt_id' x).fun_pow 3).const_mul (1 / 3 : ℝ))).const_mul (1 / 2 : ℝ)
      have hd2 := (hasDerivAt_id' x).const_mul B
      have hd := hd1.fun_add hd2
      have heq : (1 / 2 : ℝ) * (1 - (1 / 3 : ℝ) * (↑(3 : ℕ) * x ^ (3 - 1) * 1)) + B * 1 =
          uP x := by
        dsimp only [uP]; norm_num; ring
      rwa [heq] at hd
    have hval := ftc_of_le (by norm_num : (-1 : ℝ) ≤ 1) hF1 huP_cont
    dsimp only [L11]
    rw [hval]
    dsimp only [F1]
    ring
  have hCoh : C_oh = 4 * θ * Real.tan θ := by
    let F2 := fun x : ℝ => 2 * θ * Real.tan (θ * x)
    have hF2 : ∀ x ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt F2 (w x) x := by
      intro x hx
      have hd := (htan_d x hx).const_mul (2 * θ)
      have heq : 2 * θ * (θ / (Real.cos (θ * x)) ^ 2) = w x := by
        dsimp only [w]; ring
      rwa [heq] at hd
    have hval := ftc_of_le (by norm_num : (-1 : ℝ) ≤ 1) hF2 hw_cont
    dsimp only [C_oh]
    rw [hval]
    dsimp only [F2]
    rw [mul_one, mul_neg_one, Real.tan_neg]
    ring
  have hL12 : L12 = 4 * θ * Real.tan θ * (B + yθ) := by
    let F3 := fun x : ℝ => ((1 - x ^ 2) * θ + 2 * B * θ) * Real.tan (θ * x)
    let g_tan := fun x : ℝ => 2 * θ * x * Real.tan (θ * x)
    have hF3 : ∀ x ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt F3 (w x * uP x - g_tan x) x := by
      intro x hx
      have hp1 : HasDerivAt (fun y : ℝ => ((1 : ℝ) - y ^ 2) * θ + 2 * B * θ)
          ((0 - ↑(2 : ℕ) * x ^ (2 - 1) * 1) * θ) x :=
        (((hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id' x).fun_pow 2)).mul_const θ).add_const
          (2 * B * θ)
      have hd := hp1.fun_mul (htan_d x hx)
      have heq : ((0 - ↑(2 : ℕ) * x ^ (2 - 1) * 1) * θ) * Real.tan (θ * x) +
          ((1 - x ^ 2) * θ + 2 * B * θ) * (θ / (Real.cos (θ * x)) ^ 2) =
          w x * uP x - g_tan x := by
        dsimp only [w, uP, g_tan]; norm_num; ring
      rwa [heq] at hd
    have hwuP_cont : ContinuousOn (fun x => w x * uP x) (Set.Icc (-1 : ℝ) 1) :=
      hw_cont.mul huP_cont
    have hgtan_cont : ContinuousOn g_tan (Set.Icc (-1 : ℝ) 1) :=
      (continuousOn_const.mul continuousOn_id).mul htan_cont
    have hdiff_int := ftc_of_le (by norm_num : (-1 : ℝ) ≤ 1) hF3 (hwuP_cont.sub hgtan_cont)
    have hwuP_ii : IntervalIntegrable (fun x => w x * uP x) volume (-1) 1 :=
      ContinuousOn.intervalIntegrable_of_Icc (by norm_num) hwuP_cont
    have hgtan_ii : IntervalIntegrable g_tan volume (-1) 1 :=
      ContinuousOn.intervalIntegrable_of_Icc (by norm_num) hgtan_cont
    rw [intervalIntegral.integral_sub hwuP_ii hgtan_ii] at hdiff_int
    have hF3_val : F3 1 - F3 (-1) = 4 * θ * Real.tan θ * B := by
      dsimp only [F3]
      rw [mul_one, mul_neg_one, Real.tan_neg]
      ring
    have hgtan_split : (∫ x in (-1 : ℝ)..1, g_tan x) = 4 * (θ⁻¹ * I1_slit θ) := by
      have hsub_l : Set.Icc (-1 : ℝ) 0 ⊆ Set.Icc (-1 : ℝ) 1 :=
        fun x hx => ⟨hx.1, hx.2.trans (by norm_num)⟩
      have hsub_r : Set.Icc (0 : ℝ) 1 ⊆ Set.Icc (-1 : ℝ) 1 :=
        fun x hx => ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans hx.1, hx.2⟩
      have hii_l : IntervalIntegrable g_tan volume (-1) 0 :=
        ContinuousOn.intervalIntegrable_of_Icc (by norm_num) (hgtan_cont.mono hsub_l)
      have hii_r : IntervalIntegrable g_tan volume 0 1 :=
        ContinuousOn.intervalIntegrable_of_Icc (by norm_num) (hgtan_cont.mono hsub_r)
      have hadj := intervalIntegral.integral_add_adjacent_intervals hii_l hii_r
      have hsym : (∫ x in (-1 : ℝ)..0, g_tan x) = ∫ x in (0 : ℝ)..1, g_tan x := by
        have hneg := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) g_tan
        rw [neg_zero] at hneg
        have heven : (fun x : ℝ => g_tan (-x)) = g_tan := by
          ext x; dsimp only [g_tan]; rw [mul_neg θ x, Real.tan_neg]; ring
        rw [heven] at hneg
        exact hneg.symm
      have hr_val : (∫ x in (0 : ℝ)..1, g_tan x) = 2 * (θ⁻¹ * I1_slit θ) := by
        have hrew : g_tan = fun x : ℝ => 2 * ((θ * x) * Real.tan (θ * x)) := by
          ext x; dsimp only [g_tan]; ring
        rw [hrew, intervalIntegral.integral_const_mul]
        have hcomp := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
          (fun t : ℝ => t * Real.tan t) hθ.1.ne'
        simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
        rw [hcomp]
        rfl
      rw [← hadj, hsym, hr_val]
      ring
    have hyθ_term : 4 * (θ⁻¹ * I1_slit θ) = 4 * θ * Real.tan θ * yθ := by
      dsimp only [yθ]
      calc 4 * (θ⁻¹ * I1_slit θ) = (4 * I1_slit θ) / θ := by ring
        _ = ((θ * Real.tan θ) * (4 * I1_slit θ)) / ((θ * Real.tan θ) * θ) :=
            (mul_div_mul_left _ _ (mul_ne_zero hθ.1.ne' htanθ.ne')).symm
        _ = 4 * θ * Real.tan θ * (I1_slit θ / (θ ^ 2 * Real.tan θ)) := by ring
    dsimp only [L12]
    linarith [hdiff_int, hF3_val, hgtan_split, hyθ_term]
  have hxtan_cont : ContinuousOn (fun x : ℝ => x * Real.tan x) (Set.Icc 0 θ) := by
    refine continuousOn_id.mul ?_
    intro x hx
    have hcx : 0 < Real.cos x :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], lt_of_le_of_lt hx.2 hθ.2⟩
    exact (Real.hasDerivAt_tan hcx.ne').continuousAt.continuousWithinAt
  have hyθ_pos : 0 < yθ := by
    have hI1_pos : 0 < I1_slit θ := by
      dsimp only [I1_slit]
      refine intervalIntegral.integral_pos hθ.1 hxtan_cont (fun x hx => ?_)
        ⟨θ, ⟨hθ.1.le, le_rfl⟩, mul_pos hθ.1 htanθ⟩
      have htx : 0 < Real.tan x :=
        Real.tan_pos_of_pos_of_lt_pi_div_two hx.1 (lt_of_le_of_lt hx.2 hθ.2)
      exact mul_nonneg hx.1.le htx.le
    exact div_pos hI1_pos (mul_pos (sq_pos_of_pos hθ.1) htanθ)
  have hyθ_lt : yθ < 1 / 2 := by
    have hdom_θ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [hθ.1, hθ.2], hθ.2⟩
    have hI1_lt : I1_slit θ < ∫ x in (0 : ℝ)..θ, x * Real.tan θ := by
      dsimp only [I1_slit]
      refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hθ.1
        hxtan_cont (continuousOn_id.mul continuousOn_const) (fun x hx => ?_) ?_
      · have hdom_x : x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [hx.1, Real.pi_pos], lt_of_le_of_lt hx.2 hθ.2⟩
        have htle : Real.tan x ≤ Real.tan θ :=
          Real.strictMonoOn_tan.monotoneOn hdom_x hdom_θ hx.2
        exact mul_le_mul_of_nonneg_left htle hx.1.le
      · refine ⟨θ / 2, ⟨by linarith [hθ.1], by linarith [hθ.1]⟩, ?_⟩
        have hdom_half : θ / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [hθ.1, hθ.2], by linarith [hθ.1, hθ.2]⟩
        have htlt : Real.tan (θ / 2) < Real.tan θ :=
          Real.strictMonoOn_tan hdom_half hdom_θ (by linarith [hθ.1])
        exact mul_lt_mul_of_pos_left htlt (by linarith [hθ.1])
    have hrhs_int : (∫ x in (0 : ℝ)..θ, x * Real.tan θ) = (1 / 2 : ℝ) * θ ^ 2 * Real.tan θ := by
      let F4 := fun x : ℝ => (1 / 2 : ℝ) * x ^ 2 * Real.tan θ
      have hF4 : ∀ x ∈ Set.Icc 0 θ, HasDerivAt F4 (x * Real.tan θ) x := by
        intro x _
        have hd := (((hasDerivAt_id' x).fun_pow 2).const_mul (1 / 2 : ℝ)).mul_const (Real.tan θ)
        have heq : ((1 / 2 : ℝ) * (↑(2 : ℕ) * x ^ (2 - 1) * 1)) * Real.tan θ =
            x * Real.tan θ := by
          have h1 : (1 / 2 : ℝ) * (↑(2 : ℕ) * x ^ (2 - 1) * 1) = x := by norm_num; ring
          rw [h1]
        rwa [heq] at hd
      rw [ftc_of_le hθ.1.le hF4 (continuousOn_id.mul continuousOn_const)]
      dsimp only [F4]
      ring
    rw [hrhs_int] at hI1_lt
    dsimp only [yθ]
    rw [div_lt_iff₀ (mul_pos (sq_pos_of_pos hθ.1) htanθ)]
    linarith
  have hconv :
      (∫ x in (-1 : ℝ)..1, (2 * θ * (Real.tan (θ * x) - x * Real.tan θ)) ^ 2) / C_oh ≤
        θ ^ 6 / (8 * (Real.cos θ) ^ 8) := by
    let g := fun x : ℝ => Real.tan (θ * x) - x * Real.tan θ
    let g' := fun x : ℝ => θ / (Real.cos (θ * x)) ^ 2 - Real.tan θ
    let g'' := fun x : ℝ => 2 * θ ^ 2 * Real.tan (θ * x) / (Real.cos (θ * x)) ^ 2
    have htan_ub : ∀ t ∈ Set.Icc 0 θ, Real.tan t ≤ t / (Real.cos θ) ^ 2 := by
      intro t ht
      have hsec_d : ∀ u ∈ Set.Icc 0 t, HasDerivAt Real.tan (1 / (Real.cos u) ^ 2) u := by
        intro u hu
        have hcu : 0 < Real.cos u :=
          Real.cos_pos_of_mem_Ioo
            ⟨by linarith [hu.1, Real.pi_pos], lt_of_le_of_lt (hu.2.trans ht.2) hθ.2⟩
        exact Real.hasDerivAt_tan hcu.ne'
      have hsec_c : ContinuousOn (fun u : ℝ => 1 / (Real.cos u) ^ 2) (Set.Icc 0 t) := by
        refine continuousOn_const.div ((Real.continuous_cos.pow 2).continuousOn) (fun u hu => ?_)
        have hcu : 0 < Real.cos u :=
          Real.cos_pos_of_mem_Ioo
            ⟨by linarith [hu.1, Real.pi_pos], lt_of_le_of_lt (hu.2.trans ht.2) hθ.2⟩
        exact pow_ne_zero 2 hcu.ne'
      have hftc := ftc_of_le ht.1 hsec_d hsec_c
      rw [Real.tan_zero, sub_zero] at hftc
      have hmono : (∫ u in (0 : ℝ)..t, 1 / (Real.cos u) ^ 2) ≤
          ∫ _ in (0 : ℝ)..t, 1 / (Real.cos θ) ^ 2 := by
        refine intervalIntegral.integral_mono_on ht.1
          (ContinuousOn.intervalIntegrable_of_Icc ht.1 hsec_c)
          intervalIntegrable_const (fun u hu => ?_)
        have hcu : 0 < Real.cos u :=
          Real.cos_pos_of_mem_Ioo
            ⟨by linarith [hu.1, Real.pi_pos], lt_of_le_of_lt (hu.2.trans ht.2) hθ.2⟩
        have hcle : Real.cos θ ≤ Real.cos u :=
          Real.cos_le_cos_of_nonneg_of_le_pi hu.1 (by linarith [hθ.2, Real.pi_pos])
            (hu.2.trans ht.2)
        rw [div_le_div_iff₀ (sq_pos_of_pos hcu) (sq_pos_of_pos hcosθ)]
        nlinarith
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
      linarith [hftc, hmono, (show t * (1 / (Real.cos θ) ^ 2) = t / (Real.cos θ) ^ 2 by ring)]
    have hg_d : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' x) x := by
      intro x hx
      have hx' : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
      have hd := (htan_d x hx').fun_sub ((hasDerivAt_id' x).mul_const (Real.tan θ))
      have heq : θ / (Real.cos (θ * x)) ^ 2 - 1 * Real.tan θ = g' x := by
        dsimp only [g']; ring
      rwa [heq] at hd
    have hg'_d : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g' (g'' x) x := by
      intro x hx
      have hx' : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
      have hlin : HasDerivAt (fun y : ℝ => θ * y) θ x := by
        simpa only [mul_one] using (hasDerivAt_id' x).const_mul θ
      have hcos_d : HasDerivAt (fun y : ℝ => Real.cos (θ * y)) (-Real.sin (θ * x) * θ) x :=
        (Real.hasDerivAt_cos (θ * x)).comp x hlin
      have hcos2_d := hcos_d.fun_pow 2
      have hd := ((hasDerivAt_const x θ).fun_div hcos2_d
        (pow_ne_zero 2 (hcos x hx').ne')).sub_const (Real.tan θ)
      have hderiv_eq :
          (0 * (Real.cos (θ * x)) ^ 2 -
            θ * (↑(2 : ℕ) * (Real.cos (θ * x)) ^ (2 - 1) * (-Real.sin (θ * x) * θ))) /
            ((Real.cos (θ * x)) ^ 2) ^ 2 = g'' x := by
        dsimp only [g'']
        rw [Real.tan_eq_sin_div_cos]
        apply div_eq_div_of_mul_eq (pow_ne_zero 2 (pow_ne_zero 2 (hcos x hx').ne'))
          (pow_ne_zero 2 (hcos x hx').ne')
        have hsc : (2 * θ ^ 2 * (Real.sin (θ * x) / Real.cos (θ * x))) *
            ((Real.cos (θ * x)) ^ 2) ^ 2 =
            2 * θ ^ 2 * Real.sin (θ * x) * (Real.cos (θ * x)) ^ 3 := by
          calc (2 * θ ^ 2 * (Real.sin (θ * x) / Real.cos (θ * x))) *
                ((Real.cos (θ * x)) ^ 2) ^ 2
              = ((Real.sin (θ * x) / Real.cos (θ * x)) * Real.cos (θ * x)) *
                (2 * θ ^ 2 * (Real.cos (θ * x)) ^ 3) := by ring
            _ = Real.sin (θ * x) * (2 * θ ^ 2 * (Real.cos (θ * x)) ^ 3) := by
                rw [div_mul_cancel₀ _ (hcos x hx').ne']
            _ = 2 * θ ^ 2 * Real.sin (θ * x) * (Real.cos (θ * x)) ^ 3 := by ring
        rw [hsc]
        norm_num
        ring
      rwa [hderiv_eq] at hd
    have hg''_bounds : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        0 ≤ g'' x ∧ g'' x ≤ 2 * θ ^ 3 / (Real.cos θ) ^ 4 := by
      intro x hx
      have hx' : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
      have hθx : θ * x ∈ Set.Icc 0 θ :=
        ⟨mul_nonneg hθ.1.le hx.1, by nlinarith [hθ.1, hx.2]⟩
      have htan_nn : 0 ≤ Real.tan (θ * x) := by
        rcases eq_or_lt_of_le hθx.1 with h0 | hpos
        · rw [← h0, Real.tan_zero]
        · exact (Real.tan_pos_of_pos_of_lt_pi_div_two hpos (lt_of_le_of_lt hθx.2 hθ.2)).le
      have hnn : 0 ≤ g'' x := by
        dsimp only [g'']
        exact div_nonneg (mul_nonneg (by positivity) htan_nn) (sq_nonneg _)
      have htub : Real.tan (θ * x) ≤ θ / (Real.cos θ) ^ 2 := by
        have h1 := htan_ub (θ * x) hθx
        have h2 : (θ * x) / (Real.cos θ) ^ 2 ≤ θ / (Real.cos θ) ^ 2 :=
          div_le_div_of_nonneg_right (by nlinarith [hθ.1, hx.2]) (sq_nonneg _)
        exact h1.trans h2
      have hcle : Real.cos θ ≤ Real.cos (θ * x) :=
        Real.cos_le_cos_of_nonneg_of_le_pi hθx.1 (by linarith [hθ.2, Real.pi_pos]) hθx.2
      have hsec_ub : 1 / (Real.cos (θ * x)) ^ 2 ≤ 1 / (Real.cos θ) ^ 2 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos (hcos x hx')) (sq_pos_of_pos hcosθ)]
        nlinarith [hcosθ, hcle]
      have hub : g'' x ≤ 2 * θ ^ 3 / (Real.cos θ) ^ 4 := by
        have hprod : Real.tan (θ * x) * (1 / (Real.cos (θ * x)) ^ 2) ≤
            (θ / (Real.cos θ) ^ 2) * (1 / (Real.cos θ) ^ 2) :=
          mul_le_mul htub hsec_ub (by positivity) (by positivity)
        have hmul := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 2 * θ ^ 2)
        have hlhs : 2 * θ ^ 2 * (Real.tan (θ * x) * (1 / (Real.cos (θ * x)) ^ 2)) = g'' x := by
          dsimp only [g'']; ring
        have hrhs : 2 * θ ^ 2 * ((θ / (Real.cos θ) ^ 2) * (1 / (Real.cos θ) ^ 2)) =
            2 * θ ^ 3 / (Real.cos θ) ^ 4 := by
          calc 2 * θ ^ 2 * ((θ / (Real.cos θ) ^ 2) * (1 / (Real.cos θ) ^ 2))
              = (2 * θ ^ 3) / ((Real.cos θ) ^ 2 * (Real.cos θ) ^ 2) := by
                rw [div_mul_div_comm, mul_div_assoc']; ring
            _ = 2 * θ ^ 3 / (Real.cos θ) ^ 4 := by
                rw [← pow_add]
        rwa [hlhs, hrhs] at hmul
      exact ⟨hnn, hub⟩
    have hg_nonpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, g x ≤ 0 := by
      have hg0 : -g 0 = 0 := by dsimp only [g]; rw [mul_zero, Real.tan_zero]; ring
      have hg1 : -g 1 = 0 := by dsimp only [g]; rw [mul_one]; ring
      have hneg := nonneg_of_second_deriv_nonpos (a := 0) (b := 1)
        (φ := fun x => -g x) (φ' := fun x => -g' x) (φ'' := fun x => -g'' x)
        (fun x hx => (hg_d x hx).fun_neg)
        (fun x hx => (hg'_d x hx).fun_neg)
        (fun x hx => by linarith [(hg''_bounds x hx).1])
        (by linarith)
        (by linarith)
      intro x hx
      linarith [hneg x hx]
    set K := θ ^ 3 / (Real.cos θ) ^ 4
    have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
    have hg_lb : ∀ x ∈ Set.Icc (0 : ℝ) 1, -(1 / 4 : ℝ) * K ≤ g x := by
      let Q := fun x : ℝ => K * (x - x ^ 2)
      let Q' := fun x : ℝ => K * (1 - 2 * x)
      let Q'' := fun _ : ℝ => -2 * K
      have hQ_d : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Q (Q' x) x := by
        intro x _
        have hd := ((hasDerivAt_id' x).fun_sub ((hasDerivAt_id' x).fun_pow 2)).const_mul K
        have heq : K * (1 - ↑(2 : ℕ) * x ^ (2 - 1) * 1) = Q' x := by
          dsimp only [Q']; norm_num
        rwa [heq] at hd
      have hQ'_d : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Q' (Q'' x) x := by
        intro x _
        have hd := ((hasDerivAt_const x (1 : ℝ)).fun_sub
          ((hasDerivAt_id' x).const_mul 2)).const_mul K
        have heq : K * (0 - 2 * 1) = Q'' x := by
          dsimp only [Q'']; ring
        rwa [heq] at hd
      have hgQ0 : g 0 + Q 0 = 0 := by dsimp only [g, Q]; rw [mul_zero, Real.tan_zero]; ring
      have hgQ1 : g 1 + Q 1 = 0 := by dsimp only [g, Q]; rw [mul_one]; ring
      have hpos := nonneg_of_second_deriv_nonpos (a := 0) (b := 1)
        (φ := fun x => g x + Q x) (φ' := fun x => g' x + Q' x) (φ'' := fun x => g'' x + Q'' x)
        (fun x hx => (hg_d x hx).fun_add (hQ_d x hx))
        (fun x hx => (hg'_d x hx).fun_add (hQ'_d x hx))
        (fun x hx => by
          have h2K : 2 * θ ^ 3 / (Real.cos θ) ^ 4 = 2 * K := by dsimp only [K]; ring
          dsimp only [Q'']
          linarith [(hg''_bounds x hx).2, h2K])
        (by linarith)
        (by linarith)
      intro x hx
      have hQx : Q x ≤ (1 / 4 : ℝ) * K := by
        dsimp only [Q]
        have h1 : x - x ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
        nlinarith
      linarith [hpos x hx, hQx]
    have hg_abs_01 : ∀ x ∈ Set.Icc (0 : ℝ) 1, |g x| ≤ (1 / 4 : ℝ) * K := by
      intro x hx
      rw [abs_le]
      exact ⟨by linarith [hg_lb x hx], by linarith [hg_nonpos x hx, hK_nn]⟩
    have hg_abs : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |g x| ≤ (1 / 4 : ℝ) * K := by
      intro x hx
      rcases le_or_gt 0 x with hx0 | hx0
      · exact hg_abs_01 x ⟨hx0, hx.2⟩
      · have hnx : -x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hx.1]⟩
        have hodd : g (-x) = -g x := by
          dsimp only [g]
          rw [mul_neg θ x, Real.tan_neg]
          ring
        have h1 := hg_abs_01 (-x) hnx
        rwa [hodd, abs_neg] at h1
    have hpoint_sq : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        (2 * θ * g x) ^ 2 ≤ (1 / 4 : ℝ) * (θ ^ 8 / (Real.cos θ) ^ 8) := by
      intro x hx
      have habs := abs_le.mp (hg_abs x hx)
      have hgsq : (g x) ^ 2 ≤ ((1 / 4 : ℝ) * K) ^ 2 := by
        nlinarith [habs.1, habs.2, hK_nn]
      have hmul : 4 * θ ^ 2 * (g x) ^ 2 ≤ 4 * θ ^ 2 * ((1 / 4 : ℝ) * K) ^ 2 :=
        mul_le_mul_of_nonneg_left hgsq (by positivity)
      have hlhs : (2 * θ * g x) ^ 2 = 4 * θ ^ 2 * (g x) ^ 2 := by ring
      have hrhs : 4 * θ ^ 2 * ((1 / 4 : ℝ) * K) ^ 2 =
          (1 / 4 : ℝ) * (θ ^ 8 / (Real.cos θ) ^ 8) := by
        dsimp only [K]
        rw [mul_pow, div_pow (θ ^ 3) ((Real.cos θ) ^ 4) 2,
          ← pow_mul θ 3 2, ← pow_mul (Real.cos θ) 4 2]
        ring
      linarith
    have hg_cont : ContinuousOn (fun x : ℝ => (2 * θ * g x) ^ 2) (Set.Icc (-1 : ℝ) 1) :=
      (continuousOn_const.mul (htan_cont.sub (continuousOn_id.mul continuousOn_const))).pow 2
    have hint_le : (∫ x in (-1 : ℝ)..1, (2 * θ * g x) ^ 2) ≤
        (1 / 2 : ℝ) * (θ ^ 8 / (Real.cos θ) ^ 8) := by
      have hm := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
        (ContinuousOn.intervalIntegrable_of_Icc (by norm_num) hg_cont)
        (intervalIntegrable_const (μ := volume)) hpoint_sq
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      linarith
    have hCoh_lb : 4 * θ ^ 2 ≤ C_oh := by
      rw [hCoh]
      have hlt := Real.lt_tan hθ.1 hθ.2
      nlinarith [hθ.1, hlt]
    have hCoh_pos : 0 < C_oh := by linarith [sq_pos_of_pos hθ.1, hCoh_lb]
    calc (∫ x in (-1 : ℝ)..1, (2 * θ * g x) ^ 2) / C_oh
        ≤ ((1 / 2 : ℝ) * (θ ^ 8 / (Real.cos θ) ^ 8)) / C_oh := by
          rw [div_le_div_iff₀ hCoh_pos hCoh_pos]
          nlinarith [hint_le, hCoh_pos]
      _ ≤ ((1 / 2 : ℝ) * (θ ^ 8 / (Real.cos θ) ^ 8)) / (4 * θ ^ 2) := by
          rw [div_le_div_iff₀ hCoh_pos (by positivity)]
          exact mul_le_mul_of_nonneg_left hCoh_lb (by positivity)
      _ = θ ^ 6 / (8 * (Real.cos θ) ^ 8) := by
          apply div_eq_div_of_mul_eq (by positivity) (by positivity)
          calc ((1 / 2 : ℝ) * (θ ^ 8 / (Real.cos θ) ^ 8)) * (8 * (Real.cos θ) ^ 8)
              = 4 * θ ^ 8 * (((Real.cos θ) ^ 8)⁻¹ * (Real.cos θ) ^ 8) := by ring
            _ = 4 * θ ^ 8 * 1 := by rw [inv_mul_cancel₀ (pow_ne_zero 8 hcosθ.ne')]
            _ = θ ^ 6 * (4 * θ ^ 2) := by ring
  exact ⟨hL11, hCoh, hL12, hyθ_pos, hyθ_lt, hconv⟩

private lemma thm4a_part5 (p : ℝ) (hp : 0 < p) (ε : ℝ) (hε : 0 < ε) :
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
        |β_EK_lb / (p * B * θ * Real.tan θ) - 1| < ε := by
  refine ⟨max 1 (4 / ε), min (1 / 2) (ε / (64 * p)),
    lt_max_of_lt_left zero_lt_one,
    lt_min (by norm_num) (by positivity),
    lt_of_le_of_lt (min_le_left _ _) (by linarith [Real.two_le_pi]), ?_⟩
  intro B θ hB hθ
  dsimp only
  have hB1 : 1 ≤ B := le_trans (le_max_left 1 (4 / ε)) hB
  have hBε : 4 / ε ≤ B := le_trans (le_max_right 1 (4 / ε)) hB
  have hB_pos : 0 < B := by linarith
  have hθ_pos : 0 < θ := hθ.1
  have hθ_half : θ < 1 / 2 := lt_of_lt_of_le hθ.2 (min_le_left _ _)
  have hθ_p : θ < ε / (64 * p) := lt_of_lt_of_le hθ.2 (min_le_right _ _)
  have hθ_pi : θ < Real.pi / 2 := by linarith [Real.two_le_pi]
  have htan_pos : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ_pos hθ_pi
  obtain ⟨_, hCoh_int, _, hyθ_pos, hyθ_lt, hconv_int⟩ :=
    thm4a_part4 B θ hB_pos ⟨hθ_pos, hθ_pi⟩
  rw [hCoh_int] at hconv_int
  set yθ := I1_slit θ / (θ ^ 2 * Real.tan θ)
  set L11 := (2 / 3 : ℝ) * (1 + 3 * B)
  set C_oh := 4 * θ * Real.tan θ
  set L12 := 4 * θ * Real.tan θ * (B + yθ)
  set Δ_conv := ∫ x in (-1 : ℝ)..1, (2 * θ * (Real.tan (θ * x) - x * Real.tan θ)) ^ 2
  set β_migr := (p / 2) * (L12 ^ 2 / L11) / C_oh
  set β_EK_lb := ((p / 2) * (L12 ^ 2 / L11)) / (C_oh + (p / 2) * Δ_conv)
  have hL11_pos : 0 < L11 := by dsimp only [L11]; linarith
  have hCoh_pos : 0 < C_oh := by dsimp only [C_oh]; positivity
  set R₁ := β_migr / (p * B * θ * Real.tan θ)
  have hR₁_eq : R₁ = (3 * (B + yθ) ^ 2) / (B * (1 + 3 * B)) := by
    dsimp only [R₁, β_migr, L12, L11, C_oh]
    rw [mul_div_assoc', div_div, div_div]
    apply div_eq_div_of_mul_eq (by positivity) (by positivity)
    ring
  have hR₁_sub : R₁ - 1 = ((6 * yθ - 1) * B + 3 * yθ ^ 2) / (B * (1 + 3 * B)) := by
    rw [hR₁_eq, div_sub_one (by positivity)]
    apply div_eq_div_of_mul_eq (by positivity) (by positivity)
    ring
  have hR₁_bound : |R₁ - 1| < ε / 2 := by
    rw [hR₁_sub, abs_div, abs_of_pos (by positivity : 0 < B * (1 + 3 * B))]
    have hnum : |(6 * yθ - 1) * B + 3 * yθ ^ 2| ≤ 3 * B := by
      rw [abs_le]
      constructor <;> nlinarith [hyθ_pos, hyθ_lt, hB1, hB_pos]
    have hden : 3 * B ^ 2 ≤ B * (1 + 3 * B) := by nlinarith [hB1]
    have hle1 : |(6 * yθ - 1) * B + 3 * yθ ^ 2| / (B * (1 + 3 * B)) ≤
        (3 * B) / (3 * B ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc |(6 * yθ - 1) * B + 3 * yθ ^ 2| * (3 * B ^ 2)
          ≤ (3 * B) * (3 * B ^ 2) := mul_le_mul_of_nonneg_right hnum (by positivity)
        _ ≤ (3 * B) * (B * (1 + 3 * B)) := mul_le_mul_of_nonneg_left hden (by positivity)
    have hsimp : (3 * B) / (3 * B ^ 2) = 1 / B := by
      apply div_eq_div_of_mul_eq (by positivity) hB_pos.ne'
      ring
    have h1B : 1 / B ≤ ε / 4 := by
      rw [div_le_div_iff₀ hB_pos (by norm_num)]
      have h4 : 4 ≤ B * ε := (div_le_iff₀ hε).mp hBε
      linarith
    linarith [hle1, hsimp, h1B]
  have hΔ_nn : 0 ≤ Δ_conv :=
    intervalIntegral.integral_nonneg (by norm_num : (-1 : ℝ) ≤ 1) (fun _ _ => sq_nonneg _)
  set δ := (p / 2) * (Δ_conv / C_oh)
  have hδ_nn : 0 ≤ δ := by dsimp only [δ]; positivity
  have hcos_lb : (1 / 2 : ℝ) ≤ Real.cos θ := by
    have hθ2 : θ ^ 2 ≤ 1 / 4 := by nlinarith [hθ_pos, hθ_half]
    linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
  have hcos8 : (1 / 32 : ℝ) ≤ 8 * (Real.cos θ) ^ 8 := by
    have hp8 : (1 / 2 : ℝ) ^ 8 ≤ (Real.cos θ) ^ 8 :=
      pow_le_pow_left₀ (by norm_num) hcos_lb 8
    linarith
  have hθ6 : θ ^ 6 ≤ θ := by
    have hθ2 : θ ^ 2 ≤ 1 := by nlinarith [hθ_pos, hθ_half]
    have hθ4 : θ ^ 4 ≤ 1 := by nlinarith [sq_nonneg (θ ^ 2), hθ2]
    nlinarith [hθ_pos, hθ_half, hθ2, hθ4]
  have hconv_32 : Δ_conv / C_oh ≤ 32 * θ := by
    refine hconv_int.trans ?_
    rw [div_le_iff₀ (by linarith : 0 < 8 * (Real.cos θ) ^ 8)]
    nlinarith [hθ_pos, hcos8, hθ6]
  have hδ_lt : δ < ε / 4 := by
    have h1 : δ ≤ 16 * p * θ := by
      dsimp only [δ]
      nlinarith [hp, hconv_32]
    have h2 : 16 * p * θ < ε / 4 := by
      have h3 : θ * (64 * p) < ε := (lt_div_iff₀ (by positivity)).mp hθ_p
      linarith
    exact lt_of_le_of_lt h1 h2
  set R₂ := β_EK_lb / (p * B * θ * Real.tan θ)
  have hR₂_eq : R₂ = R₁ / (1 + δ) := by
    dsimp only [R₂, R₁, β_EK_lb, β_migr]
    have hden_eq : C_oh + (p / 2) * Δ_conv = C_oh * (1 + δ) := by
      dsimp only [δ]
      calc C_oh + (p / 2) * Δ_conv
          = C_oh + (p / 2) * ((Δ_conv / C_oh) * C_oh) := by
            rw [div_mul_cancel₀ Δ_conv hCoh_pos.ne']
        _ = C_oh * (1 + (p / 2) * (Δ_conv / C_oh)) := by ring
    rw [hden_eq, div_div, div_div, div_div]
    have hden_mul : (C_oh * (1 + δ)) * (p * B * θ * Real.tan θ) =
        C_oh * (p * B * θ * Real.tan θ * (1 + δ)) := by ring
    rw [hden_mul]
  have hR₂_bound : |R₂ - 1| < ε := by
    have hsub : R₂ - 1 = ((R₁ - 1) - δ) / (1 + δ) := by
      rw [hR₂_eq, div_sub_one (by linarith)]
      ring
    rw [hsub, abs_div, abs_of_pos (by linarith : 0 < 1 + δ)]
    have hdiv_le : |(R₁ - 1) - δ| / (1 + δ) ≤ |(R₁ - 1) - δ| := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [abs_nonneg ((R₁ - 1) - δ), hδ_nn]
    have htri : |(R₁ - 1) - δ| ≤ |R₁ - 1| + |δ| := abs_sub (R₁ - 1) δ
    rw [abs_of_nonneg hδ_nn] at htri
    linarith [hdiv_le, htri, hR₁_bound, hδ_lt]
  exact ⟨by linarith [hR₁_bound, hε], hR₂_bound⟩

/-! ## Private Lemmas for Theorem 4(b) -/

private lemma bikermanDensity_bounds {c_max : ℝ} (hc_max : 0 < c_max) (y : ℝ) :
    0 ≤ bikermanDensity c_max⁻¹ y ∧ bikermanDensity c_max⁻¹ y ≤ c_max := by
  unfold bikermanDensity
  have hden : 0 < 1 + c_max⁻¹ * Real.exp y := by positivity
  refine ⟨div_nonneg (Real.exp_pos y).le hden.le, ?_⟩
  rw [div_le_iff₀ hden]
  have hcancel : c_max * (c_max⁻¹ * Real.exp y) = Real.exp y := by
    rw [← mul_assoc, mul_inv_cancel₀ hc_max.ne', one_mul]
  linarith

private lemma thm4b_part1 {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (c_max lam1_stokes lam1_dir : ℝ) (hΩ : MeasurableSet Ω)
    (hc_max : 0 < c_max) (hlam_dir : 0 < lam1_dir) (hlam_le : lam1_dir ≤ lam1_stokes)
    (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradUNormSq : EuclideanSpace ℝ (Fin d) → ℝ)
    (hint_u : IntegrableOn (fun x => ‖u x‖ ^ 2) Ω volume)
    (hint_bik : IntegrableOn (fun x => bikermanDensity c_max⁻¹ (v x) * ‖u x‖ ^ 2) Ω volume)
    (_hint_grad : IntegrableOn gradUNormSq Ω volume)
    (_hgrad_nn : ∀ x ∈ Ω, 0 ≤ gradUNormSq x)
    (hpoinc : ∫ x in Ω, ‖u x‖ ^ 2 ≤ lam1_stokes⁻¹ * ∫ x in Ω, gradUNormSq x) :
    ∫ x in Ω, bikermanDensity c_max⁻¹ (v x) * ‖u x‖ ^ 2 ≤
      (c_max / lam1_stokes) * ∫ x in Ω, gradUNormSq x ∧
    c_max / lam1_stokes ≤ c_max / lam1_dir := by
  have hint_cu : IntegrableOn (fun x => c_max * ‖u x‖ ^ 2) Ω volume :=
    Integrable.const_mul hint_u c_max
  have hmono : ∫ x in Ω, bikermanDensity c_max⁻¹ (v x) * ‖u x‖ ^ 2 ≤
      ∫ x in Ω, c_max * ‖u x‖ ^ 2 :=
    setIntegral_mono_on hint_bik hint_cu hΩ (fun x _ =>
      mul_le_mul_of_nonneg_right (bikermanDensity_bounds hc_max (v x)).2 (sq_nonneg _))
  rw [integral_const_mul] at hmono
  have h1 : ∫ x in Ω, bikermanDensity c_max⁻¹ (v x) * ‖u x‖ ^ 2 ≤
      (c_max / lam1_stokes) * ∫ x in Ω, gradUNormSq x := by
    calc ∫ x in Ω, bikermanDensity c_max⁻¹ (v x) * ‖u x‖ ^ 2
        ≤ c_max * ∫ x in Ω, ‖u x‖ ^ 2 := hmono
      _ ≤ c_max * (lam1_stokes⁻¹ * ∫ x in Ω, gradUNormSq x) :=
          mul_le_mul_of_nonneg_left hpoinc hc_max.le
      _ = (c_max / lam1_stokes) * ∫ x in Ω, gradUNormSq x := by
          rw [div_eq_mul_inv, mul_assoc]
  have hlam_stokes : 0 < lam1_stokes := lt_of_lt_of_le hlam_dir hlam_le
  have h2 : c_max / lam1_stokes ≤ c_max / lam1_dir := by
    rw [div_le_div_iff₀ hlam_stokes hlam_dir]
    nlinarith
  exact ⟨h1, h2⟩

private lemma thm4b_part2 (v α_s θ : ℝ) (hα : 0 ≤ α_s) (hθ : 0 ≤ θ)
    (hsub : α_s * Real.exp v ≤ θ) :
    Real.exp (v - Real.log (1 + θ)) ≤ bikermanDensity α_s v := by
  unfold bikermanDensity
  have h1θ : 0 < 1 + θ := by linarith
  have hden : 0 < 1 + α_s * Real.exp v := by positivity
  rw [Real.exp_sub, Real.exp_log h1θ, div_le_div_iff₀ h1θ hden]
  nlinarith [Real.exp_pos v]

private lemma thm4b_part3 (h c_max : ℝ) (hh : 0 < h) (hc_max : 0 < c_max) :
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
        (nhds ((1 / 6 : ℝ) * c_max * h ^ 2))) := by
  constructor
  · intro v_w v dv hv hdv hleft hright
    let φ := fun x : ℝ => v x - (v_w - (1 / 2 : ℝ) * c_max * (h ^ 2 - x ^ 2))
    let φ' := fun x : ℝ => dv x - c_max * x
    let φ'' := fun x : ℝ => bikermanDensity c_max⁻¹ (v x) - c_max
    have hφ_d : ∀ x ∈ Set.Icc (-h) h, HasDerivAt φ (φ' x) x := by
      intro x hx
      have hp : HasDerivAt (fun y : ℝ => v_w - (1 / 2 : ℝ) * c_max * (h ^ 2 - y ^ 2))
          (0 - (1 / 2 : ℝ) * c_max * (0 - ↑(2 : ℕ) * x ^ (2 - 1) * 1)) x :=
        (hasDerivAt_const x v_w).fun_sub
          (((hasDerivAt_const x (h ^ 2)).fun_sub ((hasDerivAt_id' x).fun_pow 2)).const_mul
            ((1 / 2 : ℝ) * c_max))
      have hd := (hv x hx).fun_sub hp
      have heq : dv x - (0 - (1 / 2 : ℝ) * c_max * (0 - ↑(2 : ℕ) * x ^ (2 - 1) * 1)) =
          φ' x := by
        dsimp only [φ']; norm_num; ring
      rwa [heq] at hd
    have hφ'_d : ∀ x ∈ Set.Icc (-h) h, HasDerivAt φ' (φ'' x) x := by
      intro x hx
      have hd := (hdv x hx).fun_sub ((hasDerivAt_id' x).const_mul c_max)
      have heq : bikermanDensity c_max⁻¹ (v x) - c_max * 1 = φ'' x := by
        dsimp only [φ'']; ring
      rwa [heq] at hd
    have hφ_l : φ (-h) = 0 := by dsimp only [φ]; rw [hleft]; ring
    have hφ_r : φ h = 0 := by dsimp only [φ]; rw [hright]; ring
    have hnn := nonneg_of_second_deriv_nonpos hφ_d hφ'_d
      (fun x _ => by dsimp only [φ'']; linarith [(bikermanDensity_bounds hc_max (v x)).2])
      (by linarith)
      (by linarith)
    intro x hx
    have hnnx : 0 ≤ v x - (v_w - (1 / 2) * c_max * (h ^ 2 - x ^ 2)) := hnn x hx
    linarith
  · intro v_fam v_w hM hv_cont hv_lb
    dsimp only
    set L11 := (2 / 3 : ℝ) * h ^ 3
    set L12 := fun n => ∫ x in (-h)..h,
      bikermanDensity c_max⁻¹ (v_fam n x) * ((1 / 2 : ℝ) * (h ^ 2 - x ^ 2))
    set C_oh := fun n => ∫ x in (-h)..h, bikermanDensity c_max⁻¹ (v_fam n x)
    set M := fun n => v_w n - (1 / 2) * c_max * h ^ 2 - Real.log c_max
    set α := fun n => Real.exp (M n) / (1 + Real.exp (M n))
    have hL11_pos : 0 < L11 := by dsimp only [L11]; positivity
    have hα_pos : ∀ n, 0 < α n := fun n => by dsimp only [α]; positivity
    have hα_lim : Tendsto α atTop (nhds 1) := by
      have hexp : Tendsto (fun n => Real.exp (M n)) atTop atTop :=
        Real.tendsto_exp_atTop.comp hM
      have h1exp : Tendsto (fun n => 1 + Real.exp (M n)) atTop atTop :=
        tendsto_atTop_mono (fun n => by linarith) hexp
      have hinv : Tendsto (fun n => (1 + Real.exp (M n))⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp h1exp
      have hsub : Tendsto (fun n => 1 - (1 + Real.exp (M n))⁻¹) atTop (nhds (1 - (0 : ℝ))) :=
        tendsto_const_nhds.sub hinv
      rw [sub_zero] at hsub
      refine Tendsto.congr (fun n => ?_) hsub
      dsimp only [α]
      have hden : 1 + Real.exp (M n) ≠ 0 := by positivity
      rw [eq_comm, div_eq_iff hden, eq_comm]
      calc (1 - (1 + Real.exp (M n))⁻¹) * (1 + Real.exp (M n))
          = (1 + Real.exp (M n)) - (1 + Real.exp (M n))⁻¹ * (1 + Real.exp (M n)) := by ring
        _ = (1 + Real.exp (M n)) - 1 := by rw [inv_mul_cancel₀ hden]
        _ = Real.exp (M n) := by ring
    have hparab_int : (∫ x in (-h)..h, (1 / 2 : ℝ) * (h ^ 2 - x ^ 2)) = L11 := by
      let Fp := fun x : ℝ => (1 / 2 : ℝ) * (h ^ 2 * x - (1 / 3 : ℝ) * x ^ 3)
      have hFp : ∀ x ∈ Set.Icc (-h) h, HasDerivAt Fp ((1 / 2 : ℝ) * (h ^ 2 - x ^ 2)) x := by
        intro x _
        have hd := (((hasDerivAt_id' x).const_mul (h ^ 2)).fun_sub
          (((hasDerivAt_id' x).fun_pow 3).const_mul (1 / 3 : ℝ))).const_mul (1 / 2 : ℝ)
        have heq : (1 / 2 : ℝ) * (h ^ 2 * 1 - (1 / 3 : ℝ) * (↑(3 : ℕ) * x ^ (3 - 1) * 1)) =
            (1 / 2 : ℝ) * (h ^ 2 - x ^ 2) := by norm_num; ring
        rwa [heq] at hd
      have hc : ContinuousOn (fun x : ℝ => (1 / 2 : ℝ) * (h ^ 2 - x ^ 2)) (Set.Icc (-h) h) :=
        (continuous_const.mul (continuous_const.sub (continuous_id.pow 2))).continuousOn
      rw [ftc_of_le (by linarith : -h ≤ h) hFp hc]
      dsimp only [Fp, L11]
      ring
    have hcont_bik : Continuous (bikermanDensity c_max⁻¹) := by
      unfold bikermanDensity
      exact Real.continuous_exp.div
        (continuous_const.add (continuous_const.mul Real.continuous_exp))
        (fun y => by positivity)
    have hbik_lb : ∀ n, ∀ x ∈ Set.Icc (-h) h,
        c_max * α n ≤ bikermanDensity c_max⁻¹ (v_fam n x) := by
      intro n x hx
      have hv_ge : M n + Real.log c_max ≤ v_fam n x := by
        have h1 := hv_lb n x hx
        dsimp only [M]
        nlinarith [hc_max, sq_nonneg x]
      have hexp_ge : c_max * Real.exp (M n) ≤ Real.exp (v_fam n x) := by
        have h2 := Real.exp_le_exp.mpr hv_ge
        rw [Real.exp_add, Real.exp_log hc_max, mul_comm] at h2
        exact h2
      dsimp only [α, bikermanDensity]
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have hcancel : (c_max * Real.exp (M n)) * (c_max⁻¹ * Real.exp (v_fam n x)) =
          Real.exp (M n) * Real.exp (v_fam n x) := by
        calc (c_max * Real.exp (M n)) * (c_max⁻¹ * Real.exp (v_fam n x))
            = (c_max * c_max⁻¹) * (Real.exp (M n) * Real.exp (v_fam n x)) := by ring
          _ = 1 * (Real.exp (M n) * Real.exp (v_fam n x)) := by
              rw [mul_inv_cancel₀ hc_max.ne']
          _ = Real.exp (M n) * Real.exp (v_fam n x) := one_mul _
      linarith
    have hbounds : ∀ n,
        ((1 / 6 : ℝ) * c_max * h ^ 2) * (α n) ^ 2 ≤
          (1 / 2 : ℝ) * (L12 n) ^ 2 / (L11 * C_oh n) ∧
        (1 / 2 : ℝ) * (L12 n) ^ 2 / (L11 * C_oh n) ≤
          ((1 / 6 : ℝ) * c_max * h ^ 2) / α n := by
      intro n
      have hαn : 0 < α n := hα_pos n
      have hbn_cont : ContinuousOn (fun x => bikermanDensity c_max⁻¹ (v_fam n x))
          (Set.Icc (-h) h) :=
        hcont_bik.comp_continuousOn' (hv_cont n)
      have hp_cont : ContinuousOn (fun x : ℝ => (1 / 2 : ℝ) * (h ^ 2 - x ^ 2))
          (Set.Icc (-h) h) :=
        (continuous_const.mul (continuous_const.sub (continuous_id.pow 2))).continuousOn
      have hbn_ii : IntervalIntegrable (fun x => bikermanDensity c_max⁻¹ (v_fam n x))
          volume (-h) h :=
        ContinuousOn.intervalIntegrable_of_Icc (by linarith) hbn_cont
      have hp_ii : IntervalIntegrable (fun x : ℝ => (1 / 2 : ℝ) * (h ^ 2 - x ^ 2))
          volume (-h) h :=
        ContinuousOn.intervalIntegrable_of_Icc (by linarith) hp_cont
      have hbnp_ii : IntervalIntegrable
          (fun x => bikermanDensity c_max⁻¹ (v_fam n x) * ((1 / 2 : ℝ) * (h ^ 2 - x ^ 2)))
          volume (-h) h :=
        ContinuousOn.intervalIntegrable_of_Icc (by linarith) (hbn_cont.mul hp_cont)
      have hp_nn : ∀ x ∈ Set.Icc (-h) h, 0 ≤ (1 / 2 : ℝ) * (h ^ 2 - x ^ 2) := by
        intro x hx
        have hsq : x ^ 2 ≤ h ^ 2 := by nlinarith [hx.1, hx.2]
        linarith
      have hL12_lo : (c_max * α n) * L11 ≤ L12 n := by
        have hm := intervalIntegral.integral_mono_on (by linarith : -h ≤ h)
          (hp_ii.const_mul (c_max * α n)) hbnp_ii
          (fun x hx => mul_le_mul_of_nonneg_right (hbik_lb n x hx) (hp_nn x hx))
        rw [intervalIntegral.integral_const_mul, hparab_int] at hm
        exact hm
      have hL12_hi : L12 n ≤ c_max * L11 := by
        have hm := intervalIntegral.integral_mono_on (by linarith : -h ≤ h)
          hbnp_ii (hp_ii.const_mul c_max)
          (fun x hx => mul_le_mul_of_nonneg_right
            (bikermanDensity_bounds hc_max (v_fam n x)).2 (hp_nn x hx))
        rw [intervalIntegral.integral_const_mul, hparab_int] at hm
        exact hm
      have hCoh_lo : (c_max * α n) * (2 * h) ≤ C_oh n := by
        have hm := intervalIntegral.integral_mono_on (by linarith : -h ≤ h)
          intervalIntegrable_const hbn_ii (hbik_lb n)
        rw [intervalIntegral.integral_const, smul_eq_mul] at hm
        linarith
      have hCoh_hi : C_oh n ≤ c_max * (2 * h) := by
        have hm := intervalIntegral.integral_mono_on (by linarith : -h ≤ h)
          hbn_ii intervalIntegrable_const
          (fun x _ => (bikermanDensity_bounds hc_max (v_fam n x)).2)
        rw [intervalIntegral.integral_const, smul_eq_mul] at hm
        linarith
      have hCoh_pos : 0 < C_oh n := lt_of_lt_of_le (by positivity) hCoh_lo
      have hL12_pos : 0 < L12 n := lt_of_lt_of_le (by positivity) hL12_lo
      constructor
      · rw [le_div_iff₀ (mul_pos hL11_pos hCoh_pos)]
        have h1 : (((1 / 6 : ℝ) * c_max * h ^ 2) * (α n) ^ 2) * (L11 * C_oh n) ≤
            (((1 / 6 : ℝ) * c_max * h ^ 2) * (α n) ^ 2) * (L11 * (c_max * (2 * h))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hCoh_hi hL11_pos.le) (by positivity)
        have h2 : (((1 / 6 : ℝ) * c_max * h ^ 2) * (α n) ^ 2) * (L11 * (c_max * (2 * h))) =
            (1 / 2 : ℝ) * ((c_max * α n) * L11) ^ 2 := by
          dsimp only [L11]; ring
        have h3 : (1 / 2 : ℝ) * ((c_max * α n) * L11) ^ 2 ≤ (1 / 2 : ℝ) * (L12 n) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hL12_lo 2) (by norm_num)
        linarith
      · rw [div_le_div_iff₀ (mul_pos hL11_pos hCoh_pos) (hα_pos n)]
        have h1 : ((1 / 2 : ℝ) * (L12 n) ^ 2) * α n ≤
            ((1 / 2 : ℝ) * (c_max * L11) ^ 2) * α n :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL12_pos.le hL12_hi 2) (by norm_num))
            (hα_pos n).le
        have h2 : ((1 / 2 : ℝ) * (c_max * L11) ^ 2) * α n =
            ((1 / 6 : ℝ) * c_max * h ^ 2) * (L11 * ((c_max * α n) * (2 * h))) := by
          dsimp only [L11]; ring
        have h3 : ((1 / 6 : ℝ) * c_max * h ^ 2) * (L11 * ((c_max * α n) * (2 * h))) ≤
            ((1 / 6 : ℝ) * c_max * h ^ 2) * (L11 * C_oh n) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hCoh_lo hL11_pos.le) (by positivity)
        linarith
    have hlo_lim : Tendsto (fun n => ((1 / 6 : ℝ) * c_max * h ^ 2) * (α n) ^ 2) atTop
        (nhds ((1 / 6 : ℝ) * c_max * h ^ 2)) := by
      have h1 : Tendsto (fun n => ((1 / 6 : ℝ) * c_max * h ^ 2) * (α n) ^ 2) atTop
          (nhds (((1 / 6 : ℝ) * c_max * h ^ 2) * (1 : ℝ) ^ 2)) :=
        tendsto_const_nhds.mul (hα_lim.pow 2)
      simpa using h1
    have hhi_lim : Tendsto (fun n => ((1 / 6 : ℝ) * c_max * h ^ 2) / α n) atTop
        (nhds ((1 / 6 : ℝ) * c_max * h ^ 2)) := by
      have h1 : Tendsto (fun n => ((1 / 6 : ℝ) * c_max * h ^ 2) / α n) atTop
          (nhds (((1 / 6 : ℝ) * c_max * h ^ 2) / (1 : ℝ))) :=
        tendsto_const_nhds.div hα_lim one_ne_zero
      simpa using h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_lim hhi_lim
      (fun n => (hbounds n).1) (fun n => (hbounds n).2)

private lemma thm4b_super_manning_left (ℓ_eff s_m θ : ℝ)
    (hsm_gt : -ℓ_eff < s_m) (hsm_le : s_m ≤ 0) (hθ0 : 0 ≤ θ)
    (w dw nw : ℝ → ℝ)
    (hw : ∀ s ∈ Set.Icc (-ℓ_eff) 0, HasDerivAt w (dw s) s)
    (hdw : ∀ s ∈ Set.Icc (-ℓ_eff) 0, HasDerivAt dw (nw s) s)
    (hnw_bounds : ∀ s ∈ Set.Icc (-ℓ_eff) 0,
      Real.exp (w s) / (1 + θ) ≤ nw s ∧ nw s ≤ Real.exp (w s))
    (hnw_cont : ContinuousOn nw (Set.Icc (-ℓ_eff) 0))
    (hdw_sm : dw s_m = 0)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) (hf_zero : f (-ℓ_eff) = 0) :
    ∫ s in (-ℓ_eff)..s_m, nw s * (f s) ^ 2 ≤
      8 * (1 + θ) * ∫ s in (-ℓ_eff)..s_m, (deriv f s) ^ 2 := by
  set d := s_m + ℓ_eff
  have hd_pos : 0 < d := by dsimp only [d]; linarith
  set α := Real.pi / (2 * d)
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  let u := fun s : ℝ => α * (s_m - s)
  let W := fun s : ℝ =>
    Real.log ((1 + θ) * Real.pi ^ 2 / (2 * d ^ 2)) - 2 * Real.log (Real.cos (u s))
  let W' := fun s : ℝ => -2 * α * Real.tan (u s)
  let W'' := fun s : ℝ => 2 * α ^ 2 / (Real.cos (u s)) ^ 2
  have hu_mem : ∀ s ∈ Set.Ioc (-ℓ_eff) s_m,
      u s ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    intro s hs
    have h0 : 0 ≤ u s := mul_nonneg hα_pos.le (by linarith [hs.2])
    have hlt : u s < Real.pi / 2 := by
      dsimp only [u, α]
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hsd : s_m - s < d := by dsimp only [d]; linarith [hs.1]
      nlinarith [Real.pi_pos, hsd]
    exact ⟨by linarith [Real.pi_pos], hlt⟩
  have hcos_u : ∀ s ∈ Set.Ioc (-ℓ_eff) s_m, 0 < Real.cos (u s) :=
    fun s hs => Real.cos_pos_of_mem_Ioo (hu_mem s hs)
  have hu_d : ∀ s : ℝ, HasDerivAt u (-α) s := by
    intro s
    have hd1 := ((hasDerivAt_const s s_m).fun_sub (hasDerivAt_id' s)).const_mul α
    have heq : α * (0 - 1) = -α := by ring
    rwa [heq] at hd1
  have hW_d : ∀ s ∈ Set.Ioc (-ℓ_eff) s_m, HasDerivAt W (W' s) s := by
    intro s hs
    have hcd : HasDerivAt (fun t : ℝ => Real.cos (u t)) (-Real.sin (u s) * (-α)) s :=
      (Real.hasDerivAt_cos (u s)).comp s (hu_d s)
    have hld : HasDerivAt (fun t : ℝ => Real.log (Real.cos (u t)))
        ((-Real.sin (u s) * (-α)) / Real.cos (u s)) s :=
      hcd.log (hcos_u s hs).ne'
    have hd1 := (hasDerivAt_const s
      (Real.log ((1 + θ) * Real.pi ^ 2 / (2 * d ^ 2)))).fun_sub (hld.const_mul 2)
    have heq : 0 - 2 * ((-Real.sin (u s) * (-α)) / Real.cos (u s)) = W' s := by
      dsimp only [W']
      rw [Real.tan_eq_sin_div_cos]
      ring
    rwa [heq] at hd1
  have hW'_d : ∀ s ∈ Set.Ioc (-ℓ_eff) s_m, HasDerivAt W' (W'' s) s := by
    intro s hs
    have htd : HasDerivAt (fun t : ℝ => Real.tan (u t))
        ((1 / (Real.cos (u s)) ^ 2) * (-α)) s :=
      (Real.hasDerivAt_tan (hcos_u s hs).ne').comp s (hu_d s)
    have hd1 := htd.const_mul (-2 * α)
    have heq : (-2 * α) * ((1 / (Real.cos (u s)) ^ 2) * (-α)) = W'' s := by
      dsimp only [W'']; ring
    rwa [heq] at hd1
  have hexp_W : ∀ s ∈ Set.Ioc (-ℓ_eff) s_m,
      Real.exp (W s) = (1 + θ) * Real.pi ^ 2 / (2 * d ^ 2 * (Real.cos (u s)) ^ 2) := by
    intro s hs
    dsimp only [W]
    rw [Real.exp_sub, Real.exp_log (by positivity)]
    have h2log : Real.exp (2 * Real.log (Real.cos (u s))) = (Real.cos (u s)) ^ 2 := by
      rw [two_mul, Real.exp_add, Real.exp_log (hcos_u s hs), sq]
    rw [h2log, div_div]
  have hW''_eq : ∀ s ∈ Set.Ioc (-ℓ_eff) s_m, W'' s = Real.exp (W s) / (1 + θ) := by
    intro s hs
    have hcs : 0 < Real.cos (u s) := hcos_u s hs
    rw [hexp_W s hs]
    dsimp only [W'', α]
    rw [div_div]
    apply div_eq_div_of_mul_eq (pow_ne_zero 2 hcs.ne') (by positivity)
    rw [div_pow]
    have h4d2 : ((2 * d) ^ 2 : ℝ) ≠ 0 := by positivity
    calc 2 * (Real.pi ^ 2 / (2 * d) ^ 2) * (2 * d ^ 2 * (Real.cos (u s)) ^ 2 * (1 + θ))
        = ((Real.pi ^ 2 / (2 * d) ^ 2) * (2 * d) ^ 2) * ((1 + θ) * (Real.cos (u s)) ^ 2) := by
          ring
      _ = Real.pi ^ 2 * ((1 + θ) * (Real.cos (u s)) ^ 2) := by
          rw [div_mul_cancel₀ _ h4d2]
      _ = (1 + θ) * Real.pi ^ 2 * (Real.cos (u s)) ^ 2 := by ring
  -- Step A: ODE barrier comparison w s ≤ W s on (-ℓ_eff, s_m]
  have hsub_sm : Set.Icc (-ℓ_eff) s_m ⊆ Set.Icc (-ℓ_eff) 0 :=
    fun s hs => ⟨hs.1, hs.2.trans hsm_le⟩
  have hw_cont_sm : ContinuousOn w (Set.Icc (-ℓ_eff) s_m) :=
    fun s hs => (hw s (hsub_sm hs)).continuousAt.continuousWithinAt
  obtain ⟨x_mw, _hx_mw_mem, hx_mw_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨-ℓ_eff, le_rfl, hsm_gt.le⟩ hw_cont_sm
  set M_w := w x_mw
  have hw_le_W : ∀ s₀ ∈ Set.Ioc (-ℓ_eff) s_m, w s₀ ≤ W s₀ := by
    intro s₀ hs₀
    set δ₀ := min ((s₀ + ℓ_eff) / 2) (Real.sqrt ((1 + θ) / Real.exp M_w))
    have hs₀_pos : 0 < s₀ + ℓ_eff := by linarith [hs₀.1]
    have hδ₀_pos : 0 < δ₀ :=
      lt_min (by linarith) (Real.sqrt_pos.mpr (by positivity))
    set c := -ℓ_eff + δ₀
    have hc_gt : -ℓ_eff < c := by dsimp only [c]; linarith
    have hc_lt_s₀ : c < s₀ := by
      have h1 : δ₀ ≤ (s₀ + ℓ_eff) / 2 := min_le_left _ _
      dsimp only [c]; linarith
    have hc_mem_Ioc : c ∈ Set.Ioc (-ℓ_eff) s_m := ⟨hc_gt, hc_lt_s₀.le.trans hs₀.2⟩
    have hwc_le : w c ≤ W c := by
      have hδ_sq : δ₀ ^ 2 ≤ (1 + θ) / Real.exp M_w := by
        have h1 : δ₀ ≤ Real.sqrt ((1 + θ) / Real.exp M_w) := min_le_right _ _
        calc δ₀ ^ 2 ≤ (Real.sqrt ((1 + θ) / Real.exp M_w)) ^ 2 :=
              pow_le_pow_left₀ hδ₀_pos.le h1 2
          _ = (1 + θ) / Real.exp M_w := Real.sq_sqrt (by positivity)
      have hδ_exp : δ₀ ^ 2 * Real.exp M_w ≤ 1 + θ :=
        (le_div_iff₀ (Real.exp_pos M_w)).mp hδ_sq
      have hsc_d : s_m - c = d - δ₀ := by dsimp only [c, d]; ring
      have hu_comp : Real.pi / 2 - u c = Real.pi * δ₀ / (2 * d) := by
        dsimp only [u, α]
        rw [hsc_d]
        have hmul : (Real.pi / 2 - (Real.pi / (2 * d)) * (d - δ₀)) * (2 * d) =
            Real.pi * δ₀ := by
          calc (Real.pi / 2 - (Real.pi / (2 * d)) * (d - δ₀)) * (2 * d)
              = Real.pi * d - ((Real.pi / (2 * d)) * (2 * d)) * (d - δ₀) := by ring
            _ = Real.pi * d - Real.pi * (d - δ₀) := by
                rw [div_mul_cancel₀ Real.pi (by positivity : (2 * d : ℝ) ≠ 0)]
            _ = Real.pi * δ₀ := by ring
        exact ((div_eq_iff (by positivity : (2 * d : ℝ) ≠ 0)).mpr hmul.symm).symm
      have hcos_eq : Real.cos (u c) = Real.sin (Real.pi * δ₀ / (2 * d)) := by
        have h1 := Real.cos_pi_div_two_sub (Real.pi / 2 - u c)
        have h2 : Real.pi / 2 - (Real.pi / 2 - u c) = u c := by ring
        rw [h2, hu_comp] at h1
        exact h1
      have hcos_ub : Real.cos (u c) ≤ Real.pi * δ₀ / (2 * d) := by
        rw [hcos_eq]
        exact Real.sin_le (by positivity)
      have h2d_cos : 2 * d * Real.cos (u c) ≤ Real.pi * δ₀ := by
        have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * d)).mp hcos_ub
        linarith
      have hsq_cos : 2 * d ^ 2 * (Real.cos (u c)) ^ 2 ≤ Real.pi ^ 2 * δ₀ ^ 2 := by
        have h1 : (2 * d * Real.cos (u c)) ^ 2 ≤ (Real.pi * δ₀) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (by positivity) (hcos_u c hc_mem_Ioc).le) h2d_cos 2
        nlinarith [sq_nonneg (d * Real.cos (u c))]
      have hexp_le : Real.exp M_w ≤ Real.exp (W c) := by
        rw [hexp_W c hc_mem_Ioc,
          le_div_iff₀ (mul_pos (by positivity) (sq_pos_of_pos (hcos_u c hc_mem_Ioc)))]
        calc Real.exp M_w * (2 * d ^ 2 * (Real.cos (u c)) ^ 2)
            ≤ Real.exp M_w * (Real.pi ^ 2 * δ₀ ^ 2) :=
              mul_le_mul_of_nonneg_left hsq_cos (Real.exp_pos M_w).le
          _ = Real.pi ^ 2 * (δ₀ ^ 2 * Real.exp M_w) := by ring
          _ ≤ Real.pi ^ 2 * (1 + θ) :=
              mul_le_mul_of_nonneg_left hδ_exp (sq_nonneg Real.pi)
          _ = (1 + θ) * Real.pi ^ 2 := by ring
      have hMw_le : M_w ≤ W c := Real.exp_le_exp.mp hexp_le
      have hwc_Mw : w c ≤ M_w := isMaxOn_iff.mp hx_mw_max c ⟨hc_gt.le, hc_mem_Ioc.2⟩
      exact hwc_Mw.trans hMw_le
    let φ := fun s : ℝ => w s - W s
    let φ' := fun s : ℝ => dw s - W' s
    let φ'' := fun s : ℝ => nw s - W'' s
    have hsub_c : Set.Icc c s_m ⊆ Set.Ioc (-ℓ_eff) s_m :=
      fun s hs => ⟨lt_of_lt_of_le hc_gt hs.1, hs.2⟩
    have hφ_d : ∀ s ∈ Set.Icc c s_m, HasDerivAt φ (φ' s) s :=
      fun s hs => (hw s (hsub_sm ⟨(hsub_c hs).1.le, hs.2⟩)).fun_sub (hW_d s (hsub_c hs))
    have hφ'_d : ∀ s ∈ Set.Icc c s_m, HasDerivAt φ' (φ'' s) s :=
      fun s hs => (hdw s (hsub_sm ⟨(hsub_c hs).1.le, hs.2⟩)).fun_sub (hW'_d s (hsub_c hs))
    have hφ_cont : ContinuousOn φ (Set.Icc c s_m) :=
      fun s hs => (hφ_d s hs).continuousAt.continuousWithinAt
    have hφ'_cont : ContinuousOn φ' (Set.Icc c s_m) :=
      fun s hs => (hφ'_d s hs).continuousAt.continuousWithinAt
    obtain ⟨x_max, hx_max_mem, hx_max⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨c, le_rfl, hc_mem_Ioc.2⟩ hφ_cont
    have hφ_xmax_le : φ x_max ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have hφc_le : φ c ≤ 0 := by dsimp only [φ]; linarith [hwc_le]
      have hcx : c < x_max := by
        rcases eq_or_lt_of_le hx_max_mem.1 with hceq | hlt
        · rw [← hceq] at hpos; linarith
        · exact hlt
      have hφ'_xmax : φ' x_max = 0 := by
        rcases eq_or_lt_of_le hx_max_mem.2 with hsmeq | hsmlt
        · rw [hsmeq]
          dsimp only [φ', W', u]
          rw [hdw_sm, sub_self, mul_zero, Real.tan_zero, mul_zero, sub_zero]
        · have hloc : IsLocalMax φ x_max :=
            hx_max.isLocalMax (Icc_mem_nhds hcx hsmlt)
          exact hloc.hasDerivAt_eq_zero (hφ_d x_max hx_max_mem)
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
        Metric.continuousWithinAt_iff.mp (hφ_cont x_max hx_max_mem) (φ x_max / 2) (by linarith)
      set a₁ := max c (x_max - δ₁ / 2)
      have ha₁_ge_c : c ≤ a₁ := le_max_left _ _
      have ha₁_lt : a₁ < x_max := max_lt hcx (by linarith)
      have hφ_pos_on : ∀ y ∈ Set.Icc a₁ x_max, 0 < φ y := by
        intro y hy
        have hy_mem : y ∈ Set.Icc c s_m := ⟨ha₁_ge_c.trans hy.1, hy.2.trans hx_max_mem.2⟩
        have hy_dist : dist y x_max < δ₁ := by
          rw [Real.dist_eq, abs_of_nonpos (by linarith [hy.2])]
          have h1 : x_max - δ₁ / 2 ≤ y := le_trans (le_max_right _ _) hy.1
          linarith
        have hfy := hδ₁ hy_mem hy_dist
        rw [Real.dist_eq] at hfy
        linarith [(abs_lt.mp hfy).1]
      have hφ''_pos_on : ∀ y ∈ Set.Icc a₁ x_max, 0 < φ'' y := by
        intro y hy
        have hy_c : y ∈ Set.Icc c s_m := ⟨ha₁_ge_c.trans hy.1, hy.2.trans hx_max_mem.2⟩
        have hy_Ioc : y ∈ Set.Ioc (-ℓ_eff) s_m := hsub_c hy_c
        have hy_0 : y ∈ Set.Icc (-ℓ_eff) 0 := hsub_sm ⟨hy_Ioc.1.le, hy_Ioc.2⟩
        have hwy : W y < w y := by
          have hp := hφ_pos_on y hy
          dsimp only [φ] at hp
          linarith
        have hexp_lt : Real.exp (W y) < Real.exp (w y) := Real.exp_lt_exp.mpr hwy
        have hnw_ge := (hnw_bounds y hy_0).1
        have hW''_y := hW''_eq y hy_Ioc
        dsimp only [φ'']
        rw [hW''_y]
        have hdiv_lt : Real.exp (W y) / (1 + θ) < Real.exp (w y) / (1 + θ) := by
          rw [div_lt_div_iff₀ (by linarith) (by linarith)]
          nlinarith [hexp_lt, hθ0]
        linarith
      have hsub_a1 : Set.Icc a₁ x_max ⊆ Set.Icc c s_m :=
        fun y hy => ⟨ha₁_ge_c.trans hy.1, hy.2.trans hx_max_mem.2⟩
      obtain ⟨ξ₁, hξ₁, hslope₁⟩ := exists_hasDerivAt_eq_slope φ φ' ha₁_lt
        (hφ_cont.mono hsub_a1) (fun y hy => hφ_d y (hsub_a1 ⟨hy.1.le, hy.2.le⟩))
      have hφ_a1_le : φ a₁ ≤ φ x_max :=
        isMaxOn_iff.mp hx_max a₁ ⟨ha₁_ge_c, ha₁_lt.le.trans hx_max_mem.2⟩
      have hφ'_ξ₁_nn : 0 ≤ φ' ξ₁ := by
        rw [hslope₁]
        exact div_nonneg (by linarith) (by linarith)
      have hsub_ξ₁ : Set.Icc ξ₁ x_max ⊆ Set.Icc c s_m :=
        fun y hy => hsub_a1 ⟨hξ₁.1.le.trans hy.1, hy.2⟩
      obtain ⟨ξ₂, hξ₂, hslope₂⟩ := exists_hasDerivAt_eq_slope φ' φ'' hξ₁.2
        (hφ'_cont.mono hsub_ξ₁) (fun y hy => hφ'_d y (hsub_ξ₁ ⟨hy.1.le, hy.2.le⟩))
      have hφ''_ξ₂_np : φ'' ξ₂ ≤ 0 := by
        rw [hslope₂, hφ'_xmax]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hξ₂.1, hξ₂.2])
      have hξ₂_mem : ξ₂ ∈ Set.Icc a₁ x_max := ⟨(hξ₁.1.trans hξ₂.1).le, hξ₂.2.le⟩
      linarith [hφ''_pos_on ξ₂ hξ₂_mem]
    have hs₀_mem : s₀ ∈ Set.Icc c s_m := ⟨hc_lt_s₀.le, hs₀.2⟩
    have hφ_s₀ : φ s₀ ≤ φ x_max := isMaxOn_iff.mp hx_max s₀ hs₀_mem
    dsimp only [φ] at hφ_s₀ hφ_xmax_le
    linarith
  -- Step B: Trigonometric Hardy inequality on [c, s_m] for any c ∈ (-ℓ_eff, s_m)
  have hf_diff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hdf_cont : Continuous (deriv f) := hf.continuous_deriv_one
  have hf_cont : Continuous f := hf_diff.continuous
  set K := 8 * (1 + θ) * ∫ s in (-ℓ_eff)..s_m, (deriv f s) ^ 2
  have hsub_hardy : ∀ c ∈ Set.Ioo (-ℓ_eff) s_m,
      ∫ s in c..s_m, nw s * (f s - f c) ^ 2 ≤ K := by
    intro c hc
    let f_c := fun s : ℝ => f s - f c
    let H_c := fun s : ℝ => (1 / 2 : ℝ) * α * Real.tan (u s) * (f_c s) ^ 2
    let H_c' := fun s : ℝ =>
      -(1 / 2 : ℝ) * α ^ 2 / (Real.cos (u s)) ^ 2 * (f_c s) ^ 2 +
        α * Real.tan (u s) * f_c s * deriv f s
    have hH_d : ∀ s ∈ Set.Icc c s_m, HasDerivAt H_c (H_c' s) s := by
      intro s hs
      have hs_Ioc : s ∈ Set.Ioc (-ℓ_eff) s_m := ⟨lt_of_lt_of_le hc.1 hs.1, hs.2⟩
      have htan_u : HasDerivAt (fun t : ℝ => Real.tan (u t))
          ((1 / (Real.cos (u s)) ^ 2) * (-α)) s :=
        (Real.hasDerivAt_tan (hcos_u s hs_Ioc).ne').comp s (hu_d s)
      have h1 := htan_u.const_mul ((1 / 2 : ℝ) * α)
      have hfc_d : HasDerivAt f_c (deriv f s) s := (hf_diff s).hasDerivAt.sub_const (f c)
      have hfc2_d := hfc_d.fun_pow 2
      have hd := h1.fun_mul hfc2_d
      have heq : ((1 / 2 : ℝ) * α * ((1 / (Real.cos (u s)) ^ 2) * (-α))) * (f_c s) ^ 2 +
          ((1 / 2 : ℝ) * α * Real.tan (u s)) * (↑(2 : ℕ) * (f_c s) ^ (2 - 1) * deriv f s) =
          H_c' s := by
        dsimp only [H_c']; norm_num; ring
      rwa [heq] at hd
    have htan_c : ContinuousOn (fun s : ℝ => Real.tan (u s)) (Set.Icc c s_m) := by
      intro s hs
      have hs_Ioc : s ∈ Set.Ioc (-ℓ_eff) s_m := ⟨lt_of_lt_of_le hc.1 hs.1, hs.2⟩
      exact ((Real.hasDerivAt_tan (hcos_u s hs_Ioc).ne').comp s
        (hu_d s)).continuousAt.continuousWithinAt
    have hsec_c : ContinuousOn (fun s : ℝ => -(1 / 2 : ℝ) * α ^ 2 / (Real.cos (u s)) ^ 2)
        (Set.Icc c s_m) := by
      refine continuousOn_const.div ?_ (fun s hs =>
        pow_ne_zero 2 (hcos_u s ⟨lt_of_lt_of_le hc.1 hs.1, hs.2⟩).ne')
      exact ((Real.continuous_cos.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).pow 2).continuousOn
    have hfc_c : ContinuousOn f_c (Set.Icc c s_m) :=
      (hf_cont.sub continuous_const).continuousOn
    have hH'_cont : ContinuousOn H_c' (Set.Icc c s_m) :=
      (hsec_c.mul (hfc_c.pow 2)).add
        (((continuousOn_const.mul htan_c).mul hfc_c).mul hdf_cont.continuousOn)
    have hH_int : ∫ s in c..s_m, H_c' s = 0 := by
      rw [ftc_of_le hc.2.le hH_d hH'_cont]
      dsimp only [H_c, f_c, u]
      simp only [sub_self, mul_zero, zero_mul, Real.tan_zero, zero_pow two_ne_zero]
    have hpoint : ∀ s ∈ Set.Icc c s_m,
        nw s * (f_c s) ^ 2 ≤ 8 * (1 + θ) * ((deriv f s) ^ 2 - H_c' s) := by
      intro s hs
      have hs_Ioc : s ∈ Set.Ioc (-ℓ_eff) s_m := ⟨lt_of_lt_of_le hc.1 hs.1, hs.2⟩
      have hs_0 : s ∈ Set.Icc (-ℓ_eff) 0 := hsub_sm ⟨hs_Ioc.1.le, hs_Ioc.2⟩
      have hCs : 0 < Real.cos (u s) := hcos_u s hs_Ioc
      have htan_le : (Real.tan (u s)) ^ 2 ≤ 1 / (Real.cos (u s)) ^ 2 := by
        rw [Real.tan_eq_sin_div_cos, div_pow]
        exact div_le_div_of_nonneg_right
          (by linarith [Real.sin_sq_add_cos_sq (u s), sq_nonneg (Real.cos (u s))]) (sq_nonneg _)
      have hid : (deriv f s) ^ 2 - H_c' s =
          (deriv f s - (1 / 2 : ℝ) * α * Real.tan (u s) * f_c s) ^ 2 +
          (1 / 4 : ℝ) * α ^ 2 * (2 / (Real.cos (u s)) ^ 2 - (Real.tan (u s)) ^ 2) *
            (f_c s) ^ 2 := by
        dsimp only [H_c']; ring
      have hsec_diff : 1 / (Real.cos (u s)) ^ 2 ≤
          2 / (Real.cos (u s)) ^ 2 - (Real.tan (u s)) ^ 2 := by
        have h21 : 2 / (Real.cos (u s)) ^ 2 =
            1 / (Real.cos (u s)) ^ 2 + 1 / (Real.cos (u s)) ^ 2 := by ring
        linarith
      have hlb1 : ((1 / 4 : ℝ) * α ^ 2 * (1 / (Real.cos (u s)) ^ 2)) * (f_c s) ^ 2 ≤
          (deriv f s) ^ 2 - H_c' s := by
        have hm := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsec_diff (by positivity : 0 ≤ (1 / 4 : ℝ) * α ^ 2))
          (sq_nonneg (f_c s))
        have hsq := sq_nonneg (deriv f s - (1 / 2 : ℝ) * α * Real.tan (u s) * f_c s)
        linarith
      have hexpW_eq : Real.exp (W s) =
          8 * (1 + θ) * ((1 / 4 : ℝ) * α ^ 2 * (1 / (Real.cos (u s)) ^ 2)) := by
        have h1 := hW''_eq s hs_Ioc
        have h2 : Real.exp (W s) = (1 + θ) * W'' s := by
          calc Real.exp (W s) = (Real.exp (W s) / (1 + θ)) * (1 + θ) :=
                (div_mul_cancel₀ _ (by linarith)).symm
            _ = (1 + θ) * W'' s := by rw [← h1, mul_comm]
        rw [h2]
        dsimp only [W'']
        ring
      have hnw_le : nw s ≤ Real.exp (W s) :=
        (hnw_bounds s hs_0).2.trans (Real.exp_le_exp.mpr (hw_le_W s hs_Ioc))
      calc nw s * (f_c s) ^ 2
          ≤ Real.exp (W s) * (f_c s) ^ 2 :=
            mul_le_mul_of_nonneg_right hnw_le (sq_nonneg _)
        _ = 8 * (1 + θ) * (((1 / 4 : ℝ) * α ^ 2 * (1 / (Real.cos (u s)) ^ 2)) * (f_c s) ^ 2) := by
            rw [hexpW_eq]; ring
        _ ≤ 8 * (1 + θ) * ((deriv f s) ^ 2 - H_c' s) :=
            mul_le_mul_of_nonneg_left hlb1 (by linarith)
    have hnw_fc_ii : IntervalIntegrable (fun s => nw s * (f_c s) ^ 2) volume c s_m :=
      ContinuousOn.intervalIntegrable_of_Icc hc.2.le
        ((hnw_cont.mono (fun s (hs : s ∈ Set.Icc c s_m) =>
          hsub_sm ⟨(lt_of_lt_of_le hc.1 hs.1).le, hs.2⟩)).mul
          (hfc_c.pow 2))
    have hdf2_ii : IntervalIntegrable (fun s => (deriv f s) ^ 2) volume c s_m :=
      (hdf_cont.pow 2).intervalIntegrable c s_m
    have hH'_ii : IntervalIntegrable H_c' volume c s_m :=
      ContinuousOn.intervalIntegrable_of_Icc hc.2.le hH'_cont
    have hm := intervalIntegral.integral_mono_on hc.2.le hnw_fc_ii
      ((hdf2_ii.sub hH'_ii).const_mul (8 * (1 + θ))) hpoint
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hdf2_ii hH'_ii,
      hH_int, sub_zero] at hm
    have hmono_int : (∫ s in c..s_m, (deriv f s) ^ 2) ≤
        ∫ s in (-ℓ_eff)..s_m, (deriv f s) ^ 2 :=
      intervalIntegral.integral_mono_interval hc.1.le hc.2.le le_rfl
        (Eventually.of_forall (fun s => sq_nonneg (deriv f s)))
        ((hdf_cont.pow 2).intervalIntegrable (-ℓ_eff) s_m)
    have hmul_int := mul_le_mul_of_nonneg_left hmono_int (by linarith : 0 ≤ 8 * (1 + θ))
    exact hm.trans hmul_int
  -- Step C: Pass c → (-ℓ_eff)⁺ by continuity and uniform boundedness on [-ℓ_eff, s_m]
  let Φ_bnd := fun s : ℝ => nw s + |f s| + 1
  have hΦ_cont : ContinuousOn Φ_bnd (Set.Icc (-ℓ_eff) s_m) :=
    ((hnw_cont.mono hsub_sm).add hf_cont.abs.continuousOn).add continuousOn_const
  obtain ⟨x_b, _hx_b_mem, hx_b_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨-ℓ_eff, le_rfl, hsm_gt.le⟩ hΦ_cont
  set M := Φ_bnd x_b
  have hM_bounds : ∀ s ∈ Set.Icc (-ℓ_eff) s_m, 1 ≤ M ∧ 0 ≤ nw s ∧ nw s ≤ M ∧ |f s| ≤ M := by
    intro s hs
    have hnw_nn : 0 ≤ nw s := by
      have h1 := (hnw_bounds s (hsub_sm hs)).1
      have h2 : 0 < Real.exp (w s) / (1 + θ) := by positivity
      linarith
    have hf_nn : 0 ≤ |f s| := abs_nonneg _
    have hle : nw s + |f s| + 1 ≤ M := isMaxOn_iff.mp hx_b_max s hs
    exact ⟨by linarith, hnw_nn, by linarith, by linarith⟩
  have hM_ge1 : 1 ≤ M := (hM_bounds (-ℓ_eff) ⟨le_rfl, hsm_gt.le⟩).1
  have hM_pos : 0 < M := by linarith
  set J := ∫ s in (-ℓ_eff)..s_m, nw s * (f s) ^ 2
  have hJ_approx : ∀ c ∈ Set.Ioo (-ℓ_eff) s_m,
      J ≤ K + (c + ℓ_eff) * M ^ 3 + d * (3 * M ^ 2 * |f c|) := by
    intro c hc
    have hcont_nwf : ContinuousOn (fun s => nw s * (f s) ^ 2) (Set.Icc (-ℓ_eff) s_m) :=
      (hnw_cont.mono hsub_sm).mul (hf_cont.pow 2).continuousOn
    have hsub1 : Set.Icc (-ℓ_eff) c ⊆ Set.Icc (-ℓ_eff) s_m :=
      fun s hs => ⟨hs.1, hs.2.trans hc.2.le⟩
    have hsub2 : Set.Icc c s_m ⊆ Set.Icc (-ℓ_eff) s_m :=
      fun s hs => ⟨hc.1.le.trans hs.1, hs.2⟩
    have hii1 : IntervalIntegrable (fun s => nw s * (f s) ^ 2) volume (-ℓ_eff) c :=
      ContinuousOn.intervalIntegrable_of_Icc hc.1.le (hcont_nwf.mono hsub1)
    have hii2 : IntervalIntegrable (fun s => nw s * (f s) ^ 2) volume c s_m :=
      ContinuousOn.intervalIntegrable_of_Icc hc.2.le (hcont_nwf.mono hsub2)
    have hadj := intervalIntegral.integral_add_adjacent_intervals hii1 hii2
    have hpart1 : (∫ s in (-ℓ_eff)..c, nw s * (f s) ^ 2) ≤ (c + ℓ_eff) * M ^ 3 := by
      have hm := intervalIntegral.integral_mono_on hc.1.le hii1
        (intervalIntegrable_const (c := M ^ 3)) (fun s hs => ?_)
      · rw [intervalIntegral.integral_const, smul_eq_mul] at hm
        linarith
      · obtain ⟨_, hnw0, hnwM, hfM⟩ := hM_bounds s (hsub1 hs)
        have hfsq : (f s) ^ 2 ≤ M ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hfM 2
        calc nw s * (f s) ^ 2 ≤ M * M ^ 2 :=
              mul_le_mul hnwM hfsq (sq_nonneg _) hM_pos.le
          _ = M ^ 3 := by ring
    have hpart2 : (∫ s in c..s_m, nw s * (f s) ^ 2) ≤ K + d * (3 * M ^ 2 * |f c|) := by
      have hii_fc : IntervalIntegrable (fun s => nw s * (f s - f c) ^ 2) volume c s_m :=
        ContinuousOn.intervalIntegrable_of_Icc hc.2.le
          ((hnw_cont.mono (fun s hs => hsub_sm (hsub2 hs))).mul
            ((hf_cont.sub continuous_const).pow 2).continuousOn)
      have hii_const : IntervalIntegrable (fun _ => 3 * M ^ 2 * |f c|) volume c s_m :=
        intervalIntegrable_const
      have hm := intervalIntegral.integral_mono_on hc.2.le hii2
        (hii_fc.add hii_const)
        (fun s hs => ?_)
      · rw [intervalIntegral.integral_add hii_fc hii_const,
          intervalIntegral.integral_const, smul_eq_mul] at hm
        have hlen : (s_m - c) * (3 * M ^ 2 * |f c|) ≤ d * (3 * M ^ 2 * |f c|) :=
          mul_le_mul_of_nonneg_right (by dsimp only [d]; linarith [hc.1]) (by positivity)
        linarith [hm, hsub_hardy c hc, hlen]
      · obtain ⟨_, hnw0, hnwM, hfM⟩ := hM_bounds s (hsub2 hs)
        have hfcM : |f c| ≤ M := (hM_bounds c ⟨hc.1.le, hc.2.le⟩).2.2.2
        have h2f : |2 * f s - f c| ≤ 3 * M := by
          have ht := abs_sub (2 * f s) (f c)
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ht
          linarith
        have hprod : f c * (2 * f s - f c) ≤ |f c| * (3 * M) := by
          calc f c * (2 * f s - f c) ≤ |f c * (2 * f s - f c)| := le_abs_self _
            _ = |f c| * |2 * f s - f c| := abs_mul _ _
            _ ≤ |f c| * (3 * M) := mul_le_mul_of_nonneg_left h2f (abs_nonneg _)
        have hnw_prod : nw s * (f c * (2 * f s - f c)) ≤ 3 * M ^ 2 * |f c| := by
          calc nw s * (f c * (2 * f s - f c))
              ≤ nw s * (|f c| * (3 * M)) := mul_le_mul_of_nonneg_left hprod hnw0
            _ ≤ M * (|f c| * (3 * M)) := mul_le_mul_of_nonneg_right hnwM (by positivity)
            _ = 3 * M ^ 2 * |f c| := by ring
        have hid : nw s * (f s) ^ 2 =
            nw s * (f s - f c) ^ 2 + nw s * (f c * (2 * f s - f c)) := by ring
        linarith
    dsimp only [J]
    linarith [hadj, hpart1, hpart2]
  by_contra hlt
  push Not at hlt
  set ε := (J - K) / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.continuousAt_iff.mp (hf_cont.continuousAt : ContinuousAt f (-ℓ_eff))
      (ε / (6 * d * M ^ 2)) (by positivity)
  set δ₂ := min (d / 2) (min (δ₁ / 2) (ε / (2 * M ^ 3)))
  have hδ₂_pos : 0 < δ₂ :=
    lt_min (by positivity) (lt_min (by positivity) (by positivity))
  set c := -ℓ_eff + δ₂
  have hc_mem : c ∈ Set.Ioo (-ℓ_eff) s_m := by
    have h1 : δ₂ ≤ d / 2 := min_le_left _ _
    dsimp only [c, d] at h1 ⊢
    constructor <;> linarith
  have hc_dist : dist c (-ℓ_eff) < δ₁ := by
    rw [Real.dist_eq]
    have h1 : c - (-ℓ_eff) = δ₂ := by dsimp only [c]; ring
    rw [h1, abs_of_pos hδ₂_pos]
    have h2 : δ₂ ≤ δ₁ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  have hfc_lt : |f c| < ε / (6 * d * M ^ 2) := by
    have h1 := hδ₁ hc_dist
    rwa [Real.dist_eq, hf_zero, sub_zero] at h1
  have hterm2 : d * (3 * M ^ 2 * |f c|) < ε / 2 := by
    have h1 := mul_lt_mul_of_pos_left hfc_lt (by positivity : 0 < 3 * d * M ^ 2)
    have h2 : (3 * d * M ^ 2) * (ε / (6 * d * M ^ 2)) = ε / 2 := by
      rw [mul_div_assoc']
      apply div_eq_div_of_mul_eq (by positivity) (by norm_num)
      ring
    linarith
  have hterm1 : (c + ℓ_eff) * M ^ 3 ≤ ε / 2 := by
    have h1 : c + ℓ_eff = δ₂ := by dsimp only [c]; ring
    have h2 : δ₂ ≤ ε / (2 * M ^ 3) := le_trans (min_le_right _ _) (min_le_right _ _)
    rw [h1]
    calc δ₂ * M ^ 3 ≤ (ε / (2 * M ^ 3)) * M ^ 3 :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = ε / 2 := by
          rw [div_mul_eq_mul_div]
          apply div_eq_div_of_mul_eq (by positivity) (by norm_num)
          ring
  have hJ := hJ_approx c hc_mem
  dsimp only [ε] at hterm1 hterm2
  linarith

private lemma thm4b_part4 (ℓ_eff θ : ℝ) (hℓ : 0 < ℓ_eff) (hθ0 : 0 ≤ θ) (_hθ1 : θ < 1)
    (w dw nw : ℝ → ℝ)
    (hw : ∀ s ∈ Set.Icc (-ℓ_eff) 0, HasDerivAt w (dw s) s)
    (hdw : ∀ s ∈ Set.Icc (-ℓ_eff) 0, HasDerivAt dw (nw s) s)
    (hnw_bounds : ∀ s ∈ Set.Icc (-ℓ_eff) 0,
      Real.exp (w s) / (1 + θ) ≤ nw s ∧ nw s ≤ Real.exp (w s))
    (hnw_cont : ContinuousOn nw (Set.Icc (-ℓ_eff) 0))
    (hdw0 : dw 0 = 2)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) (hf_zero : f (-ℓ_eff) = 0) :
    ∫ s in (-ℓ_eff)..(0 : ℝ), nw s * (f s) ^ 2 ≤
      (2 * ℓ_eff + 8 * (1 + θ)) * ∫ s in (-ℓ_eff)..(0 : ℝ), (deriv f s) ^ 2 := by
  have hf_diff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hdf_cont : Continuous (deriv f) := hf.continuous_deriv_one
  have hf_cont : Continuous f := hf_diff.continuous
  set I_df := ∫ s in (-ℓ_eff)..(0 : ℝ), (deriv f s) ^ 2
  have hIdf_nn : 0 ≤ I_df :=
    intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)
  have hnw_nn : ∀ s ∈ Set.Icc (-ℓ_eff) 0, 0 ≤ nw s := by
    intro s hs
    have h1 := (hnw_bounds s hs).1
    have h2 : 0 < Real.exp (w s) / (1 + θ) := by positivity
    linarith
  have hfs_sq : ∀ s ∈ Set.Icc (-ℓ_eff) 0, (f s) ^ 2 ≤ ℓ_eff * I_df := by
    intro s hs
    have hftc : ∫ t in (-ℓ_eff)..s, deriv f t = f s - f (-ℓ_eff) :=
      ftc_of_le hs.1 (fun t _ => (hf_diff t).hasDerivAt) hdf_cont.continuousOn
    rw [hf_zero, sub_zero] at hftc
    have hcs := interval_cauchy_schwarz hs.1 (g := deriv f) hdf_cont.continuousOn
    rw [hftc] at hcs
    have hmono : (∫ t in (-ℓ_eff)..s, (deriv f t) ^ 2) ≤ I_df :=
      intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
        (Eventually.of_forall (fun t => sq_nonneg (deriv f t)))
        ((hdf_cont.pow 2).intervalIntegrable (-ℓ_eff) 0)
    have hint_nn : 0 ≤ ∫ t in (-ℓ_eff)..s, (deriv f t) ^ 2 :=
      intervalIntegral.integral_nonneg hs.1 (fun _ _ => sq_nonneg _)
    calc (f s) ^ 2 ≤ (s - (-ℓ_eff)) * ∫ t in (-ℓ_eff)..s, (deriv f t) ^ 2 := hcs
      _ ≤ ℓ_eff * ∫ t in (-ℓ_eff)..s, (deriv f t) ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith [hs.2]) hint_nn
      _ ≤ ℓ_eff * I_df := mul_le_mul_of_nonneg_left hmono hℓ.le
  rcases le_or_gt 0 (dw (-ℓ_eff)) with hdw_nn | hdw_neg
  · -- Sub-Manning case: dw(-ℓ_eff) ≥ 0
    have hnw_int : ∫ s in (-ℓ_eff)..(0 : ℝ), nw s = dw 0 - dw (-ℓ_eff) :=
      ftc_of_le (by linarith) hdw hnw_cont
    have hnw_ii : IntervalIntegrable nw volume (-ℓ_eff) 0 :=
      ContinuousOn.intervalIntegrable_of_Icc (by linarith) hnw_cont
    have hnwf_ii : IntervalIntegrable (fun s => nw s * (f s) ^ 2) volume (-ℓ_eff) 0 :=
      ContinuousOn.intervalIntegrable_of_Icc (by linarith)
        (hnw_cont.mul (hf_cont.pow 2).continuousOn)
    have hm := intervalIntegral.integral_mono_on (by linarith : -ℓ_eff ≤ 0) hnwf_ii
      (hnw_ii.mul_const (ℓ_eff * I_df))
      (fun s hs => mul_le_mul_of_nonneg_left (hfs_sq s hs) (hnw_nn s hs))
    rw [intervalIntegral.integral_mul_const, hnw_int, hdw0] at hm
    have h1 : (2 - dw (-ℓ_eff)) * (ℓ_eff * I_df) ≤ 2 * (ℓ_eff * I_df) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hℓ.le hIdf_nn)
    have h2 : 2 * (ℓ_eff * I_df) ≤ (2 * ℓ_eff + 8 * (1 + θ)) * I_df := by
      nlinarith [hθ0, hIdf_nn]
    linarith
  · -- Super-Manning case: dw(-ℓ_eff) < 0
    have hdw_cont : ContinuousOn dw (Set.Icc (-ℓ_eff) 0) :=
      fun s hs => (hdw s hs).continuousAt.continuousWithinAt
    have h0_mem : (0 : ℝ) ∈ Set.Icc (dw (-ℓ_eff)) (dw 0) :=
      ⟨hdw_neg.le, by rw [hdw0]; norm_num⟩
    obtain ⟨s_m, hsm_mem, hdw_sm⟩ :=
      intermediate_value_Icc (by linarith : -ℓ_eff ≤ 0) hdw_cont h0_mem
    have hsm_gt : -ℓ_eff < s_m := by
      rcases eq_or_lt_of_le hsm_mem.1 with heq | hlt
      · exfalso; rw [← heq] at hdw_sm; linarith
      · exact hlt
    have hcont_nwf : ContinuousOn (fun s => nw s * (f s) ^ 2) (Set.Icc (-ℓ_eff) 0) :=
      hnw_cont.mul (hf_cont.pow 2).continuousOn
    have hsub_l : Set.Icc (-ℓ_eff) s_m ⊆ Set.Icc (-ℓ_eff) 0 :=
      fun s hs => ⟨hs.1, hs.2.trans hsm_mem.2⟩
    have hsub_r : Set.Icc s_m 0 ⊆ Set.Icc (-ℓ_eff) 0 :=
      fun s hs => ⟨hsm_mem.1.trans hs.1, hs.2⟩
    have hii_l : IntervalIntegrable (fun s => nw s * (f s) ^ 2) volume (-ℓ_eff) s_m :=
      ContinuousOn.intervalIntegrable_of_Icc hsm_gt.le (hcont_nwf.mono hsub_l)
    have hii_r : IntervalIntegrable (fun s => nw s * (f s) ^ 2) volume s_m 0 :=
      ContinuousOn.intervalIntegrable_of_Icc hsm_mem.2 (hcont_nwf.mono hsub_r)
    have hadj := intervalIntegral.integral_add_adjacent_intervals hii_l hii_r
    have hleft_le : (∫ s in (-ℓ_eff)..s_m, nw s * (f s) ^ 2) ≤ 8 * (1 + θ) * I_df := by
      have hl1 := thm4b_super_manning_left ℓ_eff s_m θ hsm_gt hsm_mem.2 hθ0
        w dw nw hw hdw hnw_bounds hnw_cont hdw_sm f hf hf_zero
      have hl2 : (∫ s in (-ℓ_eff)..s_m, (deriv f s) ^ 2) ≤ I_df :=
        intervalIntegral.integral_mono_interval le_rfl hsm_gt.le hsm_mem.2
          (Eventually.of_forall (fun s => sq_nonneg (deriv f s)))
          ((hdf_cont.pow 2).intervalIntegrable (-ℓ_eff) 0)
      exact hl1.trans (mul_le_mul_of_nonneg_left hl2 (by linarith))
    have hright_le : (∫ s in s_m..(0 : ℝ), nw s * (f s) ^ 2) ≤ 2 * ℓ_eff * I_df := by
      have hnw_r_cont : ContinuousOn nw (Set.Icc s_m 0) := hnw_cont.mono hsub_r
      have hnw_r_int : ∫ s in s_m..(0 : ℝ), nw s = dw 0 - dw s_m :=
        ftc_of_le hsm_mem.2 (fun s hs => hdw s (hsub_r hs)) hnw_r_cont
      have hnw_r_ii : IntervalIntegrable nw volume s_m 0 :=
        ContinuousOn.intervalIntegrable_of_Icc hsm_mem.2 hnw_r_cont
      have hm := intervalIntegral.integral_mono_on hsm_mem.2 hii_r
        (hnw_r_ii.mul_const (ℓ_eff * I_df))
        (fun s hs => mul_le_mul_of_nonneg_left (hfs_sq s (hsub_r hs)) (hnw_nn s (hsub_r hs)))
      rw [intervalIntegral.integral_mul_const, hnw_r_int, hdw0, hdw_sm, sub_zero] at hm
      linarith
    linarith [hadj, hleft_le, hright_le]

private lemma tendsto_etaMax_atTop : Tendsto etaMax atTop (nhds 1) := by
  have h_sqrt_top : Tendsto (fun β : ℝ => Real.sqrt (1 + β) + 1) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro M
    rw [Filter.eventually_atTop]
    refine ⟨max 0 (M ^ 2), fun β hβ => ?_⟩
    have hβM : M ^ 2 ≤ 1 + β := by linarith [le_trans (le_max_right 0 (M ^ 2)) hβ]
    rcases le_or_gt M 0 with hM | hM
    · linarith [Real.sqrt_nonneg (1 + β)]
    · have h1 : M ≤ Real.sqrt (1 + β) := by
        calc M = Real.sqrt (M ^ 2) := (Real.sqrt_sq hM.le).symm
          _ ≤ Real.sqrt (1 + β) := Real.sqrt_le_sqrt hβM
      linarith
  have h_inv_zero : Tendsto (fun β : ℝ => (Real.sqrt (1 + β) + 1)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp h_sqrt_top
  have h_lim : Tendsto (fun β : ℝ => 1 - 2 * (Real.sqrt (1 + β) + 1)⁻¹) atTop (nhds 1) := by
    have h1 : Tendsto (fun β : ℝ => 1 - 2 * (Real.sqrt (1 + β) + 1)⁻¹) atTop
        (nhds (1 - 2 * (0 : ℝ))) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul h_inv_zero)
    simpa using h1
  refine Tendsto.congr (fun β => ?_) h_lim
  unfold etaMax
  have hpos : 0 < Real.sqrt (1 + β) + 1 := by linarith [Real.sqrt_nonneg (1 + β)]
  rw [eq_comm, div_eq_iff hpos.ne', eq_comm]
  calc (1 - 2 * (Real.sqrt (1 + β) + 1)⁻¹) * (Real.sqrt (1 + β) + 1)
      = (Real.sqrt (1 + β) + 1) - 2 * ((Real.sqrt (1 + β) + 1)⁻¹ * (Real.sqrt (1 + β) + 1)) := by
        ring
    _ = (Real.sqrt (1 + β) + 1) - 2 * 1 := by rw [inv_mul_cancel₀ hpos.ne']
    _ = Real.sqrt (1 + β) - 1 := by ring

set_option maxHeartbeats 400000 in
private lemma thm4b_part5 (a_eff R ξ p : ℝ) (n : ℝ → ℝ)
    (ha_eff : 0 < a_eff) (haR : a_eff < R) (hξ : 0 < ξ) (hp : 0 < p)
    (hn_cont : ContinuousOn n (Set.Icc a_eff R))
    (hn_nn : ∀ r ∈ Set.Icc a_eff R, 0 ≤ n r)
    (hn_int : (∫ r in a_eff..R, r * n r) = 2 * ξ) :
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
      Tendsto (fun a => etaMax (β_EK_lb a)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  dsimp only
  set uP := fun a r : ℝ => (R ^ 2 / 2) * Real.log (r / a) - (r ^ 2 - a ^ 2) / 4
  set L11 := fun a : ℝ => ∫ r in a..R, r * uP a r
  set L12 := fun a : ℝ => ∫ r in a_eff..R, r * n r * uP a r
  set E_outer := ∫ r in a_eff..R,
    (1 / r) * ((∫ τ in r..R, τ * n τ) - (2 * ξ / R ^ 2) * (R ^ 2 - r ^ 2)) ^ 2
  set BA_ub := fun a : ℝ => (ξ ^ 2 * (a_eff ^ 4 - a ^ 4)) / R ^ 4 + E_outer
  set β_EK_lb := fun a : ℝ =>
    ((p / 2) * ((L12 a) ^ 2 / L11 a)) / (2 * ξ + (p / 2) * BA_ub a)
  have hR_pos : 0 < R := lt_trans ha_eff haR
  have hE_nn : 0 ≤ E_outer := by
    refine intervalIntegral.integral_nonneg haR.le (fun r hr => ?_)
    have hr_pos : 0 < r := lt_of_lt_of_le ha_eff hr.1
    exact mul_nonneg (by positivity) (sq_nonneg _)
  set D_max := 2 * ξ + (p / 2) * (ξ ^ 2 * a_eff ^ 4 / R ^ 4 + E_outer)
  have hDmax_pos : 0 < D_max := by dsimp only [D_max]; positivity
  set K_log := max 2 (2 * Real.log (R / a_eff))
  have hKlog_ge2 : 2 ≤ K_log := le_max_left _ _
  have hKlog_pos : 0 < K_log := by linarith
  set c₁ := (p * ξ ^ 2) / (4 * D_max)
  set c₂ := 8 * p * ξ
  set δ := a_eff * Real.exp (-K_log)
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; positivity
  have hc₂_pos : 0 < c₂ := by dsimp only [c₂]; positivity
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_lt_aeff : δ < a_eff := by
    have hexp_lt1 : Real.exp (-K_log) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    dsimp only [δ]
    nlinarith [ha_eff, hexp_lt1]
  have hlog_Raeff_nn : 0 ≤ Real.log (R / a_eff) :=
    Real.log_nonneg ((one_le_div ha_eff).mpr haR.le)
  have h_main_bounds : ∀ a : ℝ, 0 < a → a < δ →
      c₁ * Real.log (a_eff / a) ≤ β_EK_lb a ∧ β_EK_lb a ≤ c₂ * Real.log (a_eff / a) := by
    intro a ha0 haδ
    have ha_lt_aeff : a < a_eff := lt_trans haδ hδ_lt_aeff
    have ha_lt_R : a < R := lt_trans ha_lt_aeff haR
    set L := Real.log (a_eff / a)
    have hK_lt_L : K_log < L := by
      dsimp only [L]
      rw [Real.lt_log_iff_exp_lt (div_pos ha_eff ha0), lt_div_iff₀ ha0]
      have hmul := mul_lt_mul_of_pos_right haδ (Real.exp_pos K_log)
      dsimp only [δ] at hmul
      have hexp_cancel : (a_eff * Real.exp (-K_log)) * Real.exp K_log = a_eff := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      linarith
    have hL_gt2 : 2 < L := lt_of_le_of_lt hKlog_ge2 hK_lt_L
    have hL_gt_2log : 2 * Real.log (R / a_eff) < L :=
      lt_of_le_of_lt (le_max_right _ _) hK_lt_L
    have hL_pos : 0 < L := by linarith
    -- Compute and bound L11 a
    have hlog_cont_aR : ContinuousOn (fun r : ℝ => Real.log (r / a)) (Set.Icc a R) := by
      have hc1 : ContinuousOn (fun r : ℝ => Real.log r - Real.log a) (Set.Icc a R) :=
        fun r hr => ((Real.hasDerivAt_log (lt_of_lt_of_le ha0 hr.1).ne').sub_const
          (Real.log a)).continuousAt.continuousWithinAt
      exact hc1.congr (fun r hr => Real.log_div (lt_of_lt_of_le ha0 hr.1).ne' ha0.ne')
    have huP_cont_aR : ContinuousOn (uP a) (Set.Icc a R) := by
      dsimp only [uP]
      exact (continuousOn_const.mul hlog_cont_aR).sub
        (((continuous_id.pow 2).sub continuous_const).div_const 4).continuousOn
    have hL11_val : L11 a =
        (R ^ 4 / 4) * (Real.log R - Real.log a) -
          (3 * R ^ 4 - 4 * a ^ 2 * R ^ 2 + a ^ 4) / 16 := by
      let G := fun r : ℝ =>
        (R ^ 2 / 4) * r ^ 2 * (Real.log r - Real.log a) -
          (R ^ 2 / 8) * r ^ 2 - (1 / 16 : ℝ) * r ^ 4 + (a ^ 2 / 8) * r ^ 2
      have hG_d : ∀ r ∈ Set.Icc a R, HasDerivAt G (r * uP a r) r := by
        intro r hr
        have hr_pos : 0 < r := lt_of_lt_of_le ha0 hr.1
        have hd_r2 := ((hasDerivAt_id' r).fun_pow 2).const_mul (R ^ 2 / 4)
        have hd_log := (Real.hasDerivAt_log hr_pos.ne').sub_const (Real.log a)
        have hd_p1 := hd_r2.fun_mul hd_log
        have hd_p2 := ((hasDerivAt_id' r).fun_pow 2).const_mul (R ^ 2 / 8)
        have hd_p3 := ((hasDerivAt_id' r).fun_pow 4).const_mul (1 / 16 : ℝ)
        have hd_p4 := ((hasDerivAt_id' r).fun_pow 2).const_mul (a ^ 2 / 8)
        have hd := ((hd_p1.fun_sub hd_p2).fun_sub hd_p3).fun_add hd_p4
        have hrr : ((R ^ 2 / 4) * r ^ 2) * r⁻¹ = (R ^ 2 / 4) * r := by
          calc ((R ^ 2 / 4) * r ^ 2) * r⁻¹ = (R ^ 2 / 4) * r * (r * r⁻¹) := by ring
            _ = (R ^ 2 / 4) * r * 1 := by rw [mul_inv_cancel₀ hr_pos.ne']
            _ = (R ^ 2 / 4) * r := mul_one _
        have hlog_eq : Real.log r - Real.log a = Real.log (r / a) :=
          (Real.log_div hr_pos.ne' ha0.ne').symm
        have heq : (((R ^ 2 / 4) * (↑(2 : ℕ) * r ^ (2 - 1) * 1)) * (Real.log r - Real.log a) +
              ((R ^ 2 / 4) * r ^ 2) * r⁻¹ -
            (R ^ 2 / 8) * (↑(2 : ℕ) * r ^ (2 - 1) * 1) -
            (1 / 16 : ℝ) * (↑(4 : ℕ) * r ^ (4 - 1) * 1)) +
            (a ^ 2 / 8) * (↑(2 : ℕ) * r ^ (2 - 1) * 1) = r * uP a r := by
          rw [hrr, hlog_eq]
          dsimp only [uP]
          norm_num
          ring
        rwa [heq] at hd
      dsimp only [L11]
      rw [ftc_of_le ha_lt_R.le hG_d (continuousOn_id.mul huP_cont_aR)]
      dsimp only [G]
      ring
    have hlog_Ra : Real.log R - Real.log a = L + Real.log (R / a_eff) := by
      dsimp only [L]
      rw [Real.log_div ha_eff.ne' ha0.ne', Real.log_div hR_pos.ne' ha_eff.ne']
      ring
    have hpoly_bounds : 0 ≤ 3 * R ^ 4 - 4 * a ^ 2 * R ^ 2 + a ^ 4 ∧
        3 * R ^ 4 - 4 * a ^ 2 * R ^ 2 + a ^ 4 ≤ 3 * R ^ 4 := by
      have ha2R2 : a ^ 2 ≤ R ^ 2 := by nlinarith [ha0, ha_lt_R]
      constructor
      · have hid : 3 * R ^ 4 - 4 * a ^ 2 * R ^ 2 + a ^ 4 =
            (R ^ 2 - a ^ 2) * (3 * R ^ 2 - a ^ 2) := by ring
        rw [hid]
        exact mul_nonneg (by linarith) (by linarith [sq_nonneg R])
      · have hid : 3 * R ^ 4 - (3 * R ^ 4 - 4 * a ^ 2 * R ^ 2 + a ^ 4) =
            a ^ 2 * (4 * R ^ 2 - a ^ 2) := by ring
        nlinarith [sq_pos_of_pos ha0, ha2R2]
    have hL11_lo : (R ^ 4 / 8) * L ≤ L11 a := by
      rw [hL11_val, hlog_Ra]
      nlinarith [hpoly_bounds.2, hlog_Raeff_nn, hL_gt2, pow_pos hR_pos 4]
    have hL11_hi : L11 a ≤ (R ^ 4 / 2) * L := by
      rw [hL11_val, hlog_Ra]
      nlinarith [hpoly_bounds.1, hlog_Raeff_nn, hL_gt_2log, pow_pos hR_pos 4]
    have hL11_pos : 0 < L11 a := lt_of_lt_of_le (by positivity) hL11_lo
    -- Bound L12 a
    have hrn_cont : ContinuousOn (fun r : ℝ => r * n r) (Set.Icc a_eff R) :=
      continuousOn_id.mul hn_cont
    have hrn_ii : IntervalIntegrable (fun r : ℝ => r * n r) volume a_eff R :=
      ContinuousOn.intervalIntegrable_of_Icc haR.le hrn_cont
    have hsub_aeff : Set.Icc a_eff R ⊆ Set.Icc a R :=
      fun r hr => ⟨ha_lt_aeff.le.trans hr.1, hr.2⟩
    have hrnuP_ii : IntervalIntegrable (fun r : ℝ => r * n r * uP a r) volume a_eff R :=
      ContinuousOn.intervalIntegrable_of_Icc haR.le (hrn_cont.mul (huP_cont_aR.mono hsub_aeff))
    have huP_bounds : ∀ r ∈ Set.Icc a_eff R,
        (R ^ 2 / 2) * L - R ^ 2 / 4 ≤ uP a r ∧
        uP a r ≤ (R ^ 2 / 2) * L + (R ^ 2 / 2) * Real.log (R / a_eff) + R ^ 2 / 4 := by
      intro r hr
      have hr_pos : 0 < r := lt_of_lt_of_le ha_eff hr.1
      have hlog_split : Real.log (r / a) = L + Real.log (r / a_eff) := by
        dsimp only [L]
        rw [Real.log_div hr_pos.ne' ha0.ne', Real.log_div ha_eff.ne' ha0.ne',
          Real.log_div hr_pos.ne' ha_eff.ne']
        ring
      have hlog_lo : 0 ≤ Real.log (r / a_eff) :=
        Real.log_nonneg ((one_le_div ha_eff).mpr hr.1)
      have hlog_hi : Real.log (r / a_eff) ≤ Real.log (R / a_eff) := by
        refine Real.log_le_log (div_pos hr_pos ha_eff) ?_
        exact div_le_div_of_nonneg_right hr.2 ha_eff.le
      have hr2_bounds : -(R ^ 2 / 4) ≤ -(r ^ 2 - a ^ 2) / 4 ∧
          -(r ^ 2 - a ^ 2) / 4 ≤ R ^ 2 / 4 := by
        constructor <;> nlinarith [hr.1, hr.2, ha0, ha_lt_aeff, haR]
      dsimp only [uP]
      rw [hlog_split]
      constructor <;> nlinarith [sq_pos_of_pos hR_pos, hlog_lo, hlog_hi, hr2_bounds.1, hr2_bounds.2]
    have hL12_lo : (1 / 2 : ℝ) * R ^ 2 * ξ * L ≤ L12 a := by
      have hm := intervalIntegral.integral_mono_on haR.le
        (hrn_ii.mul_const ((R ^ 2 / 2) * L - R ^ 2 / 4)) hrnuP_ii
        (fun r hr => mul_le_mul_of_nonneg_left (huP_bounds r hr).1
          (mul_nonneg (lt_of_lt_of_le ha_eff hr.1).le (hn_nn r hr)))
      rw [intervalIntegral.integral_mul_const, hn_int] at hm
      calc (1 / 2 : ℝ) * R ^ 2 * ξ * L
          = (2 * ξ) * ((R ^ 2 / 4) * L) := by ring
        _ ≤ (2 * ξ) * ((R ^ 2 / 2) * L - R ^ 2 / 4) :=
            mul_le_mul_of_nonneg_left
              (by nlinarith [sq_pos_of_pos hR_pos, hL_gt2]) (by positivity)
        _ ≤ L12 a := hm
    have hL12_hi : L12 a ≤ 2 * R ^ 2 * ξ * L := by
      have hm := intervalIntegral.integral_mono_on haR.le hrnuP_ii
        (hrn_ii.mul_const ((R ^ 2 / 2) * L + (R ^ 2 / 2) * Real.log (R / a_eff) + R ^ 2 / 4))
        (fun r hr => mul_le_mul_of_nonneg_left (huP_bounds r hr).2
          (mul_nonneg (lt_of_lt_of_le ha_eff hr.1).le (hn_nn r hr)))
      rw [intervalIntegral.integral_mul_const, hn_int] at hm
      calc L12 a
          ≤ (2 * ξ) * ((R ^ 2 / 2) * L + (R ^ 2 / 2) * Real.log (R / a_eff) + R ^ 2 / 4) := hm
        _ ≤ (2 * ξ) * (R ^ 2 * L) :=
            mul_le_mul_of_nonneg_left
              (by nlinarith [sq_pos_of_pos hR_pos, hL_gt2, hL_gt_2log]) (by positivity)
        _ = 2 * R ^ 2 * ξ * L := by ring
    have hL12_pos : 0 < L12 a :=
      lt_of_lt_of_le (mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) (sq_pos_of_pos hR_pos)) hξ) hL_pos) hL12_lo
    -- Bound BA_ub a and denominator
    have ha4_bounds : 0 < a ^ 4 ∧ a ^ 4 < a_eff ^ 4 :=
      ⟨pow_pos ha0 4, pow_lt_pow_left₀ ha_lt_aeff ha0.le (by norm_num)⟩
    have hBA_nn : 0 ≤ BA_ub a := by
      dsimp only [BA_ub]
      have h1 : 0 ≤ (ξ ^ 2 * (a_eff ^ 4 - a ^ 4)) / R ^ 4 :=
        div_nonneg (mul_nonneg (sq_nonneg ξ) (by linarith [ha4_bounds.2])) (by positivity)
      linarith
    have hden_lo : 2 * ξ ≤ 2 * ξ + (p / 2) * BA_ub a := by nlinarith [hp, hBA_nn]
    have hden_pos : 0 < 2 * ξ + (p / 2) * BA_ub a := by linarith [hξ]
    have hden_hi : 2 * ξ + (p / 2) * BA_ub a ≤ D_max := by
      dsimp only [D_max, BA_ub]
      have h1 : (ξ ^ 2 * (a_eff ^ 4 - a ^ 4)) / R ^ 4 ≤ ξ ^ 2 * a_eff ^ 4 / R ^ 4 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith [ha4_bounds.1]) (sq_nonneg ξ))
          (by positivity)
      nlinarith [hp, h1]
    -- Bound (L12 a)^2 / L11 a and β_EK_lb a
    have hratio_lo : (1 / 2 : ℝ) * ξ ^ 2 * L ≤ (L12 a) ^ 2 / L11 a := by
      rw [le_div_iff₀ hL11_pos]
      calc ((1 / 2 : ℝ) * ξ ^ 2 * L) * L11 a
          ≤ ((1 / 2 : ℝ) * ξ ^ 2 * L) * ((R ^ 4 / 2) * L) :=
            mul_le_mul_of_nonneg_left hL11_hi (by positivity)
        _ = ((1 / 2 : ℝ) * R ^ 2 * ξ * L) ^ 2 := by ring
        _ ≤ (L12 a) ^ 2 := pow_le_pow_left₀ (by positivity) hL12_lo 2
    have hratio_hi : (L12 a) ^ 2 / L11 a ≤ 32 * ξ ^ 2 * L := by
      rw [div_le_iff₀ hL11_pos]
      calc (L12 a) ^ 2 ≤ (2 * R ^ 2 * ξ * L) ^ 2 :=
            pow_le_pow_left₀ hL12_pos.le hL12_hi 2
        _ = (32 * ξ ^ 2 * L) * ((R ^ 4 / 8) * L) := by ring
        _ ≤ (32 * ξ ^ 2 * L) * L11 a :=
            mul_le_mul_of_nonneg_left hL11_lo (by positivity)
    constructor
    · dsimp only [β_EK_lb]
      rw [le_div_iff₀ hden_pos]
      have hc₁D : c₁ * D_max = (p * ξ ^ 2) / 4 := by
        dsimp only [c₁]
        rw [div_mul_eq_mul_div]
        apply div_eq_div_of_mul_eq (by positivity) (by norm_num)
        ring
      calc (c₁ * L) * (2 * ξ + (p / 2) * BA_ub a)
          ≤ (c₁ * L) * D_max :=
            mul_le_mul_of_nonneg_left hden_hi (by positivity)
        _ = ((c₁ * D_max) * L) := by ring
        _ = (p / 2) * ((1 / 2 : ℝ) * ξ ^ 2 * L) := by rw [hc₁D]; ring
        _ ≤ (p / 2) * ((L12 a) ^ 2 / L11 a) :=
            mul_le_mul_of_nonneg_left hratio_lo (by positivity)
    · dsimp only [β_EK_lb]
      rw [div_le_iff₀ hden_pos]
      calc (p / 2) * ((L12 a) ^ 2 / L11 a)
          ≤ (p / 2) * (32 * ξ ^ 2 * L) :=
            mul_le_mul_of_nonneg_left hratio_hi (by positivity)
        _ = (c₂ * L) * (2 * ξ) := by dsimp only [c₂]; ring
        _ ≤ (c₂ * L) * (2 * ξ + (p / 2) * BA_ub a) :=
            mul_le_mul_of_nonneg_left hden_lo (by positivity)
  -- Limits as a → 0⁺
  have hlog_top : Tendsto (fun a : ℝ => c₁ * Real.log (a_eff / a))
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    have h1 : Tendsto (fun a : ℝ => a_eff * a⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
      tendsto_inv_nhdsGT_zero.const_mul_atTop ha_eff
    have h2 : Tendsto (fun a : ℝ => a_eff / a) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
      Tendsto.congr (fun a => (div_eq_mul_inv a_eff a).symm) h1
    exact (Real.tendsto_log_atTop.comp h2).const_mul_atTop hc₁_pos
  have hβ_top : Tendsto β_EK_lb (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    refine tendsto_atTop_mono' (nhdsWithin 0 (Set.Ioi 0)) ?_ hlog_top
    exact eventually_of_mem (Ioo_mem_nhdsGT hδ_pos)
      (fun a ha => (h_main_bounds a ha.1 ha.2).1)
  have heta_lim : Tendsto (fun a => etaMax (β_EK_lb a))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
    tendsto_etaMax_atTop.comp hβ_top
  exact ⟨c₁, c₂, δ, hc₁_pos, hc₂_pos, hδ_pos, hδ_lt_aeff, h_main_bounds, hβ_top, heta_lim⟩

/-! ## Headline Theorems -/

theorem theorem_4a_navier_slip_proof :
    (∀ {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (I : NavierSlip3DInputs d Ω),
      let b_eff := (I.b⁻¹ - I.κ_max)⁻¹
      0 < b_eff ∧
      ∫ x in Ω, I.W_PB x * ‖I.u x‖ ^ 2 ≤ (I.Λ0_scal + b_eff * I.S_eff) * I.Φ_slip_dimless) ∧
    (∀ b : ℝ, 0 < b → (b⁻¹ - 0)⁻¹ = b) ∧
    (∀ t : ℝ, 0 ≤ t → Real.cosh t - 1 ≤ Real.sinh t) ∧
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
          |β_EK_lb / (p * B * θ * Real.tan θ) - 1| < ε) := by
  refine ⟨fun Ω I => thm4a_part1 Ω I, ?_, ?_, thm4a_part4, thm4a_part5⟩
  · intro b _hb
    simp
  · intro t ht
    rw [Real.cosh_eq, Real.sinh_eq]
    have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith

theorem theorem_4b_bikerman_steric_proof :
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
        a_ion ^ 3 / (2 * Real.pi * z_c ^ 2 * ℓ_B * a ^ 2 * (1 + ℓ) ^ 2)) := by
  refine ⟨fun Ω c_max lam1_stokes lam1_dir => thm4b_part1 Ω c_max lam1_stokes lam1_dir,
    thm4b_part2, thm4b_part3, thm4b_part4, thm4b_part5, ?_⟩
  intro a_ion z_c ℓ_B a ℓ _hzc _hℓB _ha _h1ℓ
  calc (a_ion ^ 3 / (4 * Real.pi * z_c ^ 2 * ℓ_B)) * (2 / (a ^ 2 * (1 + ℓ) ^ 2))
      = (2 * a_ion ^ 3) / (2 * (2 * Real.pi * z_c ^ 2 * ℓ_B * a ^ 2 * (1 + ℓ) ^ 2)) := by
        rw [div_mul_div_comm]
        have hnum : a_ion ^ 3 * 2 = 2 * a_ion ^ 3 := by ring
        have hden : (4 * Real.pi * z_c ^ 2 * ℓ_B) * (a ^ 2 * (1 + ℓ) ^ 2) =
            2 * (2 * Real.pi * z_c ^ 2 * ℓ_B * a ^ 2 * (1 + ℓ) ^ 2) := by ring
        rw [hnum, hden]
    _ = a_ion ^ 3 / (2 * Real.pi * z_c ^ 2 * ℓ_B * a ^ 2 * (1 + ℓ) ^ 2) :=
        mul_div_mul_left _ _ (by norm_num)

end ElectrokineticTransportLaw.Proofs.Thm4SlipSteric
