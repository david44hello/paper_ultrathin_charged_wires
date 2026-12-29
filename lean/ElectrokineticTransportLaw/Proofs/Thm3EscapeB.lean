-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ElectrokineticTransportLaw.ChallengeDefs
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Tactic

@[expose] public section

namespace ElectrokineticTransportLaw.Proofs.Thm3EscapeB

open MeasureTheory Filter Topology

private lemma kuwabara_q_basic {a R : ℝ} (ha : 0 < a) (haR : a < R)
    (hℓ4 : 4 ≤ Real.log (R / a)) :
    let ℓ := Real.log (R / a)
    let q := 3 * a * ℓ - 2 * a * Real.log ℓ
    0 < R ∧ 0 < ℓ ∧ 0 ≤ Real.log ℓ ∧ Real.log ℓ < ℓ / 2 ∧
    2 * a * ℓ ≤ q ∧ q ≤ 3 * a * ℓ ∧ 0 < q ∧
    Real.exp ℓ = R / a ∧ a * Real.exp ℓ = R ∧
    a ≤ q / 8 ∧ q / 8 ≤ q ∧ q ≤ R ∧
    a * ℓ ≤ R ∧ 4 * a ≤ R ∧ a * ℓ ^ 2 ≤ 2 * R ∧ a * ℓ ^ 4 ≤ 64 * R := by
  intro ℓ q
  have hR : 0 < R := ha.trans haR
  have hℓ_pos : 0 < ℓ := by linarith
  have hlogℓ_nn : 0 ≤ Real.log ℓ := Real.log_nonneg (by linarith)
  have h_quad_half : 1 + ℓ / 2 + (ℓ / 2) ^ 2 / 2 ≤ Real.exp (ℓ / 2) :=
    Real.quadratic_le_exp_of_nonneg (by linarith)
  have hlogℓ_lt : Real.log ℓ < ℓ / 2 := by
    have h_lt : ℓ < 1 + ℓ / 2 + (ℓ / 2) ^ 2 / 2 := by
      have hsq : 0 ≤ (ℓ - 2) ^ 2 := sq_nonneg (ℓ - 2)
      have hid : (1 + ℓ / 2 + (ℓ / 2) ^ 2 / 2) - ℓ = (ℓ - 2) ^ 2 / 8 + 1 / 2 := by ring
      linarith
    have h_exp : Real.exp (Real.log ℓ) < Real.exp (ℓ / 2) := by
      rw [Real.exp_log hℓ_pos]
      exact h_lt.trans_le h_quad_half
    exact Real.exp_lt_exp.mp h_exp
  have hq_lo : 2 * a * ℓ ≤ q := by
    have h1 : 0 ≤ a * (ℓ - 2 * Real.log ℓ) := mul_nonneg ha.le (by linarith)
    have h2 : q - 2 * a * ℓ = a * (ℓ - 2 * Real.log ℓ) := by dsimp only [q]; ring
    linarith
  have hq_hi : q ≤ 3 * a * ℓ := by
    have h1 : 0 ≤ 2 * a * Real.log ℓ := by positivity
    have h2 : 3 * a * ℓ - q = 2 * a * Real.log ℓ := by dsimp only [q]; ring
    linarith
  have hq_pos : 0 < q := by
    have h1 : 0 < 2 * a * ℓ := by positivity
    linarith
  have hexpℓ : Real.exp ℓ = R / a := Real.exp_log (div_pos hR ha)
  have ha_expℓ : a * Real.exp ℓ = R := by
    rw [hexpℓ]
    field
  have ha_q8 : a ≤ q / 8 := by
    have h1 : 0 ≤ 2 * a * (ℓ - 4) := mul_nonneg (by positivity) (by linarith)
    have h2 : 2 * a * ℓ - 8 * a = 2 * a * (ℓ - 4) := by ring
    linarith
  have hq8_q : q / 8 ≤ q := by linarith
  have h_quad_full : 1 + ℓ + ℓ ^ 2 / 2 ≤ Real.exp ℓ :=
    Real.quadratic_le_exp_of_nonneg hℓ_pos.le
  have hq_le_R : q ≤ R := by
    have h3l : 3 * ℓ ≤ Real.exp ℓ := by
      have h1 : 0 ≤ (ℓ - 4) * ℓ := mul_nonneg (by linarith) hℓ_pos.le
      have h2 : (1 + ℓ + ℓ ^ 2 / 2) - 3 * ℓ = 1 + ((ℓ - 4) * ℓ) / 2 := by ring
      linarith
    calc q ≤ 3 * a * ℓ := hq_hi
      _ = a * (3 * ℓ) := by ring
      _ ≤ a * Real.exp ℓ := mul_le_mul_of_nonneg_left h3l ha.le
      _ = R := ha_expℓ
  have hal_le_R : a * ℓ ≤ R := by
    have h1 : 0 < a * ℓ := by positivity
    have h2 : 2 * a * ℓ = 2 * (a * ℓ) := by ring
    linarith
  have h4a_le_R : 4 * a ≤ R := by
    calc 4 * a = a * 4 := by ring
      _ ≤ a * ℓ := mul_le_mul_of_nonneg_left hℓ4 ha.le
      _ ≤ R := hal_le_R
  have hal2_le_2R : a * ℓ ^ 2 ≤ 2 * R := by
    have hl2 : ℓ ^ 2 / 2 ≤ Real.exp ℓ := by linarith
    calc a * ℓ ^ 2 = 2 * (a * (ℓ ^ 2 / 2)) := by ring
      _ ≤ 2 * (a * Real.exp ℓ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl2 ha.le) (by norm_num)
      _ = 2 * R := by rw [ha_expℓ]
  have hal4_le_64R : a * ℓ ^ 4 ≤ 64 * R := by
    have hl2_8 : ℓ ^ 2 / 8 ≤ Real.exp (ℓ / 2) := by
      have h1 : (ℓ / 2) ^ 2 / 2 = ℓ ^ 2 / 8 := by ring
      linarith
    have hl4_64 : ℓ ^ 4 / 64 ≤ Real.exp ℓ := by
      calc ℓ ^ 4 / 64 = (ℓ ^ 2 / 8) * (ℓ ^ 2 / 8) := by ring
        _ ≤ Real.exp (ℓ / 2) * Real.exp (ℓ / 2) :=
            mul_le_mul hl2_8 hl2_8 (by positivity) (by positivity)
        _ = Real.exp (ℓ / 2 + ℓ / 2) := (Real.exp_add _ _).symm
        _ = Real.exp ℓ := congrArg Real.exp (by ring)
    calc a * ℓ ^ 4 = 64 * (a * (ℓ ^ 4 / 64)) := by ring
      _ ≤ 64 * (a * Real.exp ℓ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl4_64 ha.le) (by norm_num)
      _ = 64 * R := by rw [ha_expℓ]
  exact ⟨hR, hℓ_pos, hlogℓ_nn, hlogℓ_lt, hq_lo, hq_hi, hq_pos, hexpℓ, ha_expℓ,
    ha_q8, hq8_q, hq_le_R, hal_le_R, h4a_le_R, hal2_le_2R, hal4_le_64R⟩

private lemma continuousOn_exp_q_sub_one_mul_sq (q : ℝ) {x y : ℝ} (hx : 0 < x) :
    ContinuousOn (fun r : ℝ => (Real.exp (q / r) - 1) * r ^ 2) (Set.Icc x y) := by
  have hid : ContinuousOn (fun r : ℝ => r) (Set.Icc x y) := continuousOn_id' _
  have hdiv : ContinuousOn (fun r : ℝ => q / r) (Set.Icc x y) :=
    continuousOn_const.div hid (fun r hr => (lt_of_lt_of_le hx hr.1).ne')
  exact ((Real.continuous_exp.comp_continuousOn' hdiv).sub continuousOn_const).mul (hid.pow 2)

private lemma hasDerivAt_inner_majorant {q r : ℝ} (hq : q ≠ 0) (hr : r ≠ 0) :
    HasDerivAt (fun y : ℝ => ((-2 / q) * y ^ 4) * Real.exp (q / y))
      ((2 - 8 * r / q) * r ^ 2 * Real.exp (q / r)) r := by
  have hd1 : HasDerivAt (fun y : ℝ => (-2 / q) * y ^ 4) ((-2 / q) * ((4 : ℝ) * r ^ (4 - 1))) r :=
    (hasDerivAt_pow 4 r).const_mul (-2 / q)
  have hd2 : HasDerivAt (fun y : ℝ => q * y⁻¹) (q * -(r ^ 2)⁻¹) r :=
    (hasDerivAt_inv hr).const_mul q
  have hd3 : HasDerivAt (fun y : ℝ => Real.exp (q / y)) (Real.exp (q / r) * (q * -(r ^ 2)⁻¹)) r := by
    simpa only [div_eq_mul_inv] using hd2.exp
  have hd4 := hd1.fun_mul hd3
  have heq : ((-2 / q) * ((4 : ℝ) * r ^ (4 - 1))) * Real.exp (q / r) +
      ((-2 / q) * r ^ 4) * (Real.exp (q / r) * (q * -(r ^ 2)⁻¹)) =
      (2 - 8 * r / q) * r ^ 2 * Real.exp (q / r) := by
    have hpow : r ^ (4 - 1) = r ^ 3 := rfl
    rw [hpow]
    field
  rwa [heq] at hd4

private lemma step7_conjunct1 :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (a R : ℝ) (v : ℝ → ℝ),
        0 < a → a < R → 4 ≤ Real.log (R / a) →
        let ℓ := Real.log (R / a)
        let q := 3 * a * ℓ - 2 * a * Real.log ℓ
        ContinuousOn v (Set.Icc a R) →
        (∀ r ∈ Set.Icc a R, 0 ≤ v r - v R ∧ v r - v R ≤ q / r) →
        (∫ r in a..R, Real.exp (v r) * r ^ 2) = q →
        ∫ r in a..R, (Real.exp (v r) - Real.exp (v R)) * r ^ 2 ≤
          C₁ * Real.exp (v R) * R ^ 3 / ℓ ^ 3 ∧
        |Real.exp (v R) - 3 * q / R ^ 3| ≤ C₂ * (q / R ^ 3) / ℓ ^ 3 := by
  let C₁ : ℝ := 385 + 216 * Real.exp 8
  let C₂ : ℝ := 6 * (1 + 3 * C₁)
  have hC₁_pos : 0 < C₁ := by dsimp only [C₁]; positivity
  have hC₂_pos : 0 < C₂ := by dsimp only [C₂]; positivity
  refine ⟨C₁, C₂, hC₁_pos, hC₂_pos, ?_⟩
  intro a R v ha haR hℓ4 ℓ q hv_cont hv_bounds hv_int
  obtain ⟨hR, hℓ_pos, _, _, hq_lo, hq_hi, hq_pos, hexpℓ, _,
    ha_q8, hq8_q, hq_le_R, hal_le_R, h4a_le_R, hal2_le_2R, hal4_le_64R⟩ :=
    kuwabara_q_basic ha haR hℓ4
  -- Interval 1: [a, q / 8]
  have hg_int1 : IntervalIntegrable (fun r : ℝ => (Real.exp (q / r) - 1) * r ^ 2)
      volume a (q / 8) :=
    (continuousOn_exp_q_sub_one_mul_sq q ha).intervalIntegrable_of_Icc ha_q8
  let F : ℝ → ℝ := fun r => ((-2 / q) * r ^ 4) * Real.exp (q / r)
  let F' : ℝ → ℝ := fun r => (2 - 8 * r / q) * r ^ 2 * Real.exp (q / r)
  have hF'_cont : ContinuousOn F' (Set.Icc a (q / 8)) := by
    have hid : ContinuousOn (fun r : ℝ => r) (Set.Icc a (q / 8)) := continuousOn_id' _
    have hdiv : ContinuousOn (fun r : ℝ => q / r) (Set.Icc a (q / 8)) :=
      continuousOn_const.div hid (fun r hr => (lt_of_lt_of_le ha hr.1).ne')
    have hexp : ContinuousOn (fun r : ℝ => Real.exp (q / r)) (Set.Icc a (q / 8)) :=
      Real.continuous_exp.comp_continuousOn' hdiv
    have hlin : ContinuousOn (fun r : ℝ => 2 - 8 * r / q) (Set.Icc a (q / 8)) :=
      continuousOn_const.sub ((continuousOn_const.mul hid).div continuousOn_const
        (fun _ _ => hq_pos.ne'))
    exact (hlin.mul (hid.pow 2)).mul hexp
  have hF'_int : IntervalIntegrable F' volume a (q / 8) :=
    hF'_cont.intervalIntegrable_of_Icc ha_q8
  have h_pw1 : ∀ r ∈ Set.Icc a (q / 8), (Real.exp (q / r) - 1) * r ^ 2 ≤ F' r := by
    intro r hr
    have h_lin : 1 ≤ 2 - 8 * r / q := by
      have h8r : 8 * r / q ≤ 1 := (div_le_one₀ hq_pos).mpr (by linarith [hr.2])
      linarith
    calc (Real.exp (q / r) - 1) * r ^ 2
        ≤ Real.exp (q / r) * r ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg r)
      _ = 1 * r ^ 2 * Real.exp (q / r) := by ring
      _ ≤ (2 - 8 * r / q) * r ^ 2 * Real.exp (q / r) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h_lin (sq_nonneg r)) (Real.exp_nonneg _)
  have hFTC1 : ∫ r in a..(q / 8), F' r = F (q / 8) - F a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ hF'_int
    intro r hr
    rw [Set.uIcc_of_le ha_q8] at hr
    exact hasDerivAt_inner_majorant hq_pos.ne' (lt_of_lt_of_le ha hr.1).ne'
  have hFq8_nonpos : F (q / 8) ≤ 0 := by
    dsimp only [F]
    have h1 : -2 / q ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hq_pos.le
    have h2 : 0 ≤ (q / 8) ^ 4 * Real.exp (q / (q / 8)) := by positivity
    calc ((-2 / q) * (q / 8) ^ 4) * Real.exp (q / (q / 8))
        = (-2 / q) * ((q / 8) ^ 4 * Real.exp (q / (q / 8))) := by ring
      _ ≤ 0 * ((q / 8) ^ 4 * Real.exp (q / (q / 8))) := mul_le_mul_of_nonneg_right h1 h2
      _ = 0 := by ring
  have hqa : q / a = (ℓ + ℓ + ℓ) - (Real.log ℓ + Real.log ℓ) := by dsimp only [q]; field
  have hexp_qa : Real.exp (q / a) = R ^ 3 / (a ^ 3 * ℓ ^ 2) := by
    rw [hqa, Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hℓ_pos, hexpℓ]
    field
  have hnegFa : -F a ≤ R ^ 3 / ℓ ^ 3 := by
    dsimp only [F]
    rw [hexp_qa]
    have h_simp : -(((-2 / q) * a ^ 4) * (R ^ 3 / (a ^ 3 * ℓ ^ 2))) =
        (2 * a * R ^ 3) / (q * ℓ ^ 2) := by field
    rw [h_simp, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (2 * a * R ^ 3) * ℓ ^ 3 = (R ^ 3 * ℓ ^ 2) * (2 * a * ℓ) := by ring
      _ ≤ (R ^ 3 * ℓ ^ 2) * q := mul_le_mul_of_nonneg_left hq_lo (by positivity)
      _ = R ^ 3 * (q * ℓ ^ 2) := by ring
  have hI1 : ∫ r in a..(q / 8), (Real.exp (q / r) - 1) * r ^ 2 ≤ R ^ 3 / ℓ ^ 3 := by
    have hm := intervalIntegral.integral_mono_on ha_q8 hg_int1 hF'_int h_pw1
    linarith
  -- Interval 2: [q / 8, q]
  have hq8_pos : 0 < q / 8 := by positivity
  have hg_int2 : IntervalIntegrable (fun r : ℝ => (Real.exp (q / r) - 1) * r ^ 2)
      volume (q / 8) q :=
    (continuousOn_exp_q_sub_one_mul_sq q hq8_pos).intervalIntegrable_of_Icc hq8_q
  have h_pw2 : ∀ r ∈ Set.Icc (q / 8) q,
      (Real.exp (q / r) - 1) * r ^ 2 ≤ Real.exp 8 * q ^ 2 := by
    intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le hq8_pos hr.1
    have hqr_le : q / r ≤ 8 := by
      rw [div_le_iff₀ hr_pos]
      linarith [hr.1]
    have hexp_le : Real.exp (q / r) - 1 ≤ Real.exp 8 := by
      have h1 : Real.exp (q / r) ≤ Real.exp 8 := Real.exp_le_exp_of_le hqr_le
      linarith
    have hsq_le : r ^ 2 ≤ q ^ 2 := by
      calc r ^ 2 = r * r := sq r
        _ ≤ q * q := mul_le_mul hr.2 hr.2 hr_pos.le hq_pos.le
        _ = q ^ 2 := (sq q).symm
    exact mul_le_mul hexp_le hsq_le (sq_nonneg r) (Real.exp_nonneg 8)
  have hI2 : ∫ r in (q / 8)..q, (Real.exp (q / r) - 1) * r ^ 2 ≤
      216 * Real.exp 8 * R ^ 3 / ℓ ^ 3 := by
    have hm := intervalIntegral.integral_mono_on hq8_q hg_int2
      (continuousOn_const.intervalIntegrable_of_Icc hq8_q) h_pw2
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    have hstep1 : (q - q / 8) * (Real.exp 8 * q ^ 2) ≤ Real.exp 8 * q ^ 3 := by
      have hdiff : (Real.exp 8 * q ^ 3) - (q - q / 8) * (Real.exp 8 * q ^ 2) =
          (1 / 8) * (Real.exp 8 * q ^ 3) := by ring
      have hpos : 0 ≤ Real.exp 8 * q ^ 3 := by positivity
      linarith
    have hq3 : q ^ 3 ≤ 27 * a ^ 3 * ℓ ^ 3 := by
      have h3al_nn : 0 ≤ 3 * a * ℓ := by positivity
      have hq2 : q * q ≤ (3 * a * ℓ) * (3 * a * ℓ) :=
        mul_le_mul hq_hi hq_hi hq_pos.le h3al_nn
      calc q ^ 3 = (q * q) * q := by ring
        _ ≤ ((3 * a * ℓ) * (3 * a * ℓ)) * (3 * a * ℓ) :=
            mul_le_mul hq2 hq_hi hq_pos.le (by positivity)
        _ = 27 * a ^ 3 * ℓ ^ 3 := by ring
    have hal6 : a ^ 3 * ℓ ^ 6 ≤ 8 * R ^ 3 := by
      have h1 : 0 ≤ a * ℓ ^ 2 := by positivity
      have h2 : 0 ≤ 2 * R := by positivity
      have hsq2 : (a * ℓ ^ 2) * (a * ℓ ^ 2) ≤ (2 * R) * (2 * R) :=
        mul_le_mul hal2_le_2R hal2_le_2R h1 h2
      calc a ^ 3 * ℓ ^ 6 = ((a * ℓ ^ 2) * (a * ℓ ^ 2)) * (a * ℓ ^ 2) := by ring
        _ ≤ ((2 * R) * (2 * R)) * (2 * R) := mul_le_mul hsq2 hal2_le_2R h1 (by positivity)
        _ = 8 * R ^ 3 := by ring
    have hstep2 : Real.exp 8 * q ^ 3 ≤ 216 * Real.exp 8 * R ^ 3 / ℓ ^ 3 := by
      rw [le_div_iff₀ (by positivity)]
      calc (Real.exp 8 * q ^ 3) * ℓ ^ 3
          ≤ (Real.exp 8 * (27 * a ^ 3 * ℓ ^ 3)) * ℓ ^ 3 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hq3 (Real.exp_nonneg 8)) (by positivity)
        _ = (27 * Real.exp 8) * (a ^ 3 * ℓ ^ 6) := by ring
        _ ≤ (27 * Real.exp 8) * (8 * R ^ 3) :=
            mul_le_mul_of_nonneg_left hal6 (by positivity)
        _ = 216 * Real.exp 8 * R ^ 3 := by ring
    exact hm.trans (hstep1.trans hstep2)
  -- Interval 3: [q, R]
  have hg_int3 : IntervalIntegrable (fun r : ℝ => (Real.exp (q / r) - 1) * r ^ 2) volume q R :=
    (continuousOn_exp_q_sub_one_mul_sq q hq_pos).intervalIntegrable_of_Icc hq_le_R
  have h_pw3 : ∀ r ∈ Set.Icc q R, (Real.exp (q / r) - 1) * r ^ 2 ≤ 2 * q * R := by
    intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le hq_pos hr.1
    have hqr_nn : 0 ≤ q / r := by positivity
    have hqr_le1 : q / r ≤ 1 := (div_le_one₀ hr_pos).mpr hr.1
    have habs_qr : |q / r| ≤ 1 := by rwa [abs_of_nonneg hqr_nn]
    have hexp_le : Real.exp (q / r) - 1 ≤ 2 * (q / r) := by
      have h1 := Real.abs_exp_sub_one_le habs_qr
      rw [abs_of_nonneg hqr_nn] at h1
      exact (le_abs_self _).trans h1
    calc (Real.exp (q / r) - 1) * r ^ 2
        ≤ (2 * (q / r)) * r ^ 2 := mul_le_mul_of_nonneg_right hexp_le (sq_nonneg r)
      _ = (2 * q) * r := by field
      _ ≤ (2 * q) * R := mul_le_mul_of_nonneg_left hr.2 (by positivity)
      _ = 2 * q * R := by ring
  have hI3 : ∫ r in q..R, (Real.exp (q / r) - 1) * r ^ 2 ≤ 384 * R ^ 3 / ℓ ^ 3 := by
    have hm := intervalIntegral.integral_mono_on hq_le_R hg_int3
      (continuousOn_const.intervalIntegrable_of_Icc hq_le_R) h_pw3
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    have hstep1 : (R - q) * (2 * q * R) ≤ 2 * q * R ^ 2 := by
      have h1 : 0 ≤ q * (2 * q * R) := by positivity
      have h2 : 2 * q * R ^ 2 - (R - q) * (2 * q * R) = q * (2 * q * R) := by ring
      linarith
    have hstep2 : 2 * q * R ^ 2 ≤ 384 * R ^ 3 / ℓ ^ 3 := by
      rw [le_div_iff₀ (by positivity)]
      calc (2 * q * R ^ 2) * ℓ ^ 3
          = (2 * R ^ 2 * ℓ ^ 3) * q := by ring
        _ ≤ (2 * R ^ 2 * ℓ ^ 3) * (3 * a * ℓ) :=
            mul_le_mul_of_nonneg_left hq_hi (by positivity)
        _ = (6 * R ^ 2) * (a * ℓ ^ 4) := by ring
        _ ≤ (6 * R ^ 2) * (64 * R) :=
            mul_le_mul_of_nonneg_left hal4_le_64R (by positivity)
        _ = 384 * R ^ 3 := by ring
    exact hm.trans (hstep1.trans hstep2)
  -- Combine all three pieces
  have hg_int_a_q : IntervalIntegrable (fun r : ℝ => (Real.exp (q / r) - 1) * r ^ 2) volume a q :=
    hg_int1.trans hg_int2
  have hg_int_a_R : IntervalIntegrable (fun r : ℝ => (Real.exp (q / r) - 1) * r ^ 2) volume a R :=
    hg_int_a_q.trans hg_int3
  have hI_split : ∫ r in a..R, (Real.exp (q / r) - 1) * r ^ 2 =
      ((∫ r in a..(q / 8), (Real.exp (q / r) - 1) * r ^ 2) +
        ∫ r in (q / 8)..q, (Real.exp (q / r) - 1) * r ^ 2) +
      ∫ r in q..R, (Real.exp (q / r) - 1) * r ^ 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hg_int_a_q hg_int3,
        ← intervalIntegral.integral_add_adjacent_intervals hg_int1 hg_int2]
  have hI_g : ∫ r in a..R, (Real.exp (q / r) - 1) * r ^ 2 ≤ C₁ * R ^ 3 / ℓ ^ 3 := by
    have hsum : R ^ 3 / ℓ ^ 3 + 216 * Real.exp 8 * R ^ 3 / ℓ ^ 3 + 384 * R ^ 3 / ℓ ^ 3 =
        C₁ * R ^ 3 / ℓ ^ 3 := by dsimp only [C₁]; ring
    linarith
  have hexpv_cont : ContinuousOn (fun r : ℝ => Real.exp (v r)) (Set.Icc a R) :=
    Real.continuous_exp.comp_continuousOn' hv_cont
  have hv_exc_int : IntervalIntegrable (fun r : ℝ => (Real.exp (v r) - Real.exp (v R)) * r ^ 2)
      volume a R :=
    ((hexpv_cont.sub continuousOn_const).mul ((continuousOn_id' _).pow 2)).intervalIntegrable_of_Icc
      haR.le
  have h_pw_v : ∀ r ∈ Set.Icc a R,
      (Real.exp (v r) - Real.exp (v R)) * r ^ 2 ≤
      Real.exp (v R) * ((Real.exp (q / r) - 1) * r ^ 2) := by
    intro r hr
    have hvb := (hv_bounds r hr).2
    have hv_eq : Real.exp (v r) - Real.exp (v R) =
        Real.exp (v R) * (Real.exp (v r - v R) - 1) := by
      have hadd : v r = v R + (v r - v R) := by ring
      calc Real.exp (v r) - Real.exp (v R)
          = Real.exp (v R + (v r - v R)) - Real.exp (v R) := by rw [← hadd]
        _ = Real.exp (v R) * Real.exp (v r - v R) - Real.exp (v R) := by rw [Real.exp_add]
        _ = Real.exp (v R) * (Real.exp (v r - v R) - 1) := by ring
    rw [hv_eq]
    calc (Real.exp (v R) * (Real.exp (v r - v R) - 1)) * r ^ 2
        = Real.exp (v R) * ((Real.exp (v r - v R) - 1) * r ^ 2) := by ring
      _ ≤ Real.exp (v R) * ((Real.exp (q / r) - 1) * r ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
          exact mul_le_mul_of_nonneg_right
            (sub_le_sub_right (Real.exp_le_exp_of_le hvb) 1) (sq_nonneg r)
  let I_exc : ℝ := ∫ r in a..R, (Real.exp (v r) - Real.exp (v R)) * r ^ 2
  have hI_exc_le : I_exc ≤ C₁ * Real.exp (v R) * R ^ 3 / ℓ ^ 3 := by
    have hm := intervalIntegral.integral_mono_on haR.le hv_exc_int
      (hg_int_a_R.const_mul (Real.exp (v R))) h_pw_v
    rw [intervalIntegral.integral_const_mul] at hm
    calc I_exc
        ≤ Real.exp (v R) * ∫ r in a..R, (Real.exp (q / r) - 1) * r ^ 2 := hm
      _ ≤ Real.exp (v R) * (C₁ * R ^ 3 / ℓ ^ 3) :=
          mul_le_mul_of_nonneg_left hI_g (Real.exp_nonneg _)
      _ = C₁ * Real.exp (v R) * R ^ 3 / ℓ ^ 3 := by ring
  -- Deduce |exp(v R) - 3 q / R^3| ≤ C₂ * (q / R^3) / ℓ^3
  have hI_exc_nn : 0 ≤ I_exc := by
    refine intervalIntegral.integral_nonneg haR.le ?_
    intro r hr
    have hvb0 := (hv_bounds r hr).1
    have hle : Real.exp (v R) ≤ Real.exp (v r) := Real.exp_le_exp_of_le (by linarith)
    exact mul_nonneg (by linarith) (sq_nonneg r)
  have hv0_int : IntervalIntegrable (fun r : ℝ => Real.exp (v R) * r ^ 2) volume a R :=
    (continuousOn_const.mul ((continuousOn_id' _).pow 2)).intervalIntegrable_of_Icc haR.le
  have hv0_eval : ∫ r in a..R, Real.exp (v R) * r ^ 2 =
      Real.exp (v R) * ((R ^ 3 - a ^ 3) / 3) := by
    let F₀ : ℝ → ℝ := fun r => Real.exp (v R) * ((1 / 3 : ℝ) * r ^ 3)
    have hFTC : ∫ r in a..R, Real.exp (v R) * r ^ 2 = F₀ R - F₀ a := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F₀) ?_ hv0_int
      intro r _
      have hd : HasDerivAt F₀ (Real.exp (v R) * ((1 / 3 : ℝ) * ((3 : ℝ) * r ^ (3 - 1)))) r :=
        ((hasDerivAt_pow 3 r).const_mul (1 / 3 : ℝ)).const_mul (Real.exp (v R))
      have heq : Real.exp (v R) * ((1 / 3 : ℝ) * ((3 : ℝ) * r ^ (3 - 1))) =
          Real.exp (v R) * r ^ 2 := by
        have hpow : r ^ (3 - 1) = r ^ 2 := rfl
        rw [hpow]
        ring
      rwa [heq] at hd
    rw [hFTC]
    dsimp only [F₀]
    ring
  have hq_decomp : q = Real.exp (v R) * ((R ^ 3 - a ^ 3) / 3) + I_exc := by
    have hsum_fn : (fun r : ℝ => Real.exp (v r) * r ^ 2) =
        (fun r : ℝ => Real.exp (v R) * r ^ 2 + (Real.exp (v r) - Real.exp (v R)) * r ^ 2) := by
      ext r
      ring
    rw [← hv_int, hsum_fn, intervalIntegral.integral_add hv0_int hv_exc_int, hv0_eval]
  have ha3_64 : 64 * a ^ 3 ≤ R ^ 3 := by
    have h4a_nn : 0 ≤ 4 * a := by positivity
    have hsq : (4 * a) * (4 * a) ≤ R * R := mul_le_mul h4a_le_R h4a_le_R h4a_nn hR.le
    calc 64 * a ^ 3 = ((4 * a) * (4 * a)) * (4 * a) := by ring
      _ ≤ (R * R) * R := mul_le_mul hsq h4a_le_R h4a_nn (by positivity)
      _ = R ^ 3 := by ring
  have hal3_R3 : a ^ 3 * ℓ ^ 3 ≤ R ^ 3 := by
    have hal_nn : 0 ≤ a * ℓ := by positivity
    have hsq : (a * ℓ) * (a * ℓ) ≤ R * R := mul_le_mul hal_le_R hal_le_R hal_nn hR.le
    calc a ^ 3 * ℓ ^ 3 = ((a * ℓ) * (a * ℓ)) * (a * ℓ) := by ring
      _ ≤ (R * R) * R := mul_le_mul hsq hal_le_R hal_nn (by positivity)
      _ = R ^ 3 := by ring
  have hexpvR_le : Real.exp (v R) ≤ 6 * (q / R ^ 3) := by
    have hR3_pos : 0 < R ^ 3 := by positivity
    have hhalf : R ^ 3 / 2 ≤ R ^ 3 - a ^ 3 := by linarith
    have h1 : Real.exp (v R) * ((R ^ 3 / 2) / 3) ≤ Real.exp (v R) * ((R ^ 3 - a ^ 3) / 3) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _)
    have h2 : Real.exp (v R) * (R ^ 3 / 6) ≤ q := by
      have hid : Real.exp (v R) * ((R ^ 3 / 2) / 3) = Real.exp (v R) * (R ^ 3 / 6) := by ring
      linarith
    calc Real.exp (v R) = (Real.exp (v R) * (R ^ 3 / 6)) * (6 / R ^ 3) := by field
      _ ≤ q * (6 / R ^ 3) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 6 * (q / R ^ 3) := by ring
  have hdiff_id : Real.exp (v R) - 3 * q / R ^ 3 =
      Real.exp (v R) * (a ^ 3 / R ^ 3) - 3 * I_exc / R ^ 3 := by
    rw [hq_decomp]
    field
  have hterm1_nn : 0 ≤ Real.exp (v R) * (a ^ 3 / R ^ 3) := by positivity
  have hterm2_nn : 0 ≤ 3 * I_exc / R ^ 3 := by positivity
  have hterm1_le : Real.exp (v R) * (a ^ 3 / R ^ 3) ≤ Real.exp (v R) / ℓ ^ 3 := by
    have haR_div : a ^ 3 / R ^ 3 ≤ 1 / ℓ ^ 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      simpa only [one_mul] using hal3_R3
    calc Real.exp (v R) * (a ^ 3 / R ^ 3)
        ≤ Real.exp (v R) * (1 / ℓ ^ 3) :=
          mul_le_mul_of_nonneg_left haR_div (Real.exp_nonneg _)
      _ = Real.exp (v R) / ℓ ^ 3 := by ring
  have hterm2_le : 3 * I_exc / R ^ 3 ≤ 3 * C₁ * Real.exp (v R) / ℓ ^ 3 := by
    calc 3 * I_exc / R ^ 3
        ≤ 3 * (C₁ * Real.exp (v R) * R ^ 3 / ℓ ^ 3) / R ^ 3 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hI_exc_le (by norm_num)) (by positivity)
      _ = 3 * C₁ * Real.exp (v R) / ℓ ^ 3 := by field
  have habs_le1 : |Real.exp (v R) - 3 * q / R ^ 3| ≤
      (1 + 3 * C₁) * Real.exp (v R) / ℓ ^ 3 := by
    rw [hdiff_id, abs_le]
    have hsum_eq : Real.exp (v R) / ℓ ^ 3 + 3 * C₁ * Real.exp (v R) / ℓ ^ 3 =
        (1 + 3 * C₁) * Real.exp (v R) / ℓ ^ 3 := by ring
    constructor <;> linarith
  have habs_le2 : |Real.exp (v R) - 3 * q / R ^ 3| ≤ C₂ * (q / R ^ 3) / ℓ ^ 3 := by
    calc |Real.exp (v R) - 3 * q / R ^ 3|
        ≤ (1 + 3 * C₁) * Real.exp (v R) / ℓ ^ 3 := habs_le1
      _ = ((1 + 3 * C₁) / ℓ ^ 3) * Real.exp (v R) := by ring
      _ ≤ ((1 + 3 * C₁) / ℓ ^ 3) * (6 * (q / R ^ 3)) :=
          mul_le_mul_of_nonneg_left hexpvR_le (by positivity)
      _ = C₂ * (q / R ^ 3) / ℓ ^ 3 := by dsimp only [C₂]; ring
  exact ⟨hI_exc_le, habs_le2⟩

private lemma quad_bootstrap_bound {X Y M₁ M₂ : ℝ}
    (_hX : 0 ≤ X) (hY : 0 ≤ Y) (hM1 : 0 < M₁) (hM2 : 0 < M₂)
    (hineq : X ^ 2 ≤ M₁ * Y * X + M₂ * Y ^ 2) :
    X ≤ (M₁ + Real.sqrt M₂) * Y := by
  by_contra! hgt
  have hX_pos : 0 < X := lt_of_le_of_lt (by positivity) hgt
  have hsqrtM2_Y_le : Real.sqrt M₂ * Y ≤ X := by
    have h1 : 0 ≤ M₁ * Y := by positivity
    have h2 : (M₁ + Real.sqrt M₂) * Y - Real.sqrt M₂ * Y = M₁ * Y := by ring
    linarith
  have hM2_Y2 : M₂ * Y ^ 2 ≤ (Real.sqrt M₂ * Y) * X := by
    calc M₂ * Y ^ 2 = (Real.sqrt M₂ ^ 2) * Y ^ 2 := by rw [Real.sq_sqrt hM2.le]
      _ = (Real.sqrt M₂ * Y) * (Real.sqrt M₂ * Y) := by ring
      _ ≤ (Real.sqrt M₂ * Y) * X :=
          mul_le_mul_of_nonneg_left hsqrtM2_Y_le (by positivity)
  have hstrict : ((M₁ + Real.sqrt M₂) * Y) * X < X * X :=
    mul_lt_mul_of_pos_right hgt hX_pos
  have hexpand : ((M₁ + Real.sqrt M₂) * Y) * X = M₁ * Y * X + (Real.sqrt M₂ * Y) * X := by ring
  have hX2 : X * X = X ^ 2 := (sq X).symm
  linarith

private lemma sq_sub_sq_le_two_abs_mul (u t : ℝ) :
    u ^ 2 - t ^ 2 ≤ 2 * |u| * |t - u| := by
  have h1 : u ^ 2 - t ^ 2 ≤ 2 * u * (u - t) := by
    have hsq : 0 ≤ (u - t) ^ 2 := sq_nonneg (u - t)
    have hid : 2 * u * (u - t) - (u ^ 2 - t ^ 2) = (u - t) ^ 2 := by ring
    linarith
  have h2 : 2 * u * (u - t) ≤ |2 * u * (u - t)| := le_abs_self _
  have h3 : |2 * u * (u - t)| = 2 * |u| * |t - u| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_sub_comm]
  linarith

private lemma ratio_kuwabara_perturbation
    {p a ℓ q N₀ A₀ B₀ N A B cN cA cB : ℝ}
    (hp : 0 < p) (ha : 0 < a) (hℓ1 : 1 ≤ ℓ) (hlogℓ1 : 1 ≤ Real.log ℓ)
    (_hq_pos : 0 < q) (hq_def : q = 3 * a * ℓ - 2 * a * Real.log ℓ) (hq_hi : q ≤ 3 * a * ℓ)
    (hN0_pos : 0 < N₀) (hA0_pos : 0 < A₀) (hB0_pos : 0 < B₀)
    (h_lead : (p / 2) * N₀ ^ 2 / (A₀ * B₀) = p * q / (3 * a))
    (hcN_nn : 0 ≤ cN) (hcA_nn : 0 ≤ cA) (hcB_nn : 0 ≤ cB)
    (hcN_small : cN ≤ ℓ) (hcB_small : cB ≤ ℓ)
    (hN_err : |N - N₀| ≤ cN * N₀ / ℓ)
    (hA_err : |A - A₀| ≤ cA * A₀ / ℓ) (hA_lo : A₀ / 2 ≤ A)
    (hB_err : |B - B₀| ≤ cB * B₀ / ℓ) (hB_lo : B₀ / 2 ≤ B) :
    |(p / 2) * N ^ 2 / (A * B) - p * ℓ| ≤
      (4 * (3 * cN + 2 * cA + cB) * p + p) * Real.log ℓ := by
  have hℓ_pos : 0 < ℓ := lt_of_lt_of_le zero_lt_one hℓ1
  have hA_pos : 0 < A := lt_of_lt_of_le (by positivity) hA_lo
  have hB_pos : 0 < B := lt_of_lt_of_le (by positivity) hB_lo
  have hN_diff_le : |N - N₀| ≤ N₀ := by
    calc |N - N₀| ≤ cN * N₀ / ℓ := hN_err
      _ = N₀ * (cN / ℓ) := by ring
      _ ≤ N₀ * 1 := mul_le_mul_of_nonneg_left ((div_le_one₀ hℓ_pos).mpr hcN_small) hN0_pos.le
      _ = N₀ := mul_one N₀
  have hN_sum_abs : |N + N₀| ≤ 3 * N₀ := by
    have h1 := abs_le.mp hN_diff_le
    rw [abs_le]
    constructor <;> linarith
  have hN2_err : |N ^ 2 - N₀ ^ 2| ≤ 3 * cN * N₀ ^ 2 / ℓ := by
    have hfac : N ^ 2 - N₀ ^ 2 = (N - N₀) * (N + N₀) := by ring
    rw [hfac, abs_mul]
    calc |N - N₀| * |N + N₀|
        ≤ (cN * N₀ / ℓ) * (3 * N₀) :=
          mul_le_mul hN_err hN_sum_abs (abs_nonneg _) (by positivity)
      _ = 3 * cN * N₀ ^ 2 / ℓ := by ring
  have hB_diff_le : |B - B₀| ≤ B₀ := by
    calc |B - B₀| ≤ cB * B₀ / ℓ := hB_err
      _ = B₀ * (cB / ℓ) := by ring
      _ ≤ B₀ * 1 := mul_le_mul_of_nonneg_left ((div_le_one₀ hℓ_pos).mpr hcB_small) hB0_pos.le
      _ = B₀ := mul_one B₀
  have hB_le : B ≤ 2 * B₀ := by
    have h1 := abs_le.mp hB_diff_le
    linarith
  have hAB_err : |A * B - A₀ * B₀| ≤ (2 * cA + cB) * (A₀ * B₀) / ℓ := by
    have hfac : A * B - A₀ * B₀ = (A - A₀) * B + A₀ * (B - B₀) := by ring
    rw [hfac]
    calc |(A - A₀) * B + A₀ * (B - B₀)|
        ≤ |(A - A₀) * B| + |A₀ * (B - B₀)| := abs_add_le _ _
      _ = |A - A₀| * B + A₀ * |B - B₀| := by
          rw [abs_mul, abs_mul, abs_of_pos hB_pos, abs_of_pos hA0_pos]
      _ ≤ (cA * A₀ / ℓ) * (2 * B₀) + A₀ * (cB * B₀ / ℓ) :=
          add_le_add (mul_le_mul hA_err hB_le hB_pos.le (by positivity))
            (mul_le_mul_of_nonneg_left hB_err hA0_pos.le)
      _ = (2 * cA + cB) * (A₀ * B₀) / ℓ := by ring
  have hAB_lo : (A₀ * B₀) / 4 ≤ A * B := by
    calc (A₀ * B₀) / 4 = (A₀ / 2) * (B₀ / 2) := by ring
      _ ≤ A * B := mul_le_mul hA_lo hB_lo (by positivity) hA_pos.le
  have h_ratio_diff : |(p / 2) * N ^ 2 / (A * B) - (p / 2) * N₀ ^ 2 / (A₀ * B₀)| ≤
      4 * (3 * cN + 2 * cA + cB) * p := by
    have h_alg : (p / 2) * N ^ 2 / (A * B) - (p / 2) * N₀ ^ 2 / (A₀ * B₀) =
        (p / 2) * ((N ^ 2 - N₀ ^ 2) * (A₀ * B₀) - N₀ ^ 2 * (A * B - A₀ * B₀)) /
          ((A * B) * (A₀ * B₀)) := by field
    rw [h_alg, abs_div, abs_mul, abs_of_pos (by positivity : 0 < p / 2),
        abs_of_pos (by positivity : 0 < (A * B) * (A₀ * B₀))]
    have h_num : |(N ^ 2 - N₀ ^ 2) * (A₀ * B₀) - N₀ ^ 2 * (A * B - A₀ * B₀)| ≤
        (3 * cN + 2 * cA + cB) * N₀ ^ 2 * (A₀ * B₀) / ℓ := by
      calc |(N ^ 2 - N₀ ^ 2) * (A₀ * B₀) - N₀ ^ 2 * (A * B - A₀ * B₀)|
          ≤ |(N ^ 2 - N₀ ^ 2) * (A₀ * B₀)| + |N₀ ^ 2 * (A * B - A₀ * B₀)| := abs_sub _ _
        _ = |N ^ 2 - N₀ ^ 2| * (A₀ * B₀) + N₀ ^ 2 * |A * B - A₀ * B₀| := by
            rw [abs_mul (N ^ 2 - N₀ ^ 2) (A₀ * B₀), abs_of_pos (mul_pos hA0_pos hB0_pos),
                abs_mul (N₀ ^ 2) (A * B - A₀ * B₀), abs_sq N₀]
        _ ≤ (3 * cN * N₀ ^ 2 / ℓ) * (A₀ * B₀) +
              N₀ ^ 2 * ((2 * cA + cB) * (A₀ * B₀) / ℓ) :=
            add_le_add (mul_le_mul_of_nonneg_right hN2_err (by positivity))
              (mul_le_mul_of_nonneg_left hAB_err (by positivity))
        _ = (3 * cN + 2 * cA + cB) * N₀ ^ 2 * (A₀ * B₀) / ℓ := by ring
    have h_den : (A₀ * B₀) ^ 2 / 4 ≤ (A * B) * (A₀ * B₀) := by
      calc (A₀ * B₀) ^ 2 / 4 = ((A₀ * B₀) / 4) * (A₀ * B₀) := by ring
        _ ≤ (A * B) * (A₀ * B₀) := mul_le_mul_of_nonneg_right hAB_lo (by positivity)
    calc (p / 2) * |(N ^ 2 - N₀ ^ 2) * (A₀ * B₀) - N₀ ^ 2 * (A * B - A₀ * B₀)| /
            ((A * B) * (A₀ * B₀))
        ≤ (p / 2) * ((3 * cN + 2 * cA + cB) * N₀ ^ 2 * (A₀ * B₀) / ℓ) /
            ((A₀ * B₀) ^ 2 / 4) :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left h_num (by positivity))
            (by positivity) h_den
      _ = (4 * (3 * cN + 2 * cA + cB) / ℓ) * ((p / 2) * N₀ ^ 2 / (A₀ * B₀)) := by field
      _ = (4 * (3 * cN + 2 * cA + cB) / ℓ) * (p * q / (3 * a)) := by rw [h_lead]
      _ = (4 * (3 * cN + 2 * cA + cB) * p / (3 * a * ℓ)) * q := by field
      _ ≤ (4 * (3 * cN + 2 * cA + cB) * p / (3 * a * ℓ)) * (3 * a * ℓ) :=
          mul_le_mul_of_nonneg_left hq_hi (by positivity)
      _ = 4 * (3 * cN + 2 * cA + cB) * p := by field
  have h_lead_diff : |p * q / (3 * a) - p * ℓ| ≤ p * Real.log ℓ := by
    have h_eq : p * q / (3 * a) - p * ℓ = -((2 / 3) * (p * Real.log ℓ)) := by
      rw [hq_def]
      field
    rw [h_eq, abs_neg, abs_of_nonneg (by positivity)]
    have hplog_nn : 0 ≤ p * Real.log ℓ := by positivity
    linarith
  have h_tri : |(p / 2) * N ^ 2 / (A * B) - p * ℓ| ≤
      |(p / 2) * N ^ 2 / (A * B) - p * q / (3 * a)| + |p * q / (3 * a) - p * ℓ| := by
    have hsplit : (p / 2) * N ^ 2 / (A * B) - p * ℓ =
        ((p / 2) * N ^ 2 / (A * B) - p * q / (3 * a)) + (p * q / (3 * a) - p * ℓ) := by ring
    rw [hsplit]
    exact abs_add_le _ _
  rw [h_lead] at h_ratio_diff
  have h_const_log : 4 * (3 * cN + 2 * cA + cB) * p ≤
      (4 * (3 * cN + 2 * cA + cB) * p) * Real.log ℓ := by
    calc 4 * (3 * cN + 2 * cA + cB) * p
        = (4 * (3 * cN + 2 * cA + cB) * p) * 1 := (mul_one _).symm
      _ ≤ (4 * (3 * cN + 2 * cA + cB) * p) * Real.log ℓ :=
          mul_le_mul_of_nonneg_left hlogℓ1 (by positivity)
  have h_rhs_eq : (4 * (3 * cN + 2 * cA + cB) * p) * Real.log ℓ + p * Real.log ℓ =
      (4 * (3 * cN + 2 * cA + cB) * p + p) * Real.log ℓ := by ring
  linarith

private lemma kuwabara_ell_pows {ℓ : ℝ} (hℓ1 : 1 ≤ ℓ) :
    0 < ℓ ∧ ℓ ≤ ℓ ^ 2 ∧ ℓ ^ 2 ≤ ℓ ^ 3 ∧ ℓ ≤ ℓ ^ 3 := by
  have hℓ_pos : 0 < ℓ := lt_of_lt_of_le zero_lt_one hℓ1
  have h12 : ℓ ≤ ℓ ^ 2 := by
    calc ℓ = ℓ * 1 := (mul_one ℓ).symm
      _ ≤ ℓ * ℓ := mul_le_mul_of_nonneg_left hℓ1 hℓ_pos.le
      _ = ℓ ^ 2 := (sq ℓ).symm
  have h23 : ℓ ^ 2 ≤ ℓ ^ 3 := by
    calc ℓ ^ 2 = ℓ ^ 2 * 1 := (mul_one _).symm
      _ ≤ ℓ ^ 2 * ℓ := mul_le_mul_of_nonneg_left hℓ1 (sq_nonneg ℓ)
      _ = ℓ ^ 3 := by ring
  exact ⟨hℓ_pos, h12, h23, h12.trans h23⟩

private lemma kuwabara_L11_bounds
    {a ℓ A₀ L11_0 L11_t C_11_0 C_11_t c_A0 c_At : ℝ}
    (ha : 0 < a) (hℓ1 : 1 ≤ ℓ) (hal_le_1 : a * ℓ ≤ 1)
    (hA0_def : A₀ = 8 * Real.pi / (27 * a))
    (hC_11_0_pos : 0 < C_11_0) (hC_11_t_pos : 0 < C_11_t)
    (hc_A0_def : c_A0 = 27 * C_11_0 / (8 * Real.pi))
    (hc_At_def : c_At = c_A0 + 2 * C_11_t)
    (hℓ_cA0 : 2 * c_A0 ≤ ℓ) (hℓ_cAt : 2 * c_At ≤ ℓ)
    (hL11_0 : |L11_0 - A₀| ≤ C_11_0)
    (h11t_lo : L11_0 * (1 - C_11_t / ℓ ^ 2) ≤ L11_t) (h11t_hi : L11_t ≤ L11_0) :
    (|L11_0 - A₀| ≤ c_A0 * A₀ / ℓ ∧ A₀ / 2 ≤ L11_0 ∧ L11_0 ≤ 2 * A₀) ∧
    (|L11_t - A₀| ≤ c_At * A₀ / ℓ ∧ A₀ / 2 ≤ L11_t) := by
  obtain ⟨hℓ_pos, hℓ_le_ℓ2, _, _⟩ := kuwabara_ell_pows hℓ1
  have hA0_pos : 0 < A₀ := by rw [hA0_def]; positivity
  have hA0_err : |L11_0 - A₀| ≤ c_A0 * A₀ / ℓ := by
    have h2 : C_11_0 ≤ C_11_0 / (a * ℓ) := by
      rw [le_div_iff₀ (by positivity)]
      calc C_11_0 * (a * ℓ) ≤ C_11_0 * 1 :=
          mul_le_mul_of_nonneg_left hal_le_1 hC_11_0_pos.le
        _ = C_11_0 := mul_one _
    have h3 : C_11_0 / (a * ℓ) = c_A0 * A₀ / ℓ := by rw [hc_A0_def, hA0_def]; field
    exact hL11_0.trans (h3 ▸ h2)
  have hA0_half : |L11_0 - A₀| ≤ A₀ / 2 := by
    calc |L11_0 - A₀| ≤ c_A0 * A₀ / ℓ := hA0_err
      _ = (A₀ / 2) * ((2 * c_A0) / ℓ) := by ring
      _ ≤ (A₀ / 2) * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one₀ hℓ_pos).mpr hℓ_cA0) (by positivity)
      _ = A₀ / 2 := mul_one _
  have hA0_lo : A₀ / 2 ≤ L11_0 := by linarith only [(abs_le.mp hA0_half).1]
  have hA0_hi : L11_0 ≤ 2 * A₀ := by linarith only [(abs_le.mp hA0_half).2, hA0_pos]
  have hAt_err : |L11_t - A₀| ≤ c_At * A₀ / ℓ := by
    have hdiff_nn : 0 ≤ L11_0 - L11_t := sub_nonneg.mpr h11t_hi
    have hdiff_le : L11_0 - L11_t ≤ (2 * C_11_t) * A₀ / ℓ := by
      have h1 : L11_0 - L11_t ≤ L11_0 * (C_11_t / ℓ ^ 2) := by
        have hid : L11_0 - L11_0 * (1 - C_11_t / ℓ ^ 2) = L11_0 * (C_11_t / ℓ ^ 2) := by ring
        linarith only [h11t_lo, hid]
      calc L11_0 - L11_t
          ≤ L11_0 * (C_11_t / ℓ ^ 2) := h1
        _ ≤ (2 * A₀) * (C_11_t / ℓ ^ 2) := mul_le_mul_of_nonneg_right hA0_hi (by positivity)
        _ = (2 * C_11_t) * A₀ / ℓ ^ 2 := by ring
        _ ≤ (2 * C_11_t) * A₀ / ℓ := div_le_div_of_nonneg_left (by positivity) hℓ_pos hℓ_le_ℓ2
    have htri : |L11_t - A₀| ≤ |L11_t - L11_0| + |L11_0 - A₀| := by
      have hsplit : L11_t - A₀ = (L11_t - L11_0) + (L11_0 - A₀) := by ring
      rw [hsplit]; exact abs_add_le _ _
    rw [abs_sub_comm L11_t L11_0, abs_of_nonneg hdiff_nn] at htri
    have heq : (2 * C_11_t) * A₀ / ℓ + c_A0 * A₀ / ℓ = c_At * A₀ / ℓ := by rw [hc_At_def]; ring
    rw [← heq]
    exact htri.trans (add_le_add hdiff_le hA0_err)
  have hAt_half : |L11_t - A₀| ≤ A₀ / 2 := by
    calc |L11_t - A₀| ≤ c_At * A₀ / ℓ := hAt_err
      _ = (A₀ / 2) * ((2 * c_At) / ℓ) := by ring
      _ ≤ (A₀ / 2) * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one₀ hℓ_pos).mpr hℓ_cAt) (by positivity)
      _ = A₀ / 2 := mul_one _
  have hAt_lo : A₀ / 2 ≤ L11_t := by linarith only [(abs_le.mp hAt_half).1]
  exact ⟨⟨hA0_err, hA0_lo, hA0_hi⟩, ⟨hAt_err, hAt_lo⟩⟩

private lemma kuwabara_Coh_L12stag_bounds
    {a ℓ q B₀ N₀ Coh L12_u L12_s C_coh C_12_u C_12_s c_Nu c_Ns : ℝ}
    (ha : 0 < a) (hℓ1 : 1 ≤ ℓ) (hq_pos : 0 < q)
    (hB0_def : B₀ = 4 * Real.pi * q) (hN0_def : N₀ = 8 * Real.pi * q / (9 * a))
    (hC_coh_pos : 0 < C_coh)
    (hc_Nu_def : c_Nu = 9 * C_12_u / (8 * Real.pi))
    (hc_Ns_def : c_Ns = 9 * (C_12_u + C_12_s) / (8 * Real.pi))
    (hℓ_coh : 2 * C_coh ≤ ℓ) (hℓ_Nu : c_Nu ≤ ℓ)
    (hcoh_lo : B₀ * (1 - C_coh / ℓ ^ 3) ≤ Coh) (hcoh_hi : Coh ≤ B₀)
    (hL12_u : |L12_u - 4 * Real.pi * q * (2 / (9 * a))| ≤ C_12_u * q / (a * ℓ))
    (hL12_s : |L12_s - L12_u| ≤ C_12_s * q / (a * ℓ)) :
    (|Coh - B₀| ≤ C_coh * B₀ / ℓ ∧ B₀ / 2 ≤ Coh) ∧
    (|L12_u - N₀| ≤ c_Nu * N₀ / ℓ ∧ |L12_u| ≤ 2 * N₀ ∧ |L12_s - N₀| ≤ c_Ns * N₀ / ℓ) := by
  obtain ⟨hℓ_pos, _, _, hℓ_le_ℓ3⟩ := kuwabara_ell_pows hℓ1
  have hB0_pos : 0 < B₀ := by rw [hB0_def]; positivity
  have hN0_pos : 0 < N₀ := by rw [hN0_def]; positivity
  have hB_coh_err : |Coh - B₀| ≤ C_coh * B₀ / ℓ := by
    have hsub_nn : 0 ≤ B₀ - Coh := sub_nonneg.mpr hcoh_hi
    have hsub_le : B₀ - Coh ≤ C_coh * B₀ / ℓ ^ 3 := by
      have hid : B₀ - B₀ * (1 - C_coh / ℓ ^ 3) = C_coh * B₀ / ℓ ^ 3 := by ring
      linarith only [hcoh_lo, hid]
    have h_pow : C_coh * B₀ / ℓ ^ 3 ≤ C_coh * B₀ / ℓ :=
      div_le_div_of_nonneg_left (by positivity) hℓ_pos hℓ_le_ℓ3
    rw [abs_sub_comm Coh B₀, abs_of_nonneg hsub_nn]
    exact hsub_le.trans h_pow
  have hB_coh_half : |Coh - B₀| ≤ B₀ / 2 := by
    calc |Coh - B₀| ≤ C_coh * B₀ / ℓ := hB_coh_err
      _ = (B₀ / 2) * ((2 * C_coh) / ℓ) := by ring
      _ ≤ (B₀ / 2) * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one₀ hℓ_pos).mpr hℓ_coh) (by positivity)
      _ = B₀ / 2 := mul_one _
  have hB_coh_lo : B₀ / 2 ≤ Coh := by linarith only [(abs_le.mp hB_coh_half).1]
  have hNu_err : |L12_u - N₀| ≤ c_Nu * N₀ / ℓ := by
    have heq1 : 4 * Real.pi * q * (2 / (9 * a)) = N₀ := by rw [hN0_def]; ring
    have heq2 : C_12_u * q / (a * ℓ) = c_Nu * N₀ / ℓ := by rw [hc_Nu_def, hN0_def]; field
    have h1 := hL12_u
    rw [heq1, heq2] at h1
    exact h1
  have hNu_abs_le : |L12_u| ≤ 2 * N₀ := by
    have h1 : |L12_u - N₀| ≤ N₀ := by
      calc |L12_u - N₀| ≤ c_Nu * N₀ / ℓ := hNu_err
        _ = N₀ * (c_Nu / ℓ) := by ring
        _ ≤ N₀ * 1 := mul_le_mul_of_nonneg_left ((div_le_one₀ hℓ_pos).mpr hℓ_Nu) hN0_pos.le
        _ = N₀ := mul_one _
    have h2 := abs_le.mp h1
    rw [abs_le]
    constructor <;> linarith only [h2.1, h2.2, hN0_pos]
  have hNs_err : |L12_s - N₀| ≤ c_Ns * N₀ / ℓ := by
    have htri : |L12_s - N₀| ≤ |L12_s - L12_u| + |L12_u - N₀| := by
      have hsplit : L12_s - N₀ = (L12_s - L12_u) + (L12_u - N₀) := by ring
      rw [hsplit]; exact abs_add_le _ _
    have heq : C_12_s * q / (a * ℓ) + c_Nu * N₀ / ℓ = c_Ns * N₀ / ℓ := by
      rw [hc_Ns_def, hc_Nu_def, hN0_def]; field
    rw [← heq]
    exact htri.trans (add_le_add hL12_s hNu_err)
  exact ⟨⟨hB_coh_err, hB_coh_lo⟩, ⟨hNu_err, hNu_abs_le, hNs_err⟩⟩

private lemma kuwabara_coupled_bootstrap
    {p a ℓ q N₀ A₀ B₀ L11_0 Coh L12_u L12_t L22_t D Q
      C_Q C_coh C_rec C_22 c_r M₁ M₂ c_D c_Δ c_Nu c_Nt : ℝ}
    (hp : 0 < p) (ha : 0 < a) (hℓ1 : 1 ≤ ℓ) (hq_pos : 0 < q) (hqa_le : q / a ≤ 3 * ℓ)
    (hN0_def : N₀ = 8 * Real.pi * q / (9 * a))
    (hA0_def : A₀ = 8 * Real.pi / (27 * a))
    (hB0_def : B₀ = 4 * Real.pi * q)
    (hC_Q_pos : 0 < C_Q) (hC_coh_pos : 0 < C_coh)
    (hC_rec_pos : 0 < C_rec) (hC_22_pos : 0 < C_22)
    (hc_r_def : c_r = C_rec * Real.sqrt C_Q)
    (hM1_def : M₁ = (p / 2) * (72 * c_r))
    (hM2_def : M₂ = (p / 2) * (8 * Real.pi * C_coh / p + 72 * c_r + C_22))
    (hc_D_def : c_D = M₁ + Real.sqrt M₂)
    (hc_Δ_def : c_Δ = c_r * (1 + c_D))
    (hc_Nt_def : c_Nt = 9 * c_Δ / (8 * Real.pi) + c_Nu)
    (hℓ_Nt : c_Nt ≤ ℓ) (hA0_lo : A₀ / 2 ≤ L11_0)
    (hB_coh_err : |Coh - B₀| ≤ C_coh * B₀ / ℓ)
    (hNu_err : |L12_u - N₀| ≤ c_Nu * N₀ / ℓ) (hNu_abs_le : |L12_u| ≤ 2 * N₀)
    (hD_nn : 0 ≤ D) (hQ_le : Q ≤ C_Q * q / ℓ ^ 3)
    (hL12_rec : |L12_t - L12_u| ≤
      C_rec * (1 / a) * Real.sqrt Q * (Real.sqrt (q / ℓ ^ 3) + Real.sqrt D))
    (h22_lo : (2 / p) * (Coh + D) + L12_t ^ 2 / L11_0 ≤ L22_t)
    (h22_hi : L22_t ≤ (2 / p) * B₀ + L12_u ^ 2 / L11_0 + C_22 * q / ℓ ^ 2) :
    (L12_u ^ 2 - L12_t ^ 2) / L11_0 ≤ 24 * q * |L12_t - L12_u| ∧
    |L12_t - L12_u| ≤ c_Δ * q / (a * ℓ ^ 2) ∧
    |L12_t - N₀| ≤ c_Nt * N₀ / ℓ ∧
    |L12_t| ≤ 2 * N₀ := by
  obtain ⟨hℓ_pos, hℓ_le_ℓ2, hℓ2_le_ℓ3, _⟩ := kuwabara_ell_pows hℓ1
  have hN0_pos : 0 < N₀ := by rw [hN0_def]; positivity
  have hA0_pos : 0 < A₀ := by rw [hA0_def]; positivity
  have hc_r_pos : 0 < c_r := by rw [hc_r_def]; exact mul_pos hC_rec_pos (Real.sqrt_pos.mpr hC_Q_pos)
  have hM1_pos : 0 < M₁ := by rw [hM1_def]; positivity
  have hM2_pos : 0 < M₂ := by rw [hM2_def]; positivity
  have hc_D_pos : 0 < c_D := by rw [hc_D_def]; exact add_pos hM1_pos (Real.sqrt_pos.mpr hM2_pos)
  have hsqrt_Q : Real.sqrt Q ≤ Real.sqrt C_Q * Real.sqrt (q / ℓ ^ 3) := by
    calc Real.sqrt Q
        ≤ Real.sqrt (C_Q * q / ℓ ^ 3) := Real.sqrt_le_sqrt hQ_le
      _ = Real.sqrt (C_Q * (q / ℓ ^ 3)) := congrArg Real.sqrt (by ring)
      _ = Real.sqrt C_Q * Real.sqrt (q / ℓ ^ 3) := Real.sqrt_mul hC_Q_pos.le _
  have hΔ_rec : |L12_t - L12_u| ≤ c_r * q / (a * ℓ ^ 3) +
      c_r * (1 / a) * Real.sqrt (q / ℓ ^ 3) * Real.sqrt D := by
    have h2 : C_rec * (1 / a) * Real.sqrt Q * (Real.sqrt (q / ℓ ^ 3) + Real.sqrt D) ≤
        C_rec * (1 / a) * (Real.sqrt C_Q * Real.sqrt (q / ℓ ^ 3)) *
          (Real.sqrt (q / ℓ ^ 3) + Real.sqrt D) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul_of_nonneg_left hsqrt_Q (by positivity)
    have hsq_ql3 : Real.sqrt (q / ℓ ^ 3) * Real.sqrt (q / ℓ ^ 3) = q / ℓ ^ 3 :=
      Real.mul_self_sqrt (by positivity)
    have h3 : C_rec * (1 / a) * (Real.sqrt C_Q * Real.sqrt (q / ℓ ^ 3)) *
          (Real.sqrt (q / ℓ ^ 3) + Real.sqrt D) =
        c_r * q / (a * ℓ ^ 3) + c_r * (1 / a) * Real.sqrt (q / ℓ ^ 3) * Real.sqrt D := by
      calc C_rec * (1 / a) * (Real.sqrt C_Q * Real.sqrt (q / ℓ ^ 3)) *
            (Real.sqrt (q / ℓ ^ 3) + Real.sqrt D)
          = c_r * (1 / a) * (Real.sqrt (q / ℓ ^ 3) * Real.sqrt (q / ℓ ^ 3)) +
              c_r * (1 / a) * Real.sqrt (q / ℓ ^ 3) * Real.sqrt D := by rw [hc_r_def]; ring
        _ = c_r * (1 / a) * (q / ℓ ^ 3) +
              c_r * (1 / a) * Real.sqrt (q / ℓ ^ 3) * Real.sqrt D := by rw [hsq_ql3]
        _ = c_r * q / (a * ℓ ^ 3) +
              c_r * (1 / a) * Real.sqrt (q / ℓ ^ 3) * Real.sqrt D := by ring
    exact hL12_rec.trans (h3 ▸ h2)
  have hL12_sq_div : (L12_u ^ 2 - L12_t ^ 2) / L11_0 ≤ 24 * q * |L12_t - L12_u| := by
    have hnum : L12_u ^ 2 - L12_t ^ 2 ≤ 2 * (2 * N₀) * |L12_t - L12_u| := by
      calc L12_u ^ 2 - L12_t ^ 2
          ≤ 2 * |L12_u| * |L12_t - L12_u| := sq_sub_sq_le_two_abs_mul _ _
        _ ≤ 2 * (2 * N₀) * |L12_t - L12_u| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hNu_abs_le (by norm_num)) (abs_nonneg _)
    calc (L12_u ^ 2 - L12_t ^ 2) / L11_0
        ≤ (2 * (2 * N₀) * |L12_t - L12_u|) / (A₀ / 2) :=
          div_le_div₀ (by positivity) hnum (by positivity) hA0_lo
      _ = 24 * q * |L12_t - L12_u| := by rw [hN0_def, hA0_def]; field
  have h_l_sqrt : ℓ * Real.sqrt (q / ℓ ^ 3) = Real.sqrt (q / ℓ) := by
    calc ℓ * Real.sqrt (q / ℓ ^ 3)
        = Real.sqrt (ℓ ^ 2) * Real.sqrt (q / ℓ ^ 3) := by rw [Real.sqrt_sq hℓ_pos.le]
      _ = Real.sqrt (ℓ ^ 2 * (q / ℓ ^ 3)) := (Real.sqrt_mul (sq_nonneg ℓ) _).symm
      _ = Real.sqrt (q / ℓ) := congrArg Real.sqrt (by field)
  have h24qΔ : 24 * q * |L12_t - L12_u| ≤ 72 * c_r * (q / ℓ ^ 2) +
      72 * c_r * Real.sqrt (q / ℓ) * Real.sqrt D := by
    have h1 : 24 * q * |L12_t - L12_u| ≤ 24 * q * (c_r * q / (a * ℓ ^ 3) +
        c_r * (1 / a) * Real.sqrt (q / ℓ ^ 3) * Real.sqrt D) :=
      mul_le_mul_of_nonneg_left hΔ_rec (by positivity)
    have ht1 : 24 * q * (c_r * q / (a * ℓ ^ 3)) ≤ 72 * c_r * (q / ℓ ^ 2) := by
      calc 24 * q * (c_r * q / (a * ℓ ^ 3))
          = (24 * c_r * (q / ℓ ^ 3)) * (q / a) := by ring
        _ ≤ (24 * c_r * (q / ℓ ^ 3)) * (3 * ℓ) := mul_le_mul_of_nonneg_left hqa_le (by positivity)
        _ = 72 * c_r * (q / ℓ ^ 2) := by field
    have ht2 : 24 * q * (c_r * (1 / a) * Real.sqrt (q / ℓ ^ 3) * Real.sqrt D) ≤
        72 * c_r * Real.sqrt (q / ℓ) * Real.sqrt D := by
      calc 24 * q * (c_r * (1 / a) * Real.sqrt (q / ℓ ^ 3) * Real.sqrt D)
          = (24 * c_r * Real.sqrt (q / ℓ ^ 3) * Real.sqrt D) * (q / a) := by ring
        _ ≤ (24 * c_r * Real.sqrt (q / ℓ ^ 3) * Real.sqrt D) * (3 * ℓ) :=
            mul_le_mul_of_nonneg_left hqa_le (by positivity)
        _ = 72 * c_r * (ℓ * Real.sqrt (q / ℓ ^ 3)) * Real.sqrt D := by ring
        _ = 72 * c_r * Real.sqrt (q / ℓ) * Real.sqrt D := by rw [h_l_sqrt]
    have hexp_dist : 24 * q * (c_r * q / (a * ℓ ^ 3) +
          c_r * (1 / a) * Real.sqrt (q / ℓ ^ 3) * Real.sqrt D) =
        24 * q * (c_r * q / (a * ℓ ^ 3)) +
          24 * q * (c_r * (1 / a) * Real.sqrt (q / ℓ ^ 3) * Real.sqrt D) := by ring
    rw [hexp_dist] at h1
    exact h1.trans (add_le_add ht1 ht2)
  have hD_quad : (Real.sqrt D) ^ 2 ≤
      M₁ * Real.sqrt (q / ℓ) * Real.sqrt D + M₂ * (Real.sqrt (q / ℓ)) ^ 2 := by
    have h2p_D : (2 / p) * D ≤
        (2 / p) * (B₀ - Coh) + (L12_u ^ 2 - L12_t ^ 2) / L11_0 + C_22 * q / ℓ ^ 2 := by
      have hlin : (2 / p) * (Coh + D) = (2 / p) * Coh + (2 / p) * D := by ring
      have hdiff_div : L12_u ^ 2 / L11_0 - L12_t ^ 2 / L11_0 =
          (L12_u ^ 2 - L12_t ^ 2) / L11_0 := by ring
      have hsub_B : (2 / p) * B₀ - (2 / p) * Coh = (2 / p) * (B₀ - Coh) := by ring
      linarith only [h22_lo, h22_hi, hlin, hdiff_div, hsub_B]
    have hcoh_term : (2 / p) * (B₀ - Coh) ≤ (8 * Real.pi * C_coh / p) * (q / ℓ) := by
      have hle_abs : B₀ - Coh ≤ |Coh - B₀| := by rw [abs_sub_comm Coh B₀]; exact le_abs_self _
      calc (2 / p) * (B₀ - Coh)
          ≤ (2 / p) * (C_coh * B₀ / ℓ) :=
            mul_le_mul_of_nonneg_left (hle_abs.trans hB_coh_err) (by positivity)
        _ = (8 * Real.pi * C_coh / p) * (q / ℓ) := by rw [hB0_def]; ring
    have hql2_le_ql : q / ℓ ^ 2 ≤ q / ℓ := div_le_div_of_nonneg_left hq_pos.le hℓ_pos hℓ_le_ℓ2
    have h72_ql : 72 * c_r * (q / ℓ ^ 2) ≤ 72 * c_r * (q / ℓ) :=
      mul_le_mul_of_nonneg_left hql2_le_ql (by positivity)
    have hC22_ql : C_22 * q / ℓ ^ 2 ≤ C_22 * (q / ℓ) := by
      have heq : C_22 * q / ℓ ^ 2 = C_22 * (q / ℓ ^ 2) := by ring
      rw [heq]; exact mul_le_mul_of_nonneg_left hql2_le_ql hC_22_pos.le
    have h2p_bound : (2 / p) * D ≤
        72 * c_r * Real.sqrt (q / ℓ) * Real.sqrt D +
          (8 * Real.pi * C_coh / p + 72 * c_r + C_22) * (q / ℓ) := by
      have hcomb : (8 * Real.pi * C_coh / p) * (q / ℓ) + 72 * c_r * (q / ℓ) + C_22 * (q / ℓ) =
          (8 * Real.pi * C_coh / p + 72 * c_r + C_22) * (q / ℓ) := by ring
      linarith only [h2p_D, hcoh_term, hL12_sq_div, h24qΔ, h72_ql, hC22_ql, hcomb]
    rw [Real.sq_sqrt hD_nn, Real.sq_sqrt (by positivity : 0 ≤ q / ℓ)]
    calc D = (p / 2) * ((2 / p) * D) := by field
      _ ≤ (p / 2) * (72 * c_r * Real.sqrt (q / ℓ) * Real.sqrt D +
            (8 * Real.pi * C_coh / p + 72 * c_r + C_22) * (q / ℓ)) :=
          mul_le_mul_of_nonneg_left h2p_bound (by positivity)
      _ = M₁ * Real.sqrt (q / ℓ) * Real.sqrt D + M₂ * (q / ℓ) := by rw [hM1_def, hM2_def]; ring
  have hsqrt_D : Real.sqrt D ≤ c_D * Real.sqrt (q / ℓ) := by
    rw [hc_D_def]
    exact quad_bootstrap_bound (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hM1_pos hM2_pos hD_quad
  have hsqrt_prod : Real.sqrt (q / ℓ ^ 3) * Real.sqrt (q / ℓ) = q / ℓ ^ 2 := by
    calc Real.sqrt (q / ℓ ^ 3) * Real.sqrt (q / ℓ)
        = Real.sqrt ((q / ℓ ^ 3) * (q / ℓ)) := (Real.sqrt_mul (by positivity) _).symm
      _ = Real.sqrt ((q / ℓ ^ 2) ^ 2) := congrArg Real.sqrt (by field)
      _ = q / ℓ ^ 2 := Real.sqrt_sq (by positivity)
  have hΔ_bound : |L12_t - L12_u| ≤ c_Δ * q / (a * ℓ ^ 2) := by
    have h1 : c_r * q / (a * ℓ ^ 3) ≤ c_r * q / (a * ℓ ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hℓ2_le_ℓ3 ha.le)
    have h2 : c_r * (1 / a) * Real.sqrt (q / ℓ ^ 3) * Real.sqrt D ≤
        (c_r * c_D) * q / (a * ℓ ^ 2) := by
      calc c_r * (1 / a) * Real.sqrt (q / ℓ ^ 3) * Real.sqrt D
          ≤ c_r * (1 / a) * Real.sqrt (q / ℓ ^ 3) * (c_D * Real.sqrt (q / ℓ)) :=
            mul_le_mul_of_nonneg_left hsqrt_D (by positivity)
        _ = (c_r * c_D) * (1 / a) * (Real.sqrt (q / ℓ ^ 3) * Real.sqrt (q / ℓ)) := by ring
        _ = (c_r * c_D) * (1 / a) * (q / ℓ ^ 2) := by rw [hsqrt_prod]
        _ = (c_r * c_D) * q / (a * ℓ ^ 2) := by ring
    have hsum : c_r * q / (a * ℓ ^ 2) + (c_r * c_D) * q / (a * ℓ ^ 2) =
        c_Δ * q / (a * ℓ ^ 2) := by rw [hc_Δ_def]; ring
    rw [← hsum]
    exact hΔ_rec.trans (add_le_add h1 h2)
  have hNt_err : |L12_t - N₀| ≤ c_Nt * N₀ / ℓ := by
    have htri : |L12_t - N₀| ≤ |L12_t - L12_u| + |L12_u - N₀| := by
      have hsplit : L12_t - N₀ = (L12_t - L12_u) + (L12_u - N₀) := by ring
      rw [hsplit]; exact abs_add_le _ _
    have hΔ_l : c_Δ * q / (a * ℓ ^ 2) ≤ c_Δ * q / (a * ℓ) := by
      have hc_Δ_pos : 0 < c_Δ := by rw [hc_Δ_def]; positivity
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hℓ_le_ℓ2 ha.le)
    have heq : c_Δ * q / (a * ℓ) + c_Nu * N₀ / ℓ = c_Nt * N₀ / ℓ := by
      rw [hc_Nt_def, hN0_def]; field
    rw [← heq]
    exact htri.trans (add_le_add (hΔ_bound.trans hΔ_l) hNu_err)
  have hNt_abs_le : |L12_t| ≤ 2 * N₀ := by
    have h1 : |L12_t - N₀| ≤ N₀ := by
      calc |L12_t - N₀| ≤ c_Nt * N₀ / ℓ := hNt_err
        _ = N₀ * (c_Nt / ℓ) := by ring
        _ ≤ N₀ * 1 := mul_le_mul_of_nonneg_left ((div_le_one₀ hℓ_pos).mpr hℓ_Nt) hN0_pos.le
        _ = N₀ := mul_one _
    have h2 := abs_le.mp h1
    rw [abs_le]
    constructor <;> linarith only [h2.1, h2.2, hN0_pos]
  exact ⟨hL12_sq_div, hΔ_bound, hNt_err, hNt_abs_le⟩

private lemma kuwabara_schur_bounds
    {p a ℓ q N₀ A₀ B₀ L11_0 L11_t Coh L12_u L12_t L22_t D B_EK
      C_coh C_11_t C_22 c_Δ c_BEK : ℝ}
    (hp : 0 < p) (ha : 0 < a) (hℓ1 : 1 ≤ ℓ) (hq_pos : 0 < q) (hqa_le : q / a ≤ 3 * ℓ)
    (hN0_def : N₀ = 8 * Real.pi * q / (9 * a))
    (hA0_def : A₀ = 8 * Real.pi / (27 * a))
    (hB0_def : B₀ = 4 * Real.pi * q)
    (hBEK_def : B_EK = (p / 2) * (L22_t - L12_t ^ 2 / L11_t))
    (hC_coh_pos : 0 < C_coh) (hC_11_t_pos : 0 < C_11_t)
    (hC_22_pos : 0 < C_22) (hc_Δ_pos : 0 < c_Δ)
    (hc_BEK_def : c_BEK = C_coh + 8 * p * C_11_t + p * (72 * c_Δ + C_22) / (8 * Real.pi))
    (hℓ_BEK : 2 * c_BEK ≤ ℓ)
    (hA0_lo : A₀ / 2 ≤ L11_0) (hAt_lo : A₀ / 2 ≤ L11_t)
    (h11t_lo : L11_0 * (1 - C_11_t / ℓ ^ 2) ≤ L11_t) (h11t_hi : L11_t ≤ L11_0)
    (hB_coh_err : |Coh - B₀| ≤ C_coh * B₀ / ℓ)
    (hL12_sq_div : (L12_u ^ 2 - L12_t ^ 2) / L11_0 ≤ 24 * q * |L12_t - L12_u|)
    (hΔ_bound : |L12_t - L12_u| ≤ c_Δ * q / (a * ℓ ^ 2))
    (hNt_abs_le : |L12_t| ≤ 2 * N₀) (hD_nn : 0 ≤ D)
    (h22_lo : (2 / p) * (Coh + D) + L12_t ^ 2 / L11_0 ≤ L22_t)
    (h22_hi : L22_t ≤ (2 / p) * B₀ + L12_u ^ 2 / L11_0 + C_22 * q / ℓ ^ 2) :
    |B_EK - B₀| ≤ c_BEK * B₀ / ℓ ∧ B₀ / 2 ≤ B_EK := by
  obtain ⟨hℓ_pos, hℓ_le_ℓ2, _, _⟩ := kuwabara_ell_pows hℓ1
  have hN0_pos : 0 < N₀ := by rw [hN0_def]; positivity
  have hA0_pos : 0 < A₀ := by rw [hA0_def]; positivity
  have hB0_pos : 0 < B₀ := by rw [hB0_def]; positivity
  have hL11_t_pos : 0 < L11_t := lt_of_lt_of_le (by positivity) hAt_lo
  have hL11_0_pos : 0 < L11_0 := lt_of_lt_of_le (by positivity) hA0_lo
  have hBEK_err : |B_EK - B₀| ≤ c_BEK * B₀ / ℓ := by
    have h_div_mono : L12_t ^ 2 / L11_0 ≤ L12_t ^ 2 / L11_t :=
      div_le_div_of_nonneg_left (sq_nonneg _) hL11_t_pos h11t_hi
    have h_upper_S : L22_t - L12_t ^ 2 / L11_t - (2 / p) * B₀ ≤
        (72 * c_Δ + C_22) * (q / ℓ) := by
      have h1 : L22_t - L12_t ^ 2 / L11_t - (2 / p) * B₀ ≤
          (L12_u ^ 2 - L12_t ^ 2) / L11_0 + C_22 * q / ℓ ^ 2 := by
        have hdiff_div : L12_u ^ 2 / L11_0 - L12_t ^ 2 / L11_0 =
            (L12_u ^ 2 - L12_t ^ 2) / L11_0 := by ring
        linarith only [h22_hi, h_div_mono, hdiff_div]
      have h24_bound : 24 * q * |L12_t - L12_u| ≤ 72 * c_Δ * (q / ℓ) := by
        calc 24 * q * |L12_t - L12_u|
            ≤ 24 * q * (c_Δ * q / (a * ℓ ^ 2)) := mul_le_mul_of_nonneg_left hΔ_bound (by positivity)
          _ = (24 * c_Δ * (q / ℓ ^ 2)) * (q / a) := by ring
          _ ≤ (24 * c_Δ * (q / ℓ ^ 2)) * (3 * ℓ) := mul_le_mul_of_nonneg_left hqa_le (by positivity)
          _ = 72 * c_Δ * (q / ℓ) := by field
      have hC22_bound : C_22 * q / ℓ ^ 2 ≤ C_22 * (q / ℓ) := by
        have heq : C_22 * q / ℓ ^ 2 = C_22 * (q / ℓ ^ 2) := by ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left hq_pos.le hℓ_pos hℓ_le_ℓ2) hC_22_pos.le
      have hcomb : 72 * c_Δ * (q / ℓ) + C_22 * (q / ℓ) = (72 * c_Δ + C_22) * (q / ℓ) := by ring
      linarith only [h1, hL12_sq_div, h24_bound, hC22_bound, hcomb]
    have h_upper_BEK : B_EK - B₀ ≤ c_BEK * B₀ / ℓ := by
      have hid : B_EK - B₀ = (p / 2) * (L22_t - L12_t ^ 2 / L11_t - (2 / p) * B₀) := by
        rw [hBEK_def]; field
      rw [hid]
      calc (p / 2) * (L22_t - L12_t ^ 2 / L11_t - (2 / p) * B₀)
          ≤ (p / 2) * ((72 * c_Δ + C_22) * (q / ℓ)) :=
            mul_le_mul_of_nonneg_left h_upper_S (by positivity)
        _ = (p * (72 * c_Δ + C_22) / (8 * Real.pi)) * B₀ / ℓ := by rw [hB0_def]; field
        _ ≤ c_BEK * B₀ / ℓ := by
            refine div_le_div_of_nonneg_right ?_ hℓ_pos.le
            refine mul_le_mul_of_nonneg_right ?_ hB0_pos.le
            have h8p : 0 < 8 * p * C_11_t := by positivity
            linarith only [hc_BEK_def, hC_coh_pos, h8p]
    have h_L11_shift : L12_t ^ 2 / L11_t - L12_t ^ 2 / L11_0 ≤ 16 * C_11_t * B₀ / ℓ := by
      have h_eq : L12_t ^ 2 / L11_t - L12_t ^ 2 / L11_0 =
          L12_t ^ 2 * ((L11_0 - L11_t) / L11_0) / L11_t := by field
      have hNt_sq : L12_t ^ 2 ≤ (2 * N₀) ^ 2 := by
        calc L12_t ^ 2 = |L12_t| * |L12_t| := by rw [← sq_abs, sq]
          _ ≤ (2 * N₀) * (2 * N₀) :=
              mul_le_mul hNt_abs_le hNt_abs_le (abs_nonneg _) (mul_nonneg zero_le_two hN0_pos.le)
          _ = (2 * N₀) ^ 2 := (sq _).symm
      have h11_rel_nn : 0 ≤ (L11_0 - L11_t) / L11_0 :=
        div_nonneg (sub_nonneg.mpr h11t_hi) hL11_0_pos.le
      have h11_rel_le : (L11_0 - L11_t) / L11_0 ≤ C_11_t / ℓ ^ 2 := by
        rw [div_le_iff₀ hL11_0_pos]
        have hid : L11_0 - L11_0 * (1 - C_11_t / ℓ ^ 2) = (C_11_t / ℓ ^ 2) * L11_0 := by ring
        linarith only [h11t_lo, hid]
      rw [h_eq]
      calc L12_t ^ 2 * ((L11_0 - L11_t) / L11_0) / L11_t
          ≤ ((2 * N₀) ^ 2 * (C_11_t / ℓ ^ 2)) / (A₀ / 2) :=
            div_le_div₀ (by positivity)
              (mul_le_mul hNt_sq h11_rel_le h11_rel_nn (by positivity))
              (by positivity) hAt_lo
        _ = ((16 / 3) * C_11_t * (B₀ / ℓ ^ 2)) * (q / a) := by
            rw [hN0_def, hA0_def, hB0_def]; field
        _ ≤ ((16 / 3) * C_11_t * (B₀ / ℓ ^ 2)) * (3 * ℓ) :=
            mul_le_mul_of_nonneg_left hqa_le (by positivity)
        _ = 16 * C_11_t * B₀ / ℓ := by field
    have h_lower_BEK : B₀ - B_EK ≤ c_BEK * B₀ / ℓ := by
      have h1 : B₀ - B_EK ≤ (B₀ - Coh) +
          (p / 2) * (L12_t ^ 2 / L11_t - L12_t ^ 2 / L11_0) := by
        have hid : B₀ - B_EK =
            (B₀ - Coh) - D +
              (p / 2) * (L12_t ^ 2 / L11_t - L12_t ^ 2 / L11_0) -
              (p / 2) * (L22_t - ((2 / p) * (Coh + D) + L12_t ^ 2 / L11_0)) := by
          rw [hBEK_def]; field
        have h_var_nn : 0 ≤ (p / 2) * (L22_t - ((2 / p) * (Coh + D) + L12_t ^ 2 / L11_0)) :=
          mul_nonneg (by positivity) (sub_nonneg.mpr h22_lo)
        linarith only [hid, hD_nn, h_var_nn]
      have hcoh_le : B₀ - Coh ≤ C_coh * B₀ / ℓ := by
        have hle_abs : B₀ - Coh ≤ |Coh - B₀| := by rw [abs_sub_comm Coh B₀]; exact le_abs_self _
        exact hle_abs.trans hB_coh_err
      have hshift_p : (p / 2) * (L12_t ^ 2 / L11_t - L12_t ^ 2 / L11_0) ≤
          (8 * p * C_11_t) * B₀ / ℓ := by
        calc (p / 2) * (L12_t ^ 2 / L11_t - L12_t ^ 2 / L11_0)
            ≤ (p / 2) * (16 * C_11_t * B₀ / ℓ) :=
              mul_le_mul_of_nonneg_left h_L11_shift (by positivity)
          _ = (8 * p * C_11_t) * B₀ / ℓ := by ring
      have hsum_le : C_coh * B₀ / ℓ + (8 * p * C_11_t) * B₀ / ℓ ≤ c_BEK * B₀ / ℓ := by
        have hextra : 0 ≤ (p * (72 * c_Δ + C_22) / (8 * Real.pi)) * B₀ / ℓ := by positivity
        have heq : C_coh * B₀ / ℓ + (8 * p * C_11_t) * B₀ / ℓ +
            (p * (72 * c_Δ + C_22) / (8 * Real.pi)) * B₀ / ℓ = c_BEK * B₀ / ℓ := by
          rw [hc_BEK_def]; ring
        linarith only [hextra, heq]
      linarith only [h1, hcoh_le, hshift_p, hsum_le]
    rw [abs_le]
    exact ⟨by linarith only [h_lower_BEK], h_upper_BEK⟩
  have hBEK_half : |B_EK - B₀| ≤ B₀ / 2 := by
    calc |B_EK - B₀| ≤ c_BEK * B₀ / ℓ := hBEK_err
      _ = (B₀ / 2) * ((2 * c_BEK) / ℓ) := by ring
      _ ≤ (B₀ / 2) * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one₀ hℓ_pos).mpr hℓ_BEK) (by positivity)
      _ = B₀ / 2 := mul_one _
  have hBEK_lo : B₀ / 2 ≤ B_EK := by linarith only [(abs_le.mp hBEK_half).1]
  exact ⟨hBEK_err, hBEK_lo⟩

private lemma step8_kuwabara_bounds (m z_c : ℝ) (K : SphericalKuwabaraInputs m z_c) :
    let p := m / z_c ^ 2
    let β_stag := fun a : ℝ => (p / 2) * (K.L12_stag a) ^ 2 / (K.L11_0 a * K.C_oh_true a)
    let β_migr := fun a : ℝ => (p / 2) * (K.L12_true a) ^ 2 / (K.L11_true a * K.C_oh_true a)
    let β_EK := fun a : ℝ =>
      (K.L12_true a) ^ 2 / (K.L11_true a * K.L22_true a - (K.L12_true a) ^ 2)
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ a : ℝ, 0 < a → a < δ →
      |β_stag a - p * Real.log (1 / a)| ≤ C * Real.log (Real.log (1 / a)) ∧
      |β_migr a - p * Real.log (1 / a)| ≤ C * Real.log (Real.log (1 / a)) ∧
      |β_EK a - p * Real.log (1 / a)| ≤ C * Real.log (Real.log (1 / a)) := by
  intro p β_stag β_migr β_EK
  have hm : 0 < m := K.hm
  have hzc : 0 < z_c := K.hz_c
  have hp : 0 < p := by dsimp only [p]; positivity
  have hexp1_pos : 0 < Real.exp 1 := Real.exp_pos 1
  obtain ⟨C_Q, hC_Q_pos, hQ_exc⟩ := K.hQ_exc_bound
  obtain ⟨C_coh, hC_coh_pos, hCoh⟩ := K.hCoh_bounds
  obtain ⟨C_11_0, hC_11_0_pos, hL11_0⟩ := K.hL11_0_bounds
  obtain ⟨C_12_u, hC_12_u_pos, hL12_u⟩ := K.hL12_unif_bounds
  obtain ⟨C_12_s, hC_12_s_pos, hL12_s⟩ := K.hL12_stag_bounds
  obtain ⟨C_11_t, hC_11_t_pos, hL11_t⟩ := K.hL11_true_bounds
  obtain ⟨C_rec, hC_rec_pos, hL12_rec⟩ := K.hL12_recip
  obtain ⟨C_22, hC_22_pos, hL22⟩ := K.hL22_var
  obtain ⟨c_A0, hc_A0_def⟩ : ∃ x : ℝ, x = 27 * C_11_0 / (8 * Real.pi) := ⟨_, rfl⟩
  obtain ⟨c_At, hc_At_def⟩ : ∃ x : ℝ, x = c_A0 + 2 * C_11_t := ⟨_, rfl⟩
  obtain ⟨c_Nu, hc_Nu_def⟩ : ∃ x : ℝ, x = 9 * C_12_u / (8 * Real.pi) := ⟨_, rfl⟩
  obtain ⟨c_Ns, hc_Ns_def⟩ : ∃ x : ℝ, x = 9 * (C_12_u + C_12_s) / (8 * Real.pi) := ⟨_, rfl⟩
  obtain ⟨c_r, hc_r_def⟩ : ∃ x : ℝ, x = C_rec * Real.sqrt C_Q := ⟨_, rfl⟩
  obtain ⟨M₁, hM1_def⟩ : ∃ x : ℝ, x = (p / 2) * (72 * c_r) := ⟨_, rfl⟩
  obtain ⟨M₂, hM2_def⟩ : ∃ x : ℝ, x = (p / 2) * (8 * Real.pi * C_coh / p + 72 * c_r + C_22) :=
    ⟨_, rfl⟩
  obtain ⟨c_D, hc_D_def⟩ : ∃ x : ℝ, x = M₁ + Real.sqrt M₂ := ⟨_, rfl⟩
  obtain ⟨c_Δ, hc_Δ_def⟩ : ∃ x : ℝ, x = c_r * (1 + c_D) := ⟨_, rfl⟩
  obtain ⟨c_Nt, hc_Nt_def⟩ : ∃ x : ℝ, x = 9 * c_Δ / (8 * Real.pi) + c_Nu := ⟨_, rfl⟩
  obtain ⟨c_BEK, hc_BEK_def⟩ :
      ∃ x : ℝ, x = C_coh + 8 * p * C_11_t + p * (72 * c_Δ + C_22) / (8 * Real.pi) := ⟨_, rfl⟩
  have hc_A0_pos : 0 < c_A0 := by rw [hc_A0_def]; positivity
  have hc_At_pos : 0 < c_At := by rw [hc_At_def]; positivity
  have hc_Nu_pos : 0 < c_Nu := by rw [hc_Nu_def]; positivity
  have hc_Ns_pos : 0 < c_Ns := by rw [hc_Ns_def]; positivity
  have hc_r_pos : 0 < c_r := by rw [hc_r_def]; exact mul_pos hC_rec_pos (Real.sqrt_pos.mpr hC_Q_pos)
  have hM1_pos : 0 < M₁ := by rw [hM1_def]; positivity
  have hM2_pos : 0 < M₂ := by rw [hM2_def]; positivity
  have hc_D_pos : 0 < c_D := by rw [hc_D_def]; exact add_pos hM1_pos (Real.sqrt_pos.mpr hM2_pos)
  have hc_Δ_pos : 0 < c_Δ := by rw [hc_Δ_def]; positivity
  have hc_Nt_pos : 0 < c_Nt := by rw [hc_Nt_def]; positivity
  have hc_BEK_pos : 0 < c_BEK := by rw [hc_BEK_def]; positivity
  obtain ⟨L_min, hL_min_def⟩ : ∃ x : ℝ,
      x = 4 + Real.exp 1 + 2 * c_A0 + 2 * c_At + 2 * C_coh + 2 * c_Nu + 2 * c_Ns +
        2 * c_Nt + 2 * c_BEK := ⟨_, rfl⟩
  obtain ⟨C_stag, hC_stag_def⟩ : ∃ x : ℝ, x = 4 * (3 * c_Ns + 2 * c_A0 + C_coh) * p + p := ⟨_, rfl⟩
  obtain ⟨C_migr, hC_migr_def⟩ : ∃ x : ℝ, x = 4 * (3 * c_Nt + 2 * c_At + C_coh) * p + p := ⟨_, rfl⟩
  obtain ⟨C_EK, hC_EK_def⟩ : ∃ x : ℝ, x = 4 * (3 * c_Nt + 2 * c_At + c_BEK) * p + p := ⟨_, rfl⟩
  obtain ⟨C, hC_def⟩ : ∃ x : ℝ, x = C_stag + C_migr + C_EK := ⟨_, rfl⟩
  obtain ⟨δ, hδ_def⟩ : ∃ x : ℝ, x = Real.exp (-L_min) := ⟨_, rfl⟩
  have hC_stag_pos : 0 < C_stag := by rw [hC_stag_def]; positivity
  have hC_migr_pos : 0 < C_migr := by rw [hC_migr_def]; positivity
  have hC_EK_pos : 0 < C_EK := by rw [hC_EK_def]; positivity
  have hC_pos : 0 < C := by rw [hC_def]; positivity
  have hδ_pos : 0 < δ := by rw [hδ_def]; exact Real.exp_pos (-L_min)
  refine ⟨C, δ, hC_pos, hδ_pos, ?_⟩
  intro a ha ha_lt
  have hL4_strict : 4 < L_min := by
    linarith only [hL_min_def, hexp1_pos, hc_A0_pos, hc_At_pos, hC_coh_pos, hc_Nu_pos,
      hc_Ns_pos, hc_Nt_pos, hc_BEK_pos]
  have hδ_lt_e2 : δ < Real.exp (-2) := by
    rw [hδ_def]
    exact Real.exp_lt_exp.mpr (by linarith only [hL4_strict])
  have ha_e2 : a < Real.exp (-2) := ha_lt.trans hδ_lt_e2
  have he2_lt_1 : Real.exp (-2) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
  have ha1 : a < 1 := ha_e2.trans he2_lt_1
  have h_inv_gt : Real.exp L_min < 1 / a := by
    rw [lt_div_iff₀ ha]
    have ha_lt' : a < Real.exp (-L_min) := hδ_def ▸ ha_lt
    calc Real.exp L_min * a
        < Real.exp L_min * Real.exp (-L_min) :=
          mul_lt_mul_of_pos_left ha_lt' (Real.exp_pos L_min)
      _ = Real.exp (L_min + -L_min) := (Real.exp_add _ _).symm
      _ = 1 := by
          have hz : L_min + -L_min = 0 := by ring
          rw [hz, Real.exp_zero]
  obtain ⟨ℓ, hℓ_def⟩ : ∃ x : ℝ, x = Real.log (1 / a) := ⟨_, rfl⟩
  obtain ⟨q, hq_def⟩ : ∃ x : ℝ, x = 3 * a * ℓ - 2 * a * Real.log ℓ := ⟨_, rfl⟩
  have hL_lt : L_min < ℓ := by
    rw [hℓ_def]
    have h1 := Real.log_lt_log (Real.exp_pos L_min) h_inv_gt
    rwa [Real.log_exp L_min] at h1
  have hℓ4 : 4 ≤ ℓ := by linarith only [hL4_strict, hL_lt]
  have hℓ1 : 1 ≤ ℓ := by linarith only [hℓ4]
  have hexp1_le : Real.exp 1 ≤ ℓ := by
    linarith only [hL_min_def, hL_lt, hc_A0_pos, hc_At_pos, hC_coh_pos, hc_Nu_pos,
      hc_Ns_pos, hc_Nt_pos, hc_BEK_pos]
  have hlogℓ1 : 1 ≤ Real.log ℓ := by
    have h1 := Real.log_le_log (Real.exp_pos 1) hexp1_le
    rwa [Real.log_exp 1] at h1
  have hℓ4_log : 4 ≤ Real.log (1 / a) := hℓ_def ▸ hℓ4
  obtain ⟨_, _, hlogℓ_nn, _, _, hq_hi, hq_pos, _, _,
    _, _, _, hal_le_1, _, _, _⟩ := kuwabara_q_basic ha ha1 hℓ4_log
  rw [← hℓ_def] at hlogℓ_nn hq_hi hq_pos hal_le_1
  rw [← hq_def] at hq_hi hq_pos
  have hqa_le : q / a ≤ 3 * ℓ := by
    rw [div_le_iff₀ ha]
    calc q ≤ 3 * a * ℓ := hq_hi
      _ = 3 * ℓ * a := by ring
  obtain ⟨N₀, hN0_def⟩ : ∃ x : ℝ, x = 8 * Real.pi * q / (9 * a) := ⟨_, rfl⟩
  obtain ⟨A₀, hA0_def⟩ : ∃ x : ℝ, x = 8 * Real.pi / (27 * a) := ⟨_, rfl⟩
  obtain ⟨B₀, hB0_def⟩ : ∃ x : ℝ, x = 4 * Real.pi * q := ⟨_, rfl⟩
  have hN0_pos : 0 < N₀ := by rw [hN0_def]; positivity
  have hA0_pos : 0 < A₀ := by rw [hA0_def]; positivity
  have hB0_pos : 0 < B₀ := by rw [hB0_def]; positivity
  have h_lead : (p / 2) * N₀ ^ 2 / (A₀ * B₀) = p * q / (3 * a) := by
    rw [hN0_def, hA0_def, hB0_def]; field
  have hℓ_2cA0 : 2 * c_A0 ≤ ℓ := by
    linarith only [hL_min_def, hL_lt, hexp1_pos, hc_At_pos, hC_coh_pos, hc_Nu_pos,
      hc_Ns_pos, hc_Nt_pos, hc_BEK_pos]
  have hℓ_2cAt : 2 * c_At ≤ ℓ := by
    linarith only [hL_min_def, hL_lt, hexp1_pos, hc_A0_pos, hC_coh_pos, hc_Nu_pos,
      hc_Ns_pos, hc_Nt_pos, hc_BEK_pos]
  have hℓ_2coh : 2 * C_coh ≤ ℓ := by
    linarith only [hL_min_def, hL_lt, hexp1_pos, hc_A0_pos, hc_At_pos, hc_Nu_pos,
      hc_Ns_pos, hc_Nt_pos, hc_BEK_pos]
  have hℓ_coh : C_coh ≤ ℓ := by linarith only [hℓ_2coh, hC_coh_pos]
  have hℓ_2cNu : 2 * c_Nu ≤ ℓ := by
    linarith only [hL_min_def, hL_lt, hexp1_pos, hc_A0_pos, hc_At_pos, hC_coh_pos,
      hc_Ns_pos, hc_Nt_pos, hc_BEK_pos]
  have hℓ_Nu : c_Nu ≤ ℓ := by linarith only [hℓ_2cNu, hc_Nu_pos]
  have hℓ_2cNs : 2 * c_Ns ≤ ℓ := by
    linarith only [hL_min_def, hL_lt, hexp1_pos, hc_A0_pos, hc_At_pos, hC_coh_pos,
      hc_Nu_pos, hc_Nt_pos, hc_BEK_pos]
  have hℓ_Ns : c_Ns ≤ ℓ := by linarith only [hℓ_2cNs, hc_Ns_pos]
  have hℓ_2cNt : 2 * c_Nt ≤ ℓ := by
    linarith only [hL_min_def, hL_lt, hexp1_pos, hc_A0_pos, hc_At_pos, hC_coh_pos,
      hc_Nu_pos, hc_Ns_pos, hc_BEK_pos]
  have hℓ_Nt : c_Nt ≤ ℓ := by linarith only [hℓ_2cNt, hc_Nt_pos]
  have hℓ_2BEK : 2 * c_BEK ≤ ℓ := by
    linarith only [hL_min_def, hL_lt, hexp1_pos, hc_A0_pos, hc_At_pos, hC_coh_pos,
      hc_Nu_pos, hc_Ns_pos, hc_Nt_pos]
  have hℓ_BEK : c_BEK ≤ ℓ := by linarith only [hℓ_2BEK, hc_BEK_pos]
  have hL11_0_a : |K.L11_0 a - A₀| ≤ C_11_0 := hA0_def ▸ hL11_0 a ha ha_e2
  obtain ⟨h11t_lo, h11t_hi⟩ :
      K.L11_0 a * (1 - C_11_t / Real.log (1 / a) ^ 2) ≤ K.L11_true a ∧
      K.L11_true a ≤ K.L11_0 a := hL11_t a ha ha_e2
  rw [← hℓ_def] at h11t_lo
  obtain ⟨hcoh_lo, hcoh_hi⟩ :
      4 * Real.pi * (3 * a * Real.log (1 / a) - 2 * a * Real.log (Real.log (1 / a))) *
        (1 - C_coh / Real.log (1 / a) ^ 3) ≤ K.C_oh_true a ∧
      K.C_oh_true a ≤
        4 * Real.pi * (3 * a * Real.log (1 / a) - 2 * a * Real.log (Real.log (1 / a))) :=
    hCoh a ha ha_e2
  rw [← hℓ_def, ← hq_def, ← hB0_def] at hcoh_lo hcoh_hi
  have hL12_u_a : |K.L12_unif a -
      4 * Real.pi * (3 * a * Real.log (1 / a) - 2 * a * Real.log (Real.log (1 / a))) *
        (2 / (9 * a))| ≤
      C_12_u * (3 * a * Real.log (1 / a) - 2 * a * Real.log (Real.log (1 / a))) /
        (a * Real.log (1 / a)) := hL12_u a ha ha_e2
  rw [← hℓ_def, ← hq_def] at hL12_u_a
  have hL12_s_a : |K.L12_stag a - K.L12_unif a| ≤
      C_12_s * (3 * a * Real.log (1 / a) - 2 * a * Real.log (Real.log (1 / a))) /
        (a * Real.log (1 / a)) := hL12_s a ha ha_e2
  rw [← hℓ_def, ← hq_def] at hL12_s_a
  have hD_nn : 0 ≤ K.D_eta a := K.hD_nn a ha ha_e2
  obtain ⟨_, hQ_le⟩ : 0 ≤ K.Q_exc a ∧
      K.Q_exc a ≤ C_Q * (3 * a * Real.log (1 / a) - 2 * a * Real.log (Real.log (1 / a))) /
        Real.log (1 / a) ^ 3 := hQ_exc a ha ha_e2
  rw [← hℓ_def, ← hq_def] at hQ_le
  have hL12_rec_a : |K.L12_true a - K.L12_unif a| ≤
      C_rec * (1 / a) * Real.sqrt (K.Q_exc a) *
        (Real.sqrt ((3 * a * Real.log (1 / a) - 2 * a * Real.log (Real.log (1 / a))) /
          Real.log (1 / a) ^ 3) + Real.sqrt (K.D_eta a)) := hL12_rec a ha ha_e2
  rw [← hℓ_def, ← hq_def] at hL12_rec_a
  obtain ⟨h22_lo, h22_hi⟩ :
      (2 * z_c ^ 2 / m) * (K.C_oh_true a + K.D_eta a) + (K.L12_true a) ^ 2 / K.L11_0 a ≤
        K.L22_true a ∧
      K.L22_true a ≤
        (2 * z_c ^ 2 / m) *
          (4 * Real.pi * (3 * a * Real.log (1 / a) - 2 * a * Real.log (Real.log (1 / a)))) +
          (K.L12_unif a) ^ 2 / K.L11_0 a +
          C_22 * (3 * a * Real.log (1 / a) - 2 * a * Real.log (Real.log (1 / a))) /
            Real.log (1 / a) ^ 2 := hL22 a ha ha_e2
  have h2zc_p : 2 * z_c ^ 2 / m = 2 / p := by dsimp only [p]; field
  rw [h2zc_p] at h22_lo
  rw [← hℓ_def, ← hq_def, h2zc_p, ← hB0_def] at h22_hi
  obtain ⟨⟨hA0_err, hA0_lo, _⟩, ⟨hAt_err, hAt_lo⟩⟩ :=
    kuwabara_L11_bounds ha hℓ1 hal_le_1 hA0_def hC_11_0_pos hC_11_t_pos
      hc_A0_def hc_At_def hℓ_2cA0 hℓ_2cAt hL11_0_a h11t_lo h11t_hi
  obtain ⟨⟨hB_coh_err, hB_coh_lo⟩, ⟨hNu_err, hNu_abs_le, hNs_err⟩⟩ :=
    kuwabara_Coh_L12stag_bounds ha hℓ1 hq_pos hB0_def hN0_def
      hC_coh_pos hc_Nu_def hc_Ns_def
      hℓ_2coh hℓ_Nu hcoh_lo hcoh_hi hL12_u_a hL12_s_a
  obtain ⟨hL12_sq_div, hΔ_bound, hNt_err, hNt_abs_le⟩ :=
    kuwabara_coupled_bootstrap hp ha hℓ1 hq_pos hqa_le
      hN0_def hA0_def hB0_def
      hC_Q_pos hC_coh_pos hC_rec_pos hC_22_pos
      hc_r_def hM1_def hM2_def hc_D_def hc_Δ_def hc_Nt_def
      hℓ_Nt hA0_lo hB_coh_err hNu_err hNu_abs_le
      hD_nn hQ_le hL12_rec_a h22_lo h22_hi
  obtain ⟨B_EK, hBEK_def⟩ : ∃ x : ℝ,
      x = (p / 2) * (K.L22_true a - (K.L12_true a) ^ 2 / K.L11_true a) := ⟨_, rfl⟩
  obtain ⟨hBEK_err, hBEK_lo⟩ :=
    kuwabara_schur_bounds hp ha hℓ1 hq_pos hqa_le
      hN0_def hA0_def hB0_def hBEK_def
      hC_coh_pos hC_11_t_pos hC_22_pos hc_Δ_pos hc_BEK_def
      hℓ_2BEK hA0_lo hAt_lo h11t_lo h11t_hi
      hB_coh_err hL12_sq_div hΔ_bound hNt_abs_le
      hD_nn h22_lo h22_hi
  have h_stag_raw : |β_stag a - p * ℓ| ≤ C_stag * Real.log ℓ := by
    dsimp only [β_stag]
    rw [hC_stag_def]
    exact ratio_kuwabara_perturbation hp ha hℓ1 hlogℓ1 hq_pos hq_def hq_hi
      hN0_pos hA0_pos hB0_pos h_lead
      hc_Ns_pos.le hc_A0_pos.le hC_coh_pos.le
      hℓ_Ns hℓ_coh
      hNs_err hA0_err hA0_lo hB_coh_err hB_coh_lo
  have h_migr_raw : |β_migr a - p * ℓ| ≤ C_migr * Real.log ℓ := by
    dsimp only [β_migr]
    rw [hC_migr_def]
    exact ratio_kuwabara_perturbation hp ha hℓ1 hlogℓ1 hq_pos hq_def hq_hi
      hN0_pos hA0_pos hB0_pos h_lead
      hc_Nt_pos.le hc_At_pos.le hC_coh_pos.le
      hℓ_Nt hℓ_coh
      hNt_err hAt_err hAt_lo hB_coh_err hB_coh_lo
  have hL11_t_pos : 0 < K.L11_true a := lt_of_lt_of_le (by positivity) hAt_lo
  have hBEK_pos : 0 < B_EK := lt_of_lt_of_le (by positivity) hBEK_lo
  have hden_EK_eq : K.L11_true a * K.L22_true a - (K.L12_true a) ^ 2 =
      (2 / p) * (K.L11_true a * B_EK) := by
    rw [hBEK_def]; field
  have hβEK_eq : β_EK a = (p / 2) * (K.L12_true a) ^ 2 / (K.L11_true a * B_EK) := by
    dsimp only [β_EK]
    rw [hden_EK_eq]; field
  have h_EK_raw : |β_EK a - p * ℓ| ≤ C_EK * Real.log ℓ := by
    rw [hβEK_eq, hC_EK_def]
    exact ratio_kuwabara_perturbation hp ha hℓ1 hlogℓ1 hq_pos hq_def hq_hi
      hN0_pos hA0_pos hB0_pos h_lead
      hc_Nt_pos.le hc_At_pos.le hc_BEK_pos.le
      hℓ_Nt hℓ_BEK
      hNt_err hAt_err hAt_lo hBEK_err hBEK_lo
  rw [← hℓ_def]
  refine ⟨?_, ?_, ?_⟩
  · exact h_stag_raw.trans
      (mul_le_mul_of_nonneg_right (by linarith only [hC_def, hC_migr_pos, hC_EK_pos]) hlogℓ_nn)
  · exact h_migr_raw.trans
      (mul_le_mul_of_nonneg_right (by linarith only [hC_def, hC_stag_pos, hC_EK_pos]) hlogℓ_nn)
  · exact h_EK_raw.trans
      (mul_le_mul_of_nonneg_right (by linarith only [hC_def, hC_stag_pos, hC_migr_pos]) hlogℓ_nn)

private lemma tendsto_log_one_div_atTop :
    Tendsto (fun a : ℝ => Real.log (1 / a)) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have h1 : Tendsto (fun a : ℝ => a⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    tendsto_inv_nhdsGT_zero
  have h2 : Tendsto (fun a : ℝ => Real.log a⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    Real.tendsto_log_atTop.comp h1
  simpa only [one_div] using h2

private lemma tendsto_log_log_div_log :
    Tendsto (fun a : ℝ => Real.log (Real.log (1 / a)) / Real.log (1 / a))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  exact h1.comp tendsto_log_one_div_atTop

private lemma tendsto_div_p_log_of_abs_sub_le {f : ℝ → ℝ} {p C δ : ℝ}
    (hp : 0 < p) (_hC : 0 < C) (hδ : 0 < δ)
    (hb : ∀ a : ℝ, 0 < a → a < δ →
      |f a - p * Real.log (1 / a)| ≤ C * Real.log (Real.log (1 / a))) :
    Tendsto (fun a : ℝ => f a / (p * Real.log (1 / a)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  let E : ℝ → ℝ := fun a => (C / p) * (Real.log (Real.log (1 / a)) / Real.log (1 / a))
  have hE : Tendsto E (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [E, mul_zero] using tendsto_log_log_div_log.const_mul (C / p)
  have hg : Tendsto (fun a : ℝ => 1 - E a) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hE
  have hh : Tendsto (fun a : ℝ => 1 + E a) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add hE
  have h_ev : ∀ᶠ a in nhdsWithin 0 (Set.Ioi 0),
      1 - E a ≤ f a / (p * Real.log (1 / a)) ∧ f a / (p * Real.log (1 / a)) ≤ 1 + E a := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hδ),
      tendsto_log_one_div_atTop.eventually_gt_atTop (0 : ℝ)] with a ha_pos ha_lt hlog_pos
    have h1 := abs_le.mp (hb a ha_pos ha_lt)
    have hp_log : 0 < p * Real.log (1 / a) := mul_pos hp hlog_pos
    constructor
    · have hle : (p * Real.log (1 / a) - C * Real.log (Real.log (1 / a))) /
          (p * Real.log (1 / a)) ≤ f a / (p * Real.log (1 / a)) :=
        div_le_div_of_nonneg_right (by linarith [h1.1]) hp_log.le
      have heq : (p * Real.log (1 / a) - C * Real.log (Real.log (1 / a))) /
          (p * Real.log (1 / a)) = 1 - E a := by
        dsimp only [E]
        field
      rwa [heq] at hle
    · have hle : f a / (p * Real.log (1 / a)) ≤
          (p * Real.log (1 / a) + C * Real.log (Real.log (1 / a))) /
          (p * Real.log (1 / a)) :=
        div_le_div_of_nonneg_right (by linarith [h1.2]) hp_log.le
      have heq : (p * Real.log (1 / a) + C * Real.log (Real.log (1 / a))) /
          (p * Real.log (1 / a)) = 1 + E a := by
        dsimp only [E]
        field
      rwa [heq] at hle
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hg hh
    (h_ev.mono fun _ h => h.1) (h_ev.mono fun _ h => h.2)

private lemma tendsto_etaMax_atTop : Tendsto etaMax atTop (nhds 1) := by
  have h_inv_sqrt : Tendsto (fun β : ℝ => (Real.sqrt β)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  have hg : Tendsto (fun β : ℝ => 1 - 2 * (Real.sqrt β)⁻¹) atTop (nhds 1) := by
    simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (h_inv_sqrt.const_mul 2)
  have hh : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
  have h_ev : ∀ᶠ β in atTop, 1 - 2 * (Real.sqrt β)⁻¹ ≤ etaMax β ∧ etaMax β ≤ 1 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ
    have hsqrt_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hβ)
    have hsqrt_le : Real.sqrt β ≤ Real.sqrt (1 + β) + 1 := by
      have h1 : Real.sqrt β ≤ Real.sqrt (1 + β) := Real.sqrt_le_sqrt (by linarith)
      linarith
    have hden_pos : 0 < Real.sqrt (1 + β) + 1 := by linarith
    have heta_eq : etaMax β = 1 - 2 / (Real.sqrt (1 + β) + 1) := by
      unfold etaMax
      field
    rw [heta_eq]
    constructor
    · have hdiv_le : 2 / (Real.sqrt (1 + β) + 1) ≤ 2 * (Real.sqrt β)⁻¹ := by
        rw [← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left (by norm_num) hsqrt_pos hsqrt_le
      linarith
    · have hdiv_nn : 0 ≤ 2 / (Real.sqrt (1 + β) + 1) := by positivity
      linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hg hh
    (h_ev.mono fun _ h => h.1) (h_ev.mono fun _ h => h.2)

theorem theorem_3b_spherical_kuwabara_escape_proof :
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
      Tendsto (fun a : ℝ => etaMax (β_EK a)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)) := by
  refine ⟨step7_conjunct1, ?_⟩
  intro m z_c K p β_stag β_migr β_EK
  have hm : 0 < m := K.hm
  have hzc : 0 < z_c := K.hz_c
  have hp : 0 < p := by dsimp only [p]; positivity
  obtain ⟨C, δ, hC, hδ, hCδ⟩ := step8_kuwabara_bounds m z_c K
  have h_t_stag : Tendsto (fun a : ℝ => β_stag a / (p * Real.log (1 / a)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
    tendsto_div_p_log_of_abs_sub_le hp hC hδ (fun a ha hlt => (hCδ a ha hlt).1)
  have h_t_migr : Tendsto (fun a : ℝ => β_migr a / (p * Real.log (1 / a)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
    tendsto_div_p_log_of_abs_sub_le hp hC hδ (fun a ha hlt => (hCδ a ha hlt).2.1)
  have h_t_EK : Tendsto (fun a : ℝ => β_EK a / (p * Real.log (1 / a)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
    tendsto_div_p_log_of_abs_sub_le hp hC hδ (fun a ha hlt => (hCδ a ha hlt).2.2)
  have h_EK_atTop : Tendsto β_EK (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    have h_ev : ∀ᶠ a in nhdsWithin 0 (Set.Ioi 0), (p / 2) * Real.log (1 / a) ≤ β_EK a := by
      filter_upwards [h_t_EK.eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
        tendsto_log_one_div_atTop.eventually_gt_atTop (0 : ℝ)] with a hratio hlog_pos
      have hplog_pos : 0 < p * Real.log (1 / a) := mul_pos hp hlog_pos
      have hlt : (1 / 2) * (p * Real.log (1 / a)) < β_EK a :=
        (lt_div_iff₀ hplog_pos).mp hratio
      calc (p / 2) * Real.log (1 / a) = (1 / 2) * (p * Real.log (1 / a)) := by ring
        _ ≤ β_EK a := hlt.le
    exact tendsto_atTop_mono' _ h_ev (tendsto_log_one_div_atTop.const_mul_atTop (by positivity))
  have h_eta : Tendsto (fun a : ℝ => etaMax (β_EK a))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
    tendsto_etaMax_atTop.comp h_EK_atTop
  exact ⟨⟨C, δ, hC, hδ, hCδ⟩, h_t_stag, h_t_migr, h_t_EK, h_EK_atTop, h_eta⟩

end ElectrokineticTransportLaw.Proofs.Thm3EscapeB
