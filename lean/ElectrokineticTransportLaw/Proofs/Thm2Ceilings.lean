-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ElectrokineticTransportLaw.ChallengeDefs
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic
public import Mathlib.Topology.Algebra.Order.Field

@[expose] public section

namespace ElectrokineticTransportLaw.Proofs.Thm2Ceilings

open MeasureTheory Filter Topology

private lemma hasDerivAt_sq {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => (f t) ^ 2) (2 * f x * f') x := by
  have h : HasDerivAt (fun t => f t * f t) (2 * f x * f') x :=
    (hf.fun_mul hf).congr_deriv (by ring)
  have hfun : (fun t => f t * f t) = (fun t => (f t) ^ 2) := by
    funext t
    exact (sq (f t)).symm
  rwa [hfun] at h

private lemma cosh_sub_one_le_two_sq {w y : ℝ} (hy : 0 ≤ y)
    (hw : |w| ≤ 2 * Real.log (y + Real.sqrt (1 + y ^ 2))) :
    Real.cosh w - 1 ≤ 2 * y ^ 2 := by
  have harsinh_nn : 0 ≤ 2 * Real.arsinh y := by
    have h0 : 0 ≤ Real.arsinh y := Real.arsinh_nonneg_iff.mpr hy
    linarith
  have hw' : |w| ≤ 2 * Real.arsinh y := by
    simpa only [Real.arsinh] using hw
  have habs : |w| ≤ |2 * Real.arsinh y| := by
    rwa [abs_of_nonneg harsinh_nn]
  have hcosh : Real.cosh w ≤ Real.cosh (2 * Real.arsinh y) :=
    Real.cosh_le_cosh.mpr habs
  have hident : Real.cosh (2 * Real.arsinh y) - 1 = 2 * y ^ 2 := by
    rw [Real.cosh_two_mul, Real.cosh_arsinh, Real.sinh_arsinh,
      Real.sq_sqrt (by positivity : 0 ≤ 1 + y ^ 2)]
    ring
  linarith

private lemma sin_pi_mul_div_pos {L s : ℝ} (hL : 0 < L) (hs0 : 0 < s) (hsL : s < L) :
    0 < Real.sin (Real.pi * s / L) := by
  have h0 : 0 < Real.pi * s / L := div_pos (mul_pos Real.pi_pos hs0) hL
  have hpi : Real.pi * s / L < Real.pi := by
    have h1 : Real.pi * s < Real.pi * L := mul_lt_mul_of_pos_left hsL Real.pi_pos
    calc
      Real.pi * s / L < Real.pi * L / L := by
        simpa only [div_eq_mul_inv] using mul_lt_mul_of_pos_right h1 (inv_pos.mpr hL)
      _ = Real.pi := by
        have hL_ne : L ≠ 0 := ne_of_gt hL
        field
  exact Real.sin_pos_of_pos_of_lt_pi h0 hpi

private lemma annulus_wmax_ode (L : ℝ) (hL : 0 < L) :
    ∀ s ∈ Set.Ioo (0 : ℝ) L,
      ∃ dw : ℝ,
        HasDerivAt
          (fun s : ℝ => Real.log (2 * Real.pi ^ 2 / (L ^ 2 * (Real.sin (Real.pi * s / L)) ^ 2)))
          dw s ∧
        HasDerivAt
          (fun t => -2 * (Real.pi / L) * (Real.cos (Real.pi * t / L) / Real.sin (Real.pi * t / L)))
          (Real.exp
            (Real.log (2 * Real.pi ^ 2 / (L ^ 2 * (Real.sin (Real.pi * s / L)) ^ 2)))) s ∧
        dw = -2 * (Real.pi / L) * (Real.cos (Real.pi * s / L) / Real.sin (Real.pi * s / L)) := by
  intro s hs
  have hs0 : 0 < s := hs.1
  have hsL : s < L := hs.2
  have hL_ne : L ≠ 0 := ne_of_gt hL
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi_pos
  have hsin_pos : 0 < Real.sin (Real.pi * s / L) := sin_pi_mul_div_pos hL hs0 hsL
  have hsin_ne : Real.sin (Real.pi * s / L) ≠ 0 := ne_of_gt hsin_pos
  have h_arg : HasDerivAt (fun t : ℝ => Real.pi * t / L) (Real.pi / L) s :=
    (((hasDerivAt_id' s).const_mul Real.pi).div_const L).congr_deriv (by ring)
  have h_sin : HasDerivAt (fun t : ℝ => Real.sin (Real.pi * t / L))
      (Real.cos (Real.pi * s / L) * (Real.pi / L)) s := h_arg.sin
  have h_cos : HasDerivAt (fun t : ℝ => Real.cos (Real.pi * t / L))
      (-Real.sin (Real.pi * s / L) * (Real.pi / L)) s := h_arg.cos
  have h_sin2 : HasDerivAt (fun t : ℝ => (Real.sin (Real.pi * t / L)) ^ 2)
      (2 * Real.sin (Real.pi * s / L) * (Real.cos (Real.pi * s / L) * (Real.pi / L))) s :=
    hasDerivAt_sq h_sin
  have h_denom : HasDerivAt (fun t : ℝ => L ^ 2 * (Real.sin (Real.pi * t / L)) ^ 2)
      (L ^ 2 * (2 * Real.sin (Real.pi * s / L) * (Real.cos (Real.pi * s / L) * (Real.pi / L)))) s :=
    h_sin2.const_mul (L ^ 2)
  have h_denom_pos : 0 < L ^ 2 * (Real.sin (Real.pi * s / L)) ^ 2 := by positivity
  have h_num : HasDerivAt (fun _ : ℝ => 2 * Real.pi ^ 2) 0 s :=
    hasDerivAt_const s (2 * Real.pi ^ 2)
  have h_quot := h_num.fun_div h_denom (ne_of_gt h_denom_pos)
  have h_inside_pos : 0 < 2 * Real.pi ^ 2 / (L ^ 2 * (Real.sin (Real.pi * s / L)) ^ 2) := by
    positivity
  have hwmax_deriv : HasDerivAt
      (fun t : ℝ => Real.log (2 * Real.pi ^ 2 / (L ^ 2 * (Real.sin (Real.pi * t / L)) ^ 2)))
      (-2 * (Real.pi / L) * (Real.cos (Real.pi * s / L) / Real.sin (Real.pi * s / L))) s :=
    (h_quot.log (ne_of_gt h_inside_pos)).congr_deriv (by field)
  have h_cot := h_cos.fun_div h_sin hsin_ne
  have hdw_deriv : HasDerivAt
      (fun t => -2 * (Real.pi / L) * (Real.cos (Real.pi * t / L) / Real.sin (Real.pi * t / L)))
      (Real.exp
        (Real.log (2 * Real.pi ^ 2 / (L ^ 2 * (Real.sin (Real.pi * s / L)) ^ 2)))) s := by
    refine (h_cot.const_mul (-2 * (Real.pi / L))).congr_deriv ?_
    calc
      -2 * (Real.pi / L) *
          ((-Real.sin (Real.pi * s / L) * (Real.pi / L) * Real.sin (Real.pi * s / L) -
            Real.cos (Real.pi * s / L) * (Real.cos (Real.pi * s / L) * (Real.pi / L))) /
            (Real.sin (Real.pi * s / L)) ^ 2)
        = 2 * Real.pi ^ 2 *
            ((Real.sin (Real.pi * s / L)) ^ 2 + (Real.cos (Real.pi * s / L)) ^ 2) /
            (L ^ 2 * (Real.sin (Real.pi * s / L)) ^ 2) := by field
      _ = 2 * Real.pi ^ 2 * 1 / (L ^ 2 * (Real.sin (Real.pi * s / L)) ^ 2) := by
            rw [Real.sin_sq_add_cos_sq]
      _ = 2 * Real.pi ^ 2 / (L ^ 2 * (Real.sin (Real.pi * s / L)) ^ 2) := by ring
      _ = Real.exp
            (Real.log (2 * Real.pi ^ 2 / (L ^ 2 * (Real.sin (Real.pi * s / L)) ^ 2))) :=
            (Real.exp_log h_inside_pos).symm
  exact ⟨-2 * (Real.pi / L) * (Real.cos (Real.pi * s / L) / Real.sin (Real.pi * s / L)),
    hwmax_deriv, hdw_deriv, rfl⟩

private lemma annulus_trig_hardy (L : ℝ) (hL : 0 < L)
    (u v : ℝ → ℝ) (a0 b0 : ℝ)
    (ha0 : 0 < a0) (hab : a0 < b0) (hb0 : b0 < L)
    (hu : ContDiff ℝ 1 u) (hua : u a0 = 0) (hub : u b0 = 0)
    (hv_cont : ContinuousOn v (Set.Icc a0 b0))
    (hv_le : ∀ s ∈ Set.Icc a0 b0,
      v s ≤ Real.log (2 * Real.pi ^ 2 / (L ^ 2 * (Real.sin (Real.pi * s / L)) ^ 2))) :
    ∫ s in a0..b0, Real.exp (v s) * (u s) ^ 2 ≤ 8 * ∫ s in a0..b0, (deriv u s) ^ 2 := by
  have hL_ne : L ≠ 0 := ne_of_gt hL
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hsin_pos_on : ∀ s ∈ Set.Icc a0 b0, 0 < Real.sin (Real.pi * s / L) := fun s hs =>
    sin_pi_mul_div_pos hL (lt_of_lt_of_le ha0 hs.1) (lt_of_le_of_lt hs.2 hb0)
  have hsin_ne_on : ∀ s ∈ Set.Icc a0 b0, Real.sin (Real.pi * s / L) ≠ 0 := fun s hs =>
    ne_of_gt (hsin_pos_on s hs)
  let φ : ℝ → ℝ := fun s =>
    (Real.pi / (2 * L)) * (Real.cos (Real.pi * s / L) / Real.sin (Real.pi * s / L))
  let dφ : ℝ → ℝ := fun s =>
    -(Real.pi ^ 2 / (2 * L ^ 2)) / (Real.sin (Real.pi * s / L)) ^ 2
  let F : ℝ → ℝ := fun s => (u s) ^ 2 * φ s
  let dF : ℝ → ℝ := fun s => 2 * u s * deriv u s * φ s + (u s) ^ 2 * dφ s
  have hF_deriv : ∀ s ∈ Set.uIcc a0 b0, HasDerivAt F (dF s) s := by
    rw [Set.uIcc_of_le hab.le]
    intro s hs
    have hsin_ne : Real.sin (Real.pi * s / L) ≠ 0 := hsin_ne_on s hs
    have h_arg : HasDerivAt (fun t : ℝ => Real.pi * t / L) (Real.pi / L) s :=
      (((hasDerivAt_id' s).const_mul Real.pi).div_const L).congr_deriv (by ring)
    have h_sin : HasDerivAt (fun t : ℝ => Real.sin (Real.pi * t / L))
        (Real.cos (Real.pi * s / L) * (Real.pi / L)) s := h_arg.sin
    have h_cos : HasDerivAt (fun t : ℝ => Real.cos (Real.pi * t / L))
        (-Real.sin (Real.pi * s / L) * (Real.pi / L)) s := h_arg.cos
    have h_cot := h_cos.fun_div h_sin hsin_ne
    have hφ_deriv : HasDerivAt φ (dφ s) s := by
      refine (h_cot.const_mul (Real.pi / (2 * L))).congr_deriv ?_
      calc
        (Real.pi / (2 * L)) *
            ((-Real.sin (Real.pi * s / L) * (Real.pi / L) * Real.sin (Real.pi * s / L) -
              Real.cos (Real.pi * s / L) * (Real.cos (Real.pi * s / L) * (Real.pi / L))) /
              (Real.sin (Real.pi * s / L)) ^ 2)
          = -(Real.pi ^ 2 / (2 * L ^ 2)) *
              ((Real.sin (Real.pi * s / L)) ^ 2 + (Real.cos (Real.pi * s / L)) ^ 2) /
              (Real.sin (Real.pi * s / L)) ^ 2 := by field
        _ = -(Real.pi ^ 2 / (2 * L ^ 2)) * 1 / (Real.sin (Real.pi * s / L)) ^ 2 := by
              rw [Real.sin_sq_add_cos_sq]
        _ = -(Real.pi ^ 2 / (2 * L ^ 2)) / (Real.sin (Real.pi * s / L)) ^ 2 := by ring
    have hu_deriv : HasDerivAt u (deriv u s) s := (hu.differentiable_one s).hasDerivAt
    have hu2_deriv : HasDerivAt (fun t => (u t) ^ 2) (2 * u s * deriv u s) s :=
      hasDerivAt_sq hu_deriv
    exact hu2_deriv.fun_mul hφ_deriv
  have h_lin_cont : ContinuousOn (fun s : ℝ => Real.pi * s / L) (Set.Icc a0 b0) :=
    ((continuousOn_const.fun_mul continuousOn_id).div_const L)
  have h_sin_cont : ContinuousOn (fun s : ℝ => Real.sin (Real.pi * s / L)) (Set.Icc a0 b0) :=
    Real.continuous_sin.comp_continuousOn' h_lin_cont
  have h_cos_cont : ContinuousOn (fun s : ℝ => Real.cos (Real.pi * s / L)) (Set.Icc a0 b0) :=
    Real.continuous_cos.comp_continuousOn' h_lin_cont
  have hφ_cont : ContinuousOn φ (Set.Icc a0 b0) :=
    continuousOn_const.fun_mul (h_cos_cont.div₀ h_sin_cont hsin_ne_on)
  have hdφ_cont : ContinuousOn dφ (Set.Icc a0 b0) :=
    continuousOn_const.div₀ (h_sin_cont.fun_pow 2) (fun s hs => pow_ne_zero 2 (hsin_ne_on s hs))
  have hu_cont : ContinuousOn u (Set.Icc a0 b0) := hu.continuous.continuousOn
  have hdu_cont : ContinuousOn (deriv u) (Set.Icc a0 b0) := hu.continuous_deriv_one.continuousOn
  have hdF_cont : ContinuousOn dF (Set.Icc a0 b0) :=
    (((continuousOn_const.fun_mul hu_cont).fun_mul hdu_cont).fun_mul hφ_cont).fun_add
      ((hu_cont.fun_pow 2).fun_mul hdφ_cont)
  have hdF_int : IntervalIntegrable dF volume a0 b0 :=
    hdF_cont.intervalIntegrable_of_Icc hab.le
  have hdu2_int : IntervalIntegrable (fun s => (deriv u s) ^ 2) volume a0 b0 :=
    (hdu_cont.fun_pow 2).intervalIntegrable_of_Icc hab.le
  have hexpv_int : IntervalIntegrable (fun s => Real.exp (v s) * (u s) ^ 2) volume a0 b0 :=
    ((Real.continuous_exp.comp_continuousOn' hv_cont).fun_mul
      (hu_cont.fun_pow 2)).intervalIntegrable_of_Icc hab.le
  have hFTC : ∫ s in a0..b0, dF s = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hdF_int]
    change (u b0) ^ 2 * φ b0 - (u a0) ^ 2 * φ a0 = 0
    rw [hua, hub]
    ring
  have h_ptwise : ∀ s ∈ Set.Icc a0 b0,
      Real.exp (v s) * (u s) ^ 2 ≤ 8 * (deriv u s) ^ 2 - 8 * dF s := by
    intro s hs
    have hsin_pos : 0 < Real.sin (Real.pi * s / L) := hsin_pos_on s hs
    have hsin_ne : Real.sin (Real.pi * s / L) ≠ 0 := ne_of_gt hsin_pos
    have h_inside_pos : 0 < 2 * Real.pi ^ 2 / (L ^ 2 * (Real.sin (Real.pi * s / L)) ^ 2) := by
      positivity
    have hv_exp : Real.exp (v s) ≤
        2 * Real.pi ^ 2 / (L ^ 2 * (Real.sin (Real.pi * s / L)) ^ 2) := by
      calc
        Real.exp (v s) ≤
            Real.exp (Real.log (2 * Real.pi ^ 2 / (L ^ 2 * (Real.sin (Real.pi * s / L)) ^ 2))) :=
          Real.exp_le_exp.mpr (hv_le s hs)
        _ = 2 * Real.pi ^ 2 / (L ^ 2 * (Real.sin (Real.pi * s / L)) ^ 2) :=
          Real.exp_log h_inside_pos
    have h_ev_u2 : Real.exp (v s) * (u s) ^ 2 ≤
        (2 * Real.pi ^ 2 / (L ^ 2 * (Real.sin (Real.pi * s / L)) ^ 2)) * (u s) ^ 2 :=
      mul_le_mul_of_nonneg_right hv_exp (sq_nonneg (u s))
    have h_ident : 8 * (deriv u s) ^ 2 - 8 * dF s =
        8 * (deriv u s - φ s * u s) ^ 2 +
        (2 * Real.pi ^ 2 / L ^ 2) * (u s) ^ 2 +
        (2 * Real.pi ^ 2 / (L ^ 2 * (Real.sin (Real.pi * s / L)) ^ 2)) * (u s) ^ 2 := by
      change 8 * (deriv u s) ^ 2 -
          8 * (2 * u s * deriv u s *
            ((Real.pi / (2 * L)) * (Real.cos (Real.pi * s / L) / Real.sin (Real.pi * s / L))) +
            (u s) ^ 2 * (-(Real.pi ^ 2 / (2 * L ^ 2)) / (Real.sin (Real.pi * s / L)) ^ 2)) =
        8 * (deriv u s -
          ((Real.pi / (2 * L)) * (Real.cos (Real.pi * s / L) / Real.sin (Real.pi * s / L))) *
            u s) ^ 2 +
        (2 * Real.pi ^ 2 / L ^ 2) * (u s) ^ 2 +
        (2 * Real.pi ^ 2 / (L ^ 2 * (Real.sin (Real.pi * s / L)) ^ 2)) * (u s) ^ 2
      have h_pyth : (Real.cos (Real.pi * s / L)) ^ 2 = 1 - (Real.sin (Real.pi * s / L)) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (Real.pi * s / L)]
      calc
        8 * (deriv u s) ^ 2 -
            8 * (2 * u s * deriv u s *
              ((Real.pi / (2 * L)) * (Real.cos (Real.pi * s / L) / Real.sin (Real.pi * s / L))) +
              (u s) ^ 2 * (-(Real.pi ^ 2 / (2 * L ^ 2)) / (Real.sin (Real.pi * s / L)) ^ 2))
          = 8 * (deriv u s -
              ((Real.pi / (2 * L)) * (Real.cos (Real.pi * s / L) / Real.sin (Real.pi * s / L))) *
                u s) ^ 2 +
            (2 * Real.pi ^ 2 * (2 - (Real.cos (Real.pi * s / L)) ^ 2) /
              (L ^ 2 * (Real.sin (Real.pi * s / L)) ^ 2)) * (u s) ^ 2 := by field
        _ = 8 * (deriv u s -
              ((Real.pi / (2 * L)) * (Real.cos (Real.pi * s / L) / Real.sin (Real.pi * s / L))) *
                u s) ^ 2 +
            (2 * Real.pi ^ 2 * (2 - (1 - (Real.sin (Real.pi * s / L)) ^ 2)) /
              (L ^ 2 * (Real.sin (Real.pi * s / L)) ^ 2)) * (u s) ^ 2 := by rw [h_pyth]
        _ = 8 * (deriv u s -
              ((Real.pi / (2 * L)) * (Real.cos (Real.pi * s / L) / Real.sin (Real.pi * s / L))) *
                u s) ^ 2 +
            (2 * Real.pi ^ 2 / L ^ 2) * (u s) ^ 2 +
            (2 * Real.pi ^ 2 / (L ^ 2 * (Real.sin (Real.pi * s / L)) ^ 2)) * (u s) ^ 2 := by field
    have h_sq1 : 0 ≤ 8 * (deriv u s - φ s * u s) ^ 2 := by positivity
    have h_sq2 : 0 ≤ (2 * Real.pi ^ 2 / L ^ 2) * (u s) ^ 2 := by positivity
    linarith
  have h_rhs_int : IntervalIntegrable (fun s => 8 * (deriv u s) ^ 2 - 8 * dF s) volume a0 b0 :=
    (hdu2_int.const_mul 8).sub (hdF_int.const_mul 8)
  calc
    ∫ s in a0..b0, Real.exp (v s) * (u s) ^ 2
      ≤ ∫ s in a0..b0, (8 * (deriv u s) ^ 2 - 8 * dF s) :=
        intervalIntegral.integral_mono_on hab.le hexpv_int h_rhs_int h_ptwise
    _ = (∫ s in a0..b0, 8 * (deriv u s) ^ 2) - ∫ s in a0..b0, 8 * dF s :=
        intervalIntegral.integral_sub (hdu2_int.const_mul 8) (hdF_int.const_mul 8)
    _ = 8 * (∫ s in a0..b0, (deriv u s) ^ 2) - 8 * ∫ s in a0..b0, dF s := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ = 8 * ∫ s in a0..b0, (deriv u s) ^ 2 := by
        rw [hFTC]
        ring

private lemma sym_2d_lapPsi_le_rhs
    (ω : Set (EuclideanSpace ℝ (Fin 2))) (I : Conformal2DInputs ω)
    (P : SymElectrolyteParams) (A : ℝ) (hA : 0 < A)
    (hcases : (I.M_distort = 2 ∧ A ^ 2 = 1 / 2) ∨ (I.M_distort = 8 ∧ A ^ 2 = 25 / 32))
    (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ ω) :
    let y := (A / P.κ) * Real.exp (I.v_max x / 2)
    let lapY := y * ((1 / 2) * Real.exp (I.v_max x) + (1 / 4) * I.gradVmaxNormSq x)
    let gradYSq := (1 / 4) * y ^ 2 * I.gradVmaxNormSq x
    let lapPsi := (2 / Real.sqrt (1 + y ^ 2)) * lapY -
                  (2 * y / (Real.sqrt (1 + y ^ 2)) ^ 3) * gradYSq
    let rhs := 2 * P.κ ^ 2 * y * Real.sqrt (1 + y ^ 2)
    lapPsi ≤ rhs := by
  dsimp only
  set y : ℝ := (A / P.κ) * Real.exp (I.v_max x / 2) with hy_def
  set E : ℝ := Real.exp (I.v_max x) with hE_def
  set G : ℝ := I.gradVmaxNormSq x with hG_def
  set S : ℝ := Real.sqrt (1 + y ^ 2) with hS_def
  have hκ_pos : 0 < P.κ := P.hκ
  have hκ_ne : P.κ ≠ 0 := ne_of_gt hκ_pos
  have hA2_pos : 0 < A ^ 2 := sq_pos_of_pos hA
  have hy_pos : 0 < y := by
    rw [hy_def]
    positivity
  have hS_pos : 0 < S := by
    rw [hS_def]
    exact Real.sqrt_pos.mpr (by positivity)
  have hS_ne : S ≠ 0 := ne_of_gt hS_pos
  have hS_sq : S ^ 2 = 1 + y ^ 2 := by
    rw [hS_def]
    exact Real.sq_sqrt (by positivity)
  have hexp_half_sq : (Real.exp (I.v_max x / 2)) ^ 2 = E := by
    rw [hE_def, sq, ← Real.exp_add]
    have h_half : I.v_max x / 2 + I.v_max x / 2 = I.v_max x := by ring
    rw [h_half]
  have hA2E : A ^ 2 * E = P.κ ^ 2 * y ^ 2 := by
    have hy2 : y ^ 2 = (A ^ 2 / P.κ ^ 2) * (Real.exp (I.v_max x / 2)) ^ 2 := by
      rw [hy_def]
      ring
    rw [hy2, hexp_half_sq]
    field
  have hG_le : G ≤ I.M_distort * E := by
    rw [hG_def, hE_def]
    exact I.h_bieberbach x hx
  have h_lhs_eq :
      ((2 / S) * (y * ((1 / 2) * E + (1 / 4) * G)) -
        (2 * y / S ^ 3) * ((1 / 4) * y ^ 2 * G)) * (A ^ 2 * S ^ 3) =
      A ^ 2 * y * ((1 + y ^ 2) * E + (1 / 2) * G) := by
    calc
      ((2 / S) * (y * ((1 / 2) * E + (1 / 4) * G)) -
          (2 * y / S ^ 3) * ((1 / 4) * y ^ 2 * G)) * (A ^ 2 * S ^ 3)
        = A ^ 2 * (2 * S ^ 2 * (y * ((1 / 2) * E + (1 / 4) * G)) -
            2 * y * ((1 / 4) * y ^ 2 * G)) := by field
      _ = A ^ 2 * (2 * (1 + y ^ 2) * (y * ((1 / 2) * E + (1 / 4) * G)) -
            2 * y * ((1 / 4) * y ^ 2 * G)) := by rw [hS_sq]
      _ = A ^ 2 * y * ((1 + y ^ 2) * E + (1 / 2) * G) := by ring
  have h_lhs_le :
      A ^ 2 * y * ((1 + y ^ 2) * E + (1 / 2) * G) ≤
      P.κ ^ 2 * y * (y ^ 2 * (1 + I.M_distort / 2 + y ^ 2)) := by
    have h1 : (1 + y ^ 2) * E + (1 / 2) * G ≤ (1 + y ^ 2) * E + (1 / 2) * (I.M_distort * E) := by
      linarith
    have h2 : 0 ≤ A ^ 2 * y := by positivity
    calc
      A ^ 2 * y * ((1 + y ^ 2) * E + (1 / 2) * G)
        ≤ A ^ 2 * y * ((1 + y ^ 2) * E + (1 / 2) * (I.M_distort * E)) :=
          mul_le_mul_of_nonneg_left h1 h2
      _ = y * (A ^ 2 * E) * (1 + I.M_distort / 2 + y ^ 2) := by ring
      _ = y * (P.κ ^ 2 * y ^ 2) * (1 + I.M_distort / 2 + y ^ 2) := by rw [hA2E]
      _ = P.κ ^ 2 * y * (y ^ 2 * (1 + I.M_distort / 2 + y ^ 2)) := by ring
  have h_poly : y ^ 2 * (1 + I.M_distort / 2 + y ^ 2) ≤ 2 * A ^ 2 * (1 + y ^ 2) ^ 2 := by
    rcases hcases with ⟨hM, hA2⟩ | ⟨hM, hA2⟩
    · rw [hM, hA2]
      have h_diff : 2 * (1 / 2 : ℝ) * (1 + y ^ 2) ^ 2 - y ^ 2 * (1 + 2 / 2 + y ^ 2) = 1 := by
        ring
      linarith
    · rw [hM, hA2]
      have h_diff :
          2 * (25 / 32 : ℝ) * (1 + y ^ 2) ^ 2 - y ^ 2 * (1 + 8 / 2 + y ^ 2) =
          (3 * y ^ 2 - 5) ^ 2 / 16 := by
        ring
      have h_nn : 0 ≤ (3 * y ^ 2 - 5) ^ 2 / 16 := by positivity
      linarith
  have h_rhs_eq :
      (2 * P.κ ^ 2 * y * S) * (A ^ 2 * S ^ 3) =
      P.κ ^ 2 * y * (2 * A ^ 2 * (1 + y ^ 2) ^ 2) := by
    calc
      (2 * P.κ ^ 2 * y * S) * (A ^ 2 * S ^ 3)
        = P.κ ^ 2 * y * (2 * A ^ 2 * (S ^ 2) ^ 2) := by ring
      _ = P.κ ^ 2 * y * (2 * A ^ 2 * (1 + y ^ 2) ^ 2) := by rw [hS_sq]
  have h_scaled :
      ((2 / S) * (y * ((1 / 2) * E + (1 / 4) * G)) -
        (2 * y / S ^ 3) * ((1 / 4) * y ^ 2 * G)) * (A ^ 2 * S ^ 3) ≤
      (2 * P.κ ^ 2 * y * S) * (A ^ 2 * S ^ 3) := by
    have h_mid :
        P.κ ^ 2 * y * (y ^ 2 * (1 + I.M_distort / 2 + y ^ 2)) ≤
        P.κ ^ 2 * y * (2 * A ^ 2 * (1 + y ^ 2) ^ 2) :=
      mul_le_mul_of_nonneg_left h_poly (by positivity)
    rw [h_lhs_eq, h_rhs_eq]
    exact le_trans h_lhs_le h_mid
  exact le_of_mul_le_mul_right h_scaled (mul_pos hA2_pos (by positivity))

theorem theorem_2a_enclosed_2d_ceilings_proof :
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
    ((5 / 3 : ℝ) * (5 + 5 / 3) / (2 * (1 + 5 / 3) ^ 2) = 25 / 32) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ω I P v hv
    refine ⟨?_, ?_⟩
    · intro u hu_diff hu_bc hint_vmax hint_v hint_grad
      simp only [W_PB_ctr]
      calc
        ∫ x in ω, Real.exp (v x) * (u x) ^ 2
          ≤ ∫ x in ω, Real.exp (I.v_max x) * (u x) ^ 2 :=
            setIntegral_mono_on hint_v hint_vmax I.hω (fun x hx =>
              mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hv x hx)) (sq_nonneg (u x)))
        _ ≤ 8 * ∫ x in ω, ‖fderiv ℝ u x‖ ^ 2 :=
            I.h_mckean u hu_diff hu_bc hint_vmax hint_grad
    · have hzc : P.z_c ≠ 0 := ne_of_gt P.hz_c
      field
  · intro L hL
    dsimp only
    exact ⟨annulus_wmax_ode L hL, annulus_trig_hardy L hL⟩
  · intro ω I P ψ A hA hcases
    refine ⟨fun x hx => sym_2d_lapPsi_le_rhs ω I P A hA hcases x hx, ?_⟩
    intro hψ
    have hW_bound : ∀ x ∈ ω, W_PB_sym P.κ P.z ψ x ≤ 4 * A ^ 2 * Real.exp (I.v_max x) := by
      intro x hx
      have hκ_pos : 0 < P.κ := P.hκ
      have hκ_ne : P.κ ≠ 0 := ne_of_gt hκ_pos
      have hy_nn : 0 ≤ (A / P.κ) * Real.exp (I.v_max x / 2) := by positivity
      have hcosh : Real.cosh (P.z * ψ x) - 1 ≤
          2 * ((A / P.κ) * Real.exp (I.v_max x / 2)) ^ 2 :=
        cosh_sub_one_le_two_sq hy_nn (hψ x hx)
      have hexp_half_sq : (Real.exp (I.v_max x / 2)) ^ 2 = Real.exp (I.v_max x) := by
        rw [sq, ← Real.exp_add]
        have h_half : I.v_max x / 2 + I.v_max x / 2 = I.v_max x := by ring
        rw [h_half]
      dsimp only [W_PB_sym]
      calc
        2 * P.κ ^ 2 * (Real.cosh (P.z * ψ x) - 1)
          ≤ 2 * P.κ ^ 2 * (2 * ((A / P.κ) * Real.exp (I.v_max x / 2)) ^ 2) :=
            mul_le_mul_of_nonneg_left hcosh (by positivity)
        _ = 2 * P.κ ^ 2 * (2 * ((A ^ 2 / P.κ ^ 2) * (Real.exp (I.v_max x / 2)) ^ 2)) := by
            ring
        _ = 2 * P.κ ^ 2 * (2 * ((A ^ 2 / P.κ ^ 2) * Real.exp (I.v_max x))) := by
            rw [hexp_half_sq]
        _ = 4 * A ^ 2 * Real.exp (I.v_max x) := by
            field
    refine ⟨hW_bound, ?_⟩
    intro u hu_diff hu_bc hint_vmax hint_W hint_grad
    have hint_scaled :
        IntegrableOn (fun x => (4 * A ^ 2) * (Real.exp (I.v_max x) * (u x) ^ 2)) ω volume :=
      hint_vmax.const_mul (4 * A ^ 2)
    calc
      ∫ x in ω, W_PB_sym P.κ P.z ψ x * (u x) ^ 2
        ≤ ∫ x in ω, (4 * A ^ 2) * (Real.exp (I.v_max x) * (u x) ^ 2) :=
          setIntegral_mono_on hint_W hint_scaled I.hω (fun x hx => by
            calc
              W_PB_sym P.κ P.z ψ x * (u x) ^ 2
                ≤ (4 * A ^ 2 * Real.exp (I.v_max x)) * (u x) ^ 2 :=
                  mul_le_mul_of_nonneg_right (hW_bound x hx) (sq_nonneg (u x))
              _ = (4 * A ^ 2) * (Real.exp (I.v_max x) * (u x) ^ 2) := by ring)
      _ = (4 * A ^ 2) * ∫ x in ω, Real.exp (I.v_max x) * (u x) ^ 2 :=
          MeasureTheory.integral_const_mul (4 * A ^ 2) _
      _ ≤ (4 * A ^ 2) * (8 * ∫ x in ω, ‖fderiv ℝ u x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (I.h_mckean u hu_diff hu_bc hint_vmax hint_grad)
            (by positivity)
      _ = (32 * A ^ 2) * ∫ x in ω, ‖fderiv ℝ u x‖ ^ 2 := by ring
  · norm_num

private lemma ko_strict_C3_lt_12
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (I : Superharmonic3DInputs Ω) :
    I.C3 < 12 := by
  let W : ℝ → ℝ := fun r => Real.log (12 / (1 - r ^ 2) ^ 2)
  let dW : ℝ → ℝ := fun r => 4 * r / (1 - r ^ 2)
  have h1 : ∀ r ∈ Set.Ico (0 : ℝ) 1, HasDerivAt W (dW r) r := by
    intro r hr
    have hr0 : 0 ≤ r := hr.1
    have hr1 : r < 1 := hr.2
    have h1mr2 : 0 < 1 - r ^ 2 := by
      have h_fac : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
      rw [h_fac]
      exact mul_pos (by linarith) (by linarith)
    have h1mr2_ne : 1 - r ^ 2 ≠ 0 := ne_of_gt h1mr2
    have hr_sq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r * 1) r :=
      hasDerivAt_sq (hasDerivAt_id' r)
    have h_sub : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (0 - 2 * r * 1) r :=
      (hasDerivAt_const r 1).fun_sub hr_sq
    have h_denom : HasDerivAt (fun t : ℝ => (1 - t ^ 2) ^ 2)
        (2 * (1 - r ^ 2) * (0 - 2 * r * 1)) r :=
      hasDerivAt_sq h_sub
    have h_quot := (hasDerivAt_const r 12).fun_div h_denom (ne_of_gt (sq_pos_of_pos h1mr2))
    have h_inside_pos : 0 < 12 / (1 - r ^ 2) ^ 2 := by positivity
    change HasDerivAt (fun t => Real.log (12 / (1 - t ^ 2) ^ 2)) (4 * r / (1 - r ^ 2)) r
    exact (h_quot.log (ne_of_gt h_inside_pos)).congr_deriv (by field)
  have h2 : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∃ d2W : ℝ, HasDerivAt dW d2W r ∧
      d2W + (2 / r) * dW r < Real.exp (W r) := by
    intro r hr
    have hr0 : 0 < r := hr.1
    have hr1 : r < 1 := hr.2
    have hr_ne : r ≠ 0 := ne_of_gt hr0
    have h1mr2 : 0 < 1 - r ^ 2 := by
      have h_fac : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
      rw [h_fac]
      exact mul_pos (by linarith) (by linarith)
    have h1mr2_ne : 1 - r ^ 2 ≠ 0 := ne_of_gt h1mr2
    have hr_sq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r * 1) r :=
      hasDerivAt_sq (hasDerivAt_id' r)
    have h_sub : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (0 - 2 * r * 1) r :=
      (hasDerivAt_const r 1).fun_sub hr_sq
    have h_num : HasDerivAt (fun t : ℝ => 4 * t) (4 * 1) r :=
      (hasDerivAt_id' r).const_mul 4
    have hd2W : HasDerivAt dW (4 * (1 + r ^ 2) / (1 - r ^ 2) ^ 2) r := by
      change HasDerivAt (fun t => 4 * t / (1 - t ^ 2)) (4 * (1 + r ^ 2) / (1 - r ^ 2) ^ 2) r
      exact (h_num.fun_div h_sub h1mr2_ne).congr_deriv (by field)
    refine ⟨4 * (1 + r ^ 2) / (1 - r ^ 2) ^ 2, hd2W, ?_⟩
    have h_inside_pos : 0 < 12 / (1 - r ^ 2) ^ 2 := by positivity
    have h_exp : Real.exp (W r) = 12 / (1 - r ^ 2) ^ 2 :=
      Real.exp_log h_inside_pos
    have h_lhs :
        4 * (1 + r ^ 2) / (1 - r ^ 2) ^ 2 + (2 / r) * dW r =
        (12 - 4 * r ^ 2) / (1 - r ^ 2) ^ 2 := by
      change 4 * (1 + r ^ 2) / (1 - r ^ 2) ^ 2 + (2 / r) * (4 * r / (1 - r ^ 2)) =
        (12 - 4 * r ^ 2) / (1 - r ^ 2) ^ 2
      field
    rw [h_lhs, h_exp]
    have h4r2_pos : 0 < 4 * r ^ 2 := by positivity
    have h_num_lt : 12 - 4 * r ^ 2 < 12 := by linarith
    have h_den_pos : 0 < (1 - r ^ 2) ^ 2 := sq_pos_of_pos h1mr2
    simpa only [div_eq_mul_inv] using
      mul_lt_mul_of_pos_right h_num_lt (inv_pos.mpr h_den_pos)
  have h3 : Tendsto W (nhdsWithin 1 (Set.Iio 1)) atTop := by
    have hg_cont : Continuous (fun r : ℝ => (1 - r ^ 2) ^ 2) :=
      (continuous_const.sub (continuous_pow 2)).pow 2
    have hg0 : Tendsto (fun r : ℝ => (1 - r ^ 2) ^ 2) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) :=
      (hg_cont.tendsto' 1 0 (by norm_num)).mono_left nhdsWithin_le_nhds
    have hg_pos : ∀ᶠ r in nhdsWithin 1 (Set.Iio 1), (1 - r ^ 2) ^ 2 ∈ Set.Ioi (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
      have h1mr2 : 0 < 1 - r ^ 2 := by
        have h_fac : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
        rw [h_fac]
        exact mul_pos (by linarith [hr.2]) (by linarith [hr.1])
      exact sq_pos_of_pos h1mr2
    have hg_gt : Tendsto (fun r : ℝ => (1 - r ^ 2) ^ 2)
        (nhdsWithin 1 (Set.Iio 1)) (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hg0 hg_pos
    have h_inv : Tendsto (fun r : ℝ => ((1 - r ^ 2) ^ 2)⁻¹)
        (nhdsWithin 1 (Set.Iio 1)) atTop :=
      tendsto_inv_nhdsGT_zero.comp hg_gt
    have h_mul : Tendsto (fun r : ℝ => 12 * ((1 - r ^ 2) ^ 2)⁻¹)
        (nhdsWithin 1 (Set.Iio 1)) atTop :=
      h_inv.const_mul_atTop (by norm_num : (0 : ℝ) < 12)
    have h_div : Tendsto (fun r : ℝ => 12 / (1 - r ^ 2) ^ 2)
        (nhdsWithin 1 (Set.Iio 1)) atTop := by
      simpa only [div_eq_mul_inv] using h_mul
    exact Real.tendsto_log_atTop.comp h_div
  have hW0 : Real.exp (W 0) = 12 := by
    change Real.exp (Real.log (12 / (1 - 0 ^ 2) ^ 2)) = 12
    have h12 : (12 : ℝ) / (1 - 0 ^ 2) ^ 2 = 12 := by norm_num
    rw [h12]
    exact Real.exp_log (by norm_num : (0 : ℝ) < 12)
  have hW0_cont : ContinuousWithinAt W (Set.Ici 0) 0 :=
    (h1 0 ⟨le_refl 0, by norm_num⟩).continuousAt.continuousWithinAt
  have hdW0 : dW 0 = 0 := by simp [dW]
  have h0_d2 : ∃ d2W0 : ℝ, HasDerivAt dW d2W0 0 ∧ 3 * d2W0 ≤ Real.exp (W 0) := by
    refine ⟨4, ?_, by linarith [hW0]⟩
    have hr_sq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * (0 : ℝ) * 1) 0 :=
      hasDerivAt_sq (hasDerivAt_id' 0)
    have h_sub : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (0 - 2 * (0 : ℝ) * 1) 0 :=
      (hasDerivAt_const 0 1).fun_sub hr_sq
    have h_num : HasDerivAt (fun t : ℝ => 4 * t) (4 * 1) 0 :=
      (hasDerivAt_id' 0).const_mul 4
    change HasDerivAt (fun t => 4 * t / (1 - t ^ 2)) 4 0
    exact (h_num.fun_div h_sub (by norm_num)).congr_deriv (by norm_num)
  have h_ko := I.h_ko_strict W dW hW0_cont hdW0 h1 h0_d2 h2 h3
  rwa [hW0] at h_ko

private lemma sym_3d_radial_supersolution
    (R_δ κ : ℝ) (hR : 0 < R_δ) (hκ : 0 < κ) :
    let y := fun r : ℝ => Real.sqrt 6 * R_δ / (κ * (R_δ ^ 2 - r ^ 2))
    let Ψ := fun r : ℝ => 2 * Real.log (y r + Real.sqrt (1 + (y r) ^ 2))
    ∀ r ∈ Set.Ioo (0 : ℝ) R_δ,
      ∃ dΨ d2Ψ : ℝ, HasDerivAt Ψ dΨ r ∧
        HasDerivAt (fun t => 4 * Real.sqrt 6 * R_δ * t /
          ((R_δ ^ 2 - t ^ 2) * Real.sqrt (κ ^ 2 * (R_δ ^ 2 - t ^ 2) ^ 2 + 6 * R_δ ^ 2))) d2Ψ r ∧
        dΨ = 4 * Real.sqrt 6 * R_δ * r /
          ((R_δ ^ 2 - r ^ 2) * Real.sqrt (κ ^ 2 * (R_δ ^ 2 - r ^ 2) ^ 2 + 6 * R_δ ^ 2)) ∧
        d2Ψ + (2 / r) * dΨ ≤ κ ^ 2 * Real.sinh (Ψ r) := by
  dsimp only
  intro r hr
  have hr0 : 0 < r := hr.1
  have hrR : r < R_δ := hr.2
  have hr_ne : r ≠ 0 := ne_of_gt hr0
  have hR_ne : R_δ ≠ 0 := ne_of_gt hR
  have hκ_ne : κ ≠ 0 := ne_of_gt hκ
  have hD_pos : 0 < R_δ ^ 2 - r ^ 2 := by
    have h_fac : R_δ ^ 2 - r ^ 2 = (R_δ - r) * (R_δ + r) := by ring
    rw [h_fac]
    exact mul_pos (by linarith) (by linarith)
  have hD_ne : R_δ ^ 2 - r ^ 2 ≠ 0 := ne_of_gt hD_pos
  have hQ_pos : 0 < κ ^ 2 * (R_δ ^ 2 - r ^ 2) ^ 2 + 6 * R_δ ^ 2 := by positivity
  set S : ℝ := Real.sqrt (κ ^ 2 * (R_δ ^ 2 - r ^ 2) ^ 2 + 6 * R_δ ^ 2) with hS_def
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hQ_pos
  have hS_ne : S ≠ 0 := ne_of_gt hS_pos
  have hS_sq : S ^ 2 = κ ^ 2 * (R_δ ^ 2 - r ^ 2) ^ 2 + 6 * R_δ ^ 2 :=
    Real.sq_sqrt (le_of_lt hQ_pos)
  have hsqrt6_sq : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h_1y2_eq : 1 + (Real.sqrt 6 * R_δ / (κ * (R_δ ^ 2 - r ^ 2))) ^ 2 =
      (S / (κ * (R_δ ^ 2 - r ^ 2))) ^ 2 := by
    have h1 : (Real.sqrt 6 * R_δ / (κ * (R_δ ^ 2 - r ^ 2))) ^ 2 =
        (Real.sqrt 6) ^ 2 * R_δ ^ 2 / (κ ^ 2 * (R_δ ^ 2 - r ^ 2) ^ 2) := by
      rw [div_pow (Real.sqrt 6 * R_δ) (κ * (R_δ ^ 2 - r ^ 2)) 2,
        mul_pow (Real.sqrt 6) R_δ 2,
        mul_pow κ (R_δ ^ 2 - r ^ 2) 2]
    have h2 : (S / (κ * (R_δ ^ 2 - r ^ 2))) ^ 2 =
        S ^ 2 / (κ ^ 2 * (R_δ ^ 2 - r ^ 2) ^ 2) := by
      rw [div_pow S (κ * (R_δ ^ 2 - r ^ 2)) 2,
        mul_pow κ (R_δ ^ 2 - r ^ 2) 2]
    rw [h1, h2, hsqrt6_sq, hS_sq]
    field
  have h_sqrt_1y2 :
      Real.sqrt (1 + (Real.sqrt 6 * R_δ / (κ * (R_δ ^ 2 - r ^ 2))) ^ 2) =
      S / (κ * (R_δ ^ 2 - r ^ 2)) := by
    rw [h_1y2_eq, Real.sqrt_sq (by positivity)]
  have h_t2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r * 1) r :=
    hasDerivAt_sq (hasDerivAt_id' r)
  have h_D : HasDerivAt (fun t : ℝ => R_δ ^ 2 - t ^ 2) (-2 * r) r :=
    ((hasDerivAt_const r (R_δ ^ 2)).fun_sub h_t2).congr_deriv (by ring)
  have h_kD : HasDerivAt (fun t : ℝ => κ * (R_δ ^ 2 - t ^ 2)) (-2 * κ * r) r :=
    (h_D.const_mul κ).congr_deriv (by ring)
  have hy_deriv : HasDerivAt
      (fun t : ℝ => Real.sqrt 6 * R_δ / (κ * (R_δ ^ 2 - t ^ 2)))
      (2 * Real.sqrt 6 * R_δ * r / (κ * (R_δ ^ 2 - r ^ 2) ^ 2)) r := by
    refine ((hasDerivAt_const r (Real.sqrt 6 * R_δ)).fun_div h_kD (by positivity)).congr_deriv ?_
    field
  set dΨ : ℝ := 4 * Real.sqrt 6 * R_δ * r / ((R_δ ^ 2 - r ^ 2) * S) with hdΨ_def
  have hΨ_deriv : HasDerivAt
      (fun t : ℝ => 2 * Real.log (Real.sqrt 6 * R_δ / (κ * (R_δ ^ 2 - t ^ 2)) +
        Real.sqrt (1 + (Real.sqrt 6 * R_δ / (κ * (R_δ ^ 2 - t ^ 2))) ^ 2)))
      dΨ r := by
    have h_ar : HasDerivAt
        (fun t : ℝ => 2 * Real.arsinh (Real.sqrt 6 * R_δ / (κ * (R_δ ^ 2 - t ^ 2))))
        (2 * ((Real.sqrt (1 + (Real.sqrt 6 * R_δ / (κ * (R_δ ^ 2 - r ^ 2))) ^ 2))⁻¹ •
          (2 * Real.sqrt 6 * R_δ * r / (κ * (R_δ ^ 2 - r ^ 2) ^ 2)))) r :=
      (hy_deriv.arsinh).const_mul 2
    have h_fun_ar :
        (fun t : ℝ => 2 * Real.arsinh (Real.sqrt 6 * R_δ / (κ * (R_δ ^ 2 - t ^ 2)))) =
        (fun t : ℝ => 2 * Real.log (Real.sqrt 6 * R_δ / (κ * (R_δ ^ 2 - t ^ 2)) +
          Real.sqrt (1 + (Real.sqrt 6 * R_δ / (κ * (R_δ ^ 2 - t ^ 2))) ^ 2))) := by
      funext t
      simp only [Real.arsinh]
    have h_eq : dΨ =
        2 * ((Real.sqrt (1 + (Real.sqrt 6 * R_δ / (κ * (R_δ ^ 2 - r ^ 2))) ^ 2))⁻¹ •
          (2 * Real.sqrt 6 * R_δ * r / (κ * (R_δ ^ 2 - r ^ 2) ^ 2))) := by
      rw [smul_eq_mul, h_sqrt_1y2, hdΨ_def]
      field
    rw [h_fun_ar] at h_ar
    exact h_ar.congr_deriv h_eq.symm
  have h_D2 : HasDerivAt (fun t : ℝ => (R_δ ^ 2 - t ^ 2) ^ 2)
      (-4 * r * (R_δ ^ 2 - r ^ 2)) r :=
    (hasDerivAt_sq h_D).congr_deriv (by ring)
  have h_Q : HasDerivAt (fun t : ℝ => κ ^ 2 * (R_δ ^ 2 - t ^ 2) ^ 2 + 6 * R_δ ^ 2)
      (-4 * κ ^ 2 * r * (R_δ ^ 2 - r ^ 2)) r :=
    ((h_D2.const_mul (κ ^ 2)).fun_add (hasDerivAt_const r (6 * R_δ ^ 2))).congr_deriv (by ring)
  have h_S_deriv : HasDerivAt
      (fun t : ℝ => Real.sqrt (κ ^ 2 * (R_δ ^ 2 - t ^ 2) ^ 2 + 6 * R_δ ^ 2))
      (-2 * κ ^ 2 * r * (R_δ ^ 2 - r ^ 2) / S) r := by
    refine (h_Q.sqrt (ne_of_gt hQ_pos)).congr_deriv ?_
    rw [← hS_def]
    field
  have h_M_deriv : HasDerivAt
      (fun t : ℝ => (R_δ ^ 2 - t ^ 2) * Real.sqrt (κ ^ 2 * (R_δ ^ 2 - t ^ 2) ^ 2 + 6 * R_δ ^ 2))
      ((-2 * r) * S + (R_δ ^ 2 - r ^ 2) * (-2 * κ ^ 2 * r * (R_δ ^ 2 - r ^ 2) / S)) r :=
    (h_D.fun_mul h_S_deriv).congr_deriv (by rw [← hS_def])
  have h_N_deriv : HasDerivAt (fun t : ℝ => 4 * Real.sqrt 6 * R_δ * t)
      (4 * Real.sqrt 6 * R_δ) r :=
    ((hasDerivAt_id' r).const_mul (4 * Real.sqrt 6 * R_δ)).congr_deriv (by ring)
  set d2Ψ : ℝ :=
    ((4 * Real.sqrt 6 * R_δ) * ((R_δ ^ 2 - r ^ 2) * S) -
      (4 * Real.sqrt 6 * R_δ * r) *
        ((-2 * r) * S + (R_δ ^ 2 - r ^ 2) * (-2 * κ ^ 2 * r * (R_δ ^ 2 - r ^ 2) / S))) /
      ((R_δ ^ 2 - r ^ 2) * S) ^ 2 with hd2Ψ_def
  have hd2Ψ_deriv : HasDerivAt
      (fun t : ℝ => 4 * Real.sqrt 6 * R_δ * t /
        ((R_δ ^ 2 - t ^ 2) * Real.sqrt (κ ^ 2 * (R_δ ^ 2 - t ^ 2) ^ 2 + 6 * R_δ ^ 2)))
      d2Ψ r :=
    (h_N_deriv.fun_div h_M_deriv
      (ne_of_gt (mul_pos hD_pos (Real.sqrt_pos.mpr hQ_pos)))).congr_deriv
      (by rw [← hS_def, ← hd2Ψ_def])
  have h_sinh : Real.sinh
      (2 * Real.log (Real.sqrt 6 * R_δ / (κ * (R_δ ^ 2 - r ^ 2)) +
        Real.sqrt (1 + (Real.sqrt 6 * R_δ / (κ * (R_δ ^ 2 - r ^ 2))) ^ 2))) =
      2 * Real.sqrt 6 * R_δ * S / (κ ^ 2 * (R_δ ^ 2 - r ^ 2) ^ 2) := by
    have h_as : 2 * Real.log (Real.sqrt 6 * R_δ / (κ * (R_δ ^ 2 - r ^ 2)) +
        Real.sqrt (1 + (Real.sqrt 6 * R_δ / (κ * (R_δ ^ 2 - r ^ 2))) ^ 2)) =
        2 * Real.arsinh (Real.sqrt 6 * R_δ / (κ * (R_δ ^ 2 - r ^ 2))) := by
      simp only [Real.arsinh]
    rw [h_as, Real.sinh_two_mul, Real.sinh_arsinh, Real.cosh_arsinh, h_sqrt_1y2]
    field
  have h_ineq : d2Ψ + (2 / r) * dΨ ≤
      κ ^ 2 * Real.sinh
        (2 * Real.log (Real.sqrt 6 * R_δ / (κ * (R_δ ^ 2 - r ^ 2)) +
          Real.sqrt (1 + (Real.sqrt 6 * R_δ / (κ * (R_δ ^ 2 - r ^ 2))) ^ 2))) := by
    rw [h_sinh]
    have h_diff :
        (κ ^ 2 * (2 * Real.sqrt 6 * R_δ * S / (κ ^ 2 * (R_δ ^ 2 - r ^ 2) ^ 2)) -
          (d2Ψ + (2 / r) * dΨ)) * ((R_δ ^ 2 - r ^ 2) ^ 2 * S ^ 3) =
        2 * Real.sqrt 6 * R_δ *
          ((κ ^ 2 * (R_δ ^ 2 - r ^ 2) ^ 2) ^ 2 +
            6 * (R_δ ^ 2 - r ^ 2) * (κ ^ 2 * (R_δ ^ 2 - r ^ 2) ^ 2) +
            4 * (κ ^ 2 * (R_δ ^ 2 - r ^ 2) ^ 2) * r ^ 2 +
            12 * (R_δ ^ 2 - r ^ 2) * r ^ 2 +
            12 * r ^ 4) := by
      calc
        (κ ^ 2 * (2 * Real.sqrt 6 * R_δ * S / (κ ^ 2 * (R_δ ^ 2 - r ^ 2) ^ 2)) -
            (d2Ψ + (2 / r) * dΨ)) * ((R_δ ^ 2 - r ^ 2) ^ 2 * S ^ 3)
          = 2 * Real.sqrt 6 * R_δ *
              ((S ^ 2) ^ 2 - 6 * (R_δ ^ 2 - r ^ 2) * S ^ 2 -
                4 * r ^ 2 * (S ^ 2 + κ ^ 2 * (R_δ ^ 2 - r ^ 2) ^ 2)) := by
              rw [hd2Ψ_def, hdΨ_def]
              field
        _ = 2 * Real.sqrt 6 * R_δ *
              ((κ ^ 2 * (R_δ ^ 2 - r ^ 2) ^ 2 + 6 * R_δ ^ 2) ^ 2 -
                6 * (R_δ ^ 2 - r ^ 2) * (κ ^ 2 * (R_δ ^ 2 - r ^ 2) ^ 2 + 6 * R_δ ^ 2) -
                4 * r ^ 2 * ((κ ^ 2 * (R_δ ^ 2 - r ^ 2) ^ 2 + 6 * R_δ ^ 2) +
                  κ ^ 2 * (R_δ ^ 2 - r ^ 2) ^ 2)) := by
              rw [hS_sq]
        _ = 2 * Real.sqrt 6 * R_δ *
              ((κ ^ 2 * (R_δ ^ 2 - r ^ 2) ^ 2) ^ 2 +
                6 * (R_δ ^ 2 - r ^ 2) * (κ ^ 2 * (R_δ ^ 2 - r ^ 2) ^ 2) +
                4 * (κ ^ 2 * (R_δ ^ 2 - r ^ 2) ^ 2) * r ^ 2 +
                12 * (R_δ ^ 2 - r ^ 2) * r ^ 2 +
                12 * r ^ 4) := by
              ring
    have h_nonneg : 0 ≤
        (κ ^ 2 * (2 * Real.sqrt 6 * R_δ * S / (κ ^ 2 * (R_δ ^ 2 - r ^ 2) ^ 2)) -
          (d2Ψ + (2 / r) * dΨ)) * ((R_δ ^ 2 - r ^ 2) ^ 2 * S ^ 3) := by
      rw [h_diff]
      positivity
    have h_mul :
        (d2Ψ + (2 / r) * dΨ) * ((R_δ ^ 2 - r ^ 2) ^ 2 * S ^ 3) ≤
        (κ ^ 2 * (2 * Real.sqrt 6 * R_δ * S / (κ ^ 2 * (R_δ ^ 2 - r ^ 2) ^ 2))) *
          ((R_δ ^ 2 - r ^ 2) ^ 2 * S ^ 3) := by
      have h_sub_mul :
          (κ ^ 2 * (2 * Real.sqrt 6 * R_δ * S / (κ ^ 2 * (R_δ ^ 2 - r ^ 2) ^ 2)) -
            (d2Ψ + (2 / r) * dΨ)) * ((R_δ ^ 2 - r ^ 2) ^ 2 * S ^ 3) =
          (κ ^ 2 * (2 * Real.sqrt 6 * R_δ * S / (κ ^ 2 * (R_δ ^ 2 - r ^ 2) ^ 2))) *
            ((R_δ ^ 2 - r ^ 2) ^ 2 * S ^ 3) -
          (d2Ψ + (2 / r) * dΨ) * ((R_δ ^ 2 - r ^ 2) ^ 2 * S ^ 3) :=
        sub_mul _ _ _
      linarith
    exact le_of_mul_le_mul_right h_mul (by positivity)
  exact ⟨dΨ, d2Ψ, hΨ_deriv, hd2Ψ_deriv, hdΨ_def, h_ineq⟩

private lemma le_twenty_four_div_sq_of_forall_lt {W d : ℝ} (hd : 0 < d)
    (h : ∀ R_δ : ℝ, 0 < R_δ → R_δ < d → W ≤ 24 / R_δ ^ 2) :
    W ≤ 24 / d ^ 2 := by
  have hd2_pos : 0 < d ^ 2 := sq_pos_of_pos hd
  have hd_ne : d ≠ 0 := ne_of_gt hd
  have hWd : W * d ^ 2 ≤ 24 := by
    by_contra h_not
    have hX_gt : 24 < W * d ^ 2 := by linarith
    have hX_pos : 0 < W * d ^ 2 := by linarith
    have hW_pos : 0 < W := by
      by_contra hW_le
      have hW_np : W ≤ 0 := by linarith
      have hWd_np : W * d ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hW_np (le_of_lt hd2_pos)
      linarith
    have hW_ne : W ≠ 0 := ne_of_gt hW_pos
    let t : ℝ := (3 * (W * d ^ 2) + 24) / (4 * (W * d ^ 2))
    let R_δ : ℝ := t * d
    have ht_pos : 0 < t := by
      change 0 < (3 * (W * d ^ 2) + 24) / (4 * (W * d ^ 2))
      positivity
    have hR_pos : 0 < R_δ := mul_pos ht_pos hd
    have hR_lt : R_δ < d := by
      have h_diff : d - R_δ = d * (W * d ^ 2 - 24) / (4 * (W * d ^ 2)) := by
        change d - ((3 * (W * d ^ 2) + 24) / (4 * (W * d ^ 2))) * d =
          d * (W * d ^ 2 - 24) / (4 * (W * d ^ 2))
        field
      have h_sub_pos : 0 < W * d ^ 2 - 24 := by linarith
      have h_diff_pos : 0 < d - R_δ := by
        rw [h_diff]
        positivity
      linarith
    have h_bound : W ≤ 24 / R_δ ^ 2 := h R_δ hR_pos hR_lt
    have hR2_pos : 0 < R_δ ^ 2 := sq_pos_of_pos hR_pos
    have hR_ne : R_δ ≠ 0 := ne_of_gt hR_pos
    have hWR2_le : W * R_δ ^ 2 ≤ 24 := by
      calc
        W * R_δ ^ 2 ≤ (24 / R_δ ^ 2) * R_δ ^ 2 :=
          mul_le_mul_of_nonneg_right h_bound (le_of_lt hR2_pos)
        _ = 24 := by field
    have h_ident : W * R_δ ^ 2 - 24 =
        (W * d ^ 2) * (t - 1) ^ 2 + (W * d ^ 2 - 24) / 2 := by
      change W * (((3 * (W * d ^ 2) + 24) / (4 * (W * d ^ 2))) * d) ^ 2 - 24 =
        (W * d ^ 2) * (((3 * (W * d ^ 2) + 24) / (4 * (W * d ^ 2))) - 1) ^ 2 +
          (W * d ^ 2 - 24) / 2
      field
    have h_sq_nn : 0 ≤ (W * d ^ 2) * (t - 1) ^ 2 :=
      mul_nonneg (le_of_lt hX_pos) (sq_nonneg (t - 1))
    linarith
  have h_mul : W * d ^ 2 ≤ (24 / d ^ 2) * d ^ 2 := by
    have h_eq : (24 / d ^ 2) * d ^ 2 = 24 := by field
    linarith
  exact le_of_mul_le_mul_right h_mul hd2_pos

theorem theorem_2b_superharmonic_3d_ceilings_proof
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (I : Superharmonic3DInputs Ω)
    (P_ctr : CtrElectrolyteParams) (P_sym : SymElectrolyteParams)
    (v ψ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hv_ko : ∀ x ∈ Ω, Real.exp (v x) ≤ I.C3 / (I.d_wall x) ^ 2)
    (hψ_kato : ∀ x ∈ Ω, ∀ R_δ : ℝ, 0 < R_δ → R_δ < I.d_wall x →
      |P_sym.z * ψ x| ≤ 2 * Real.log (Real.sqrt 6 / (P_sym.κ * R_δ) +
        Real.sqrt (1 + (Real.sqrt 6 / (P_sym.κ * R_δ)) ^ 2))) :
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
     P_sym.mAmb / (2 * P_sym.z ^ 2) * 96 = 48 * (P_sym.mAmb / P_sym.z ^ 2)) := by
  have hC3_lt : I.C3 < 12 := ko_strict_C3_lt_12 Ω I
  refine ⟨⟨hC3_lt, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro x hx
    have hd2_pos : 0 < (I.d_wall x) ^ 2 := sq_pos_of_pos (I.hd_pos x hx)
    have h_div_lt : I.C3 / (I.d_wall x) ^ 2 < 12 / (I.d_wall x) ^ 2 := by
      simpa only [div_eq_mul_inv] using
        mul_lt_mul_of_pos_right hC3_lt (inv_pos.mpr hd2_pos)
    exact lt_of_le_of_lt (hv_ko x hx) h_div_lt
  · intro u hu_diff hu_bc hint_hardy hint_W hint_grad
    have hint_scaled :
        IntegrableOn (fun x => I.C3 * (‖u x‖ ^ 2 / (I.d_wall x) ^ 2)) Ω volume :=
      hint_hardy.const_mul I.C3
    calc
      ∫ x in Ω, W_PB_ctr v x * ‖u x‖ ^ 2
        ≤ ∫ x in Ω, I.C3 * (‖u x‖ ^ 2 / (I.d_wall x) ^ 2) :=
          setIntegral_mono_on hint_W hint_scaled I.hΩ (fun x hx => by
            calc
              W_PB_ctr v x * ‖u x‖ ^ 2
                = Real.exp (v x) * ‖u x‖ ^ 2 := rfl
              _ ≤ (I.C3 / (I.d_wall x) ^ 2) * ‖u x‖ ^ 2 :=
                  mul_le_mul_of_nonneg_right (hv_ko x hx) (sq_nonneg ‖u x‖)
              _ = I.C3 * (‖u x‖ ^ 2 / (I.d_wall x) ^ 2) := by
                  simp only [div_eq_mul_inv]
                  ring)
      _ = I.C3 * ∫ x in Ω, ‖u x‖ ^ 2 / (I.d_wall x) ^ 2 :=
          MeasureTheory.integral_const_mul I.C3 _
      _ ≤ I.C3 * (4 * ∫ x in Ω, vecGradNormSq u x) :=
          mul_le_mul_of_nonneg_left (I.h_hardy_3d u hu_diff hu_bc hint_hardy hint_grad)
            (le_of_lt I.hC3_pos)
      _ = (4 * I.C3) * ∫ x in Ω, vecGradNormSq u x := by ring
  · linarith
  · have hzc : P_ctr.z_c ≠ 0 := ne_of_gt P_ctr.hz_c
    field
  · have hm_pos : 0 < P_ctr.mVal := by
      dsimp only [CtrElectrolyteParams.mVal, mElectrolyte]
      have hε := P_ctr.hε
      have hkBT := P_ctr.hkBT
      have he := P_ctr.he
      have hμ := P_ctr.hμ
      have hDc := P_ctr.hD_c
      positivity
    have hfac_pos : 0 < P_ctr.mVal / P_ctr.z_c ^ 2 :=
      div_pos hm_pos (sq_pos_of_pos P_ctr.hz_c)
    exact mul_lt_mul_of_pos_right (by linarith : 2 * I.C3 < 24) hfac_pos
  · intro R_δ κ hR hκ
    exact sym_3d_radial_supersolution R_δ κ hR hκ
  · intro x hx
    refine le_twenty_four_div_sq_of_forall_lt (I.hd_pos x hx) (fun R_δ hR0 hRd => ?_)
    have hκ_pos : 0 < P_sym.κ := P_sym.hκ
    have hκ_ne : P_sym.κ ≠ 0 := ne_of_gt hκ_pos
    have hR_ne : R_δ ≠ 0 := ne_of_gt hR0
    have hy_nn : 0 ≤ Real.sqrt 6 / (P_sym.κ * R_δ) := by positivity
    have hcosh : Real.cosh (P_sym.z * ψ x) - 1 ≤
        2 * (Real.sqrt 6 / (P_sym.κ * R_δ)) ^ 2 :=
      cosh_sub_one_le_two_sq hy_nn (hψ_kato x hx R_δ hR0 hRd)
    have hsqrt6_sq : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    dsimp only [W_PB_sym]
    calc
      2 * P_sym.κ ^ 2 * (Real.cosh (P_sym.z * ψ x) - 1)
        ≤ 2 * P_sym.κ ^ 2 * (2 * (Real.sqrt 6 / (P_sym.κ * R_δ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hcosh (by positivity)
      _ = 2 * P_sym.κ ^ 2 * (2 * ((Real.sqrt 6) ^ 2 / (P_sym.κ ^ 2 * R_δ ^ 2))) := by
          ring
      _ = 2 * P_sym.κ ^ 2 * (2 * (6 / (P_sym.κ ^ 2 * R_δ ^ 2))) := by
          rw [hsqrt6_sq]
      _ = 24 / R_δ ^ 2 := by
          field
  · intro u hu_diff hu_bc hint_hardy hint_W hint_grad
    have hW_sym : ∀ x ∈ Ω, W_PB_sym P_sym.κ P_sym.z ψ x ≤ 24 / (I.d_wall x) ^ 2 := by
      intro x hx
      refine le_twenty_four_div_sq_of_forall_lt (I.hd_pos x hx) (fun R_δ hR0 hRd => ?_)
      have hκ_pos : 0 < P_sym.κ := P_sym.hκ
      have hκ_ne : P_sym.κ ≠ 0 := ne_of_gt hκ_pos
      have hR_ne : R_δ ≠ 0 := ne_of_gt hR0
      have hy_nn : 0 ≤ Real.sqrt 6 / (P_sym.κ * R_δ) := by positivity
      have hcosh : Real.cosh (P_sym.z * ψ x) - 1 ≤
          2 * (Real.sqrt 6 / (P_sym.κ * R_δ)) ^ 2 :=
        cosh_sub_one_le_two_sq hy_nn (hψ_kato x hx R_δ hR0 hRd)
      have hsqrt6_sq : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
      dsimp only [W_PB_sym]
      calc
        2 * P_sym.κ ^ 2 * (Real.cosh (P_sym.z * ψ x) - 1)
          ≤ 2 * P_sym.κ ^ 2 * (2 * (Real.sqrt 6 / (P_sym.κ * R_δ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hcosh (by positivity)
        _ = 2 * P_sym.κ ^ 2 * (2 * ((Real.sqrt 6) ^ 2 / (P_sym.κ ^ 2 * R_δ ^ 2))) := by
            ring
        _ = 2 * P_sym.κ ^ 2 * (2 * (6 / (P_sym.κ ^ 2 * R_δ ^ 2))) := by
            rw [hsqrt6_sq]
        _ = 24 / R_δ ^ 2 := by
            field
    have hint_scaled :
        IntegrableOn (fun x => 24 * (‖u x‖ ^ 2 / (I.d_wall x) ^ 2)) Ω volume :=
      hint_hardy.const_mul 24
    calc
      ∫ x in Ω, W_PB_sym P_sym.κ P_sym.z ψ x * ‖u x‖ ^ 2
        ≤ ∫ x in Ω, 24 * (‖u x‖ ^ 2 / (I.d_wall x) ^ 2) :=
          setIntegral_mono_on hint_W hint_scaled I.hΩ (fun x hx => by
            calc
              W_PB_sym P_sym.κ P_sym.z ψ x * ‖u x‖ ^ 2
                ≤ (24 / (I.d_wall x) ^ 2) * ‖u x‖ ^ 2 :=
                  mul_le_mul_of_nonneg_right (hW_sym x hx) (sq_nonneg ‖u x‖)
              _ = 24 * (‖u x‖ ^ 2 / (I.d_wall x) ^ 2) := by
                  simp only [div_eq_mul_inv]
                  ring)
      _ = 24 * ∫ x in Ω, ‖u x‖ ^ 2 / (I.d_wall x) ^ 2 :=
          MeasureTheory.integral_const_mul 24 _
      _ ≤ 24 * (4 * ∫ x in Ω, vecGradNormSq u x) :=
          mul_le_mul_of_nonneg_left (I.h_hardy_3d u hu_diff hu_bc hint_hardy hint_grad)
            (by norm_num)
      _ = 96 * ∫ x in Ω, vecGradNormSq u x := by ring
  · have hz : P_sym.z ≠ 0 := ne_of_gt P_sym.hz
    field

end ElectrokineticTransportLaw.Proofs.Thm2Ceilings
