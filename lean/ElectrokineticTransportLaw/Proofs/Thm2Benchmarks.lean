-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ElectrokineticTransportLaw.ChallengeDefs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Order.Filter.Tendsto
public import Mathlib.Order.Interval.Set.UnorderedInterval
public import Mathlib.Tactic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Algebra.GroupWithZero
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Continuous
public import Mathlib.Topology.NhdsWithin
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.OrderClosed

@[expose] public section

namespace ElectrokineticTransportLaw.Proofs.Thm2Benchmarks

open MeasureTheory Filter Topology

/-! ### Elementary Calculus Helpers -/

private lemma hasDerivAt_sq_fun {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y => (f y) ^ 2) (2 * f x * f') x := by
  have h0 := hf.fun_mul hf
  have hd : f' * f x + f x * f' = 2 * f x * f' := by ring
  have hfun : (fun y => (f y) ^ 2) = (fun y => f y * f y) := by
    ext y
    ring
  rw [hfun, ← hd]
  exact h0

private lemma hasDerivAt_cube_fun {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y => (f y) ^ 3) (3 * (f x) ^ 2 * f') x := by
  have h0 := (hasDerivAt_sq_fun hf).fun_mul hf
  have hd : (2 * f x * f') * f x + (f x) ^ 2 * f' = 3 * (f x) ^ 2 * f' := by ring
  have hfun : (fun y => (f y) ^ 3) = (fun y => (f y) ^ 2 * f y) := by
    ext y
    ring
  rw [hfun, ← hd]
  exact h0

private lemma rpow_half_sq {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← Real.rpow_natCast (x ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hx]
  have hexp : (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 := by norm_num
  rw [hexp, Real.rpow_one]

/-! ### Conjunct 1: Circular Capillary Benchmark `F_cyl` -/

private noncomputable def f_cyl (s : ℝ) : ℝ :=
  -s - Real.log (1 - s)

private noncomputable def g_cyl (s : ℝ) : ℝ :=
  s ^ 2 / (2 * (1 - s)) - f_cyl s

private noncomputable def G_cyl (s : ℝ) : ℝ :=
  2 * s ^ 2 / (3 - 2 * s) + s + Real.log (1 - s)

private lemma hasDerivAt_f_cyl {s : ℝ} (hs : s < 1) :
    HasDerivAt f_cyl (s / (1 - s)) s := by
  have h1s : 1 - s ≠ 0 := by linarith
  have h_log : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((0 - 1) / (1 - s)) s :=
    ((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)).log h1s
  have h0 := (hasDerivAt_id' s).fun_neg.fun_sub h_log
  have hd : -1 - (0 - 1) / (1 - s) = s / (1 - s) := by
    field_simp [h1s]
    ring
  change HasDerivAt (fun x : ℝ => -x - Real.log (1 - x)) (s / (1 - s)) s
  rw [← hd]
  exact h0

private lemma hasDerivAt_g_cyl {s : ℝ} (hs : s < 1) :
    HasDerivAt g_cyl (s ^ 2 / (2 * (1 - s) ^ 2)) s := by
  have h1s : 1 - s ≠ 0 := by linarith
  have h21s : 2 * (1 - s) ≠ 0 := by linarith
  have h_num : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s * 1) s :=
    hasDerivAt_sq_fun (hasDerivAt_id' s)
  have h_den : HasDerivAt (fun x : ℝ => 2 * (1 - x)) (2 * (0 - 1)) s :=
    ((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)).const_mul 2
  have h0 := (h_num.fun_div h_den h21s).fun_sub (hasDerivAt_f_cyl hs)
  have hd :
      ((2 * s * 1) * (2 * (1 - s)) - s ^ 2 * (2 * (0 - 1))) / (2 * (1 - s)) ^ 2 -
          s / (1 - s) =
        s ^ 2 / (2 * (1 - s) ^ 2) := by
    field_simp [h1s]
    ring
  change HasDerivAt (fun x : ℝ => x ^ 2 / (2 * (1 - x)) - f_cyl x) (s ^ 2 / (2 * (1 - s) ^ 2)) s
  rw [← hd]
  exact h0

private lemma f_cyl_pos_and_bound {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    0 < f_cyl s ∧ f_cyl s < s ^ 2 / (2 * (1 - s)) := by
  have hmono_f : StrictMonoOn f_cyl (Set.Ico 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 1)
      (fun x hx => (hasDerivAt_f_cyl hx.2).continuousAt.continuousWithinAt) ?_
    intro x hx
    rw [interior_Ico] at hx
    rw [(hasDerivAt_f_cyl hx.2).deriv]
    have h1x : 0 < 1 - x := by linarith [hx.2]
    exact div_pos hx.1 h1x
  have hmono_g : StrictMonoOn g_cyl (Set.Ico 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 1)
      (fun x hx => (hasDerivAt_g_cyl hx.2).continuousAt.continuousWithinAt) ?_
    intro x hx
    rw [interior_Ico] at hx
    rw [(hasDerivAt_g_cyl hx.2).deriv]
    have h1x : 0 < 1 - x := by linarith [hx.2]
    have hx0 : 0 < x := hx.1
    positivity
  have hf0 : f_cyl 0 = 0 := by simp [f_cyl]
  have hg0 : g_cyl 0 = 0 := by simp [g_cyl, f_cyl]
  have h0_mem : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  have hs_mem : s ∈ Set.Ico (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
  have hf_pos : 0 < f_cyl s := by
    have hlt := hmono_f h0_mem hs_mem hs.1
    linarith
  have hg_pos : 0 < g_cyl s := by
    have hlt := hmono_g h0_mem hs_mem hs.1
    linarith
  refine ⟨hf_pos, ?_⟩
  dsimp only [g_cyl] at hg_pos
  linarith

private lemma tendsto_F_cyl_zero :
    Tendsto F_cyl (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h_upper :
      Tendsto (fun s : ℝ => s / (2 * (1 - s))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hcont : ContinuousAt (fun s : ℝ => s / (2 * (1 - s))) 0 :=
      continuousAt_id.div (continuousAt_const.mul (continuousAt_const.sub continuousAt_id))
        (by norm_num)
    have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have hval : (0 : ℝ) / (2 * (1 - 0)) = 0 := by norm_num
    rwa [hval] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper ?_ ?_
  · refine eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)) fun s hs => ?_
    have hf := (f_cyl_pos_and_bound hs).1
    have h1s : 0 < 1 - s := by linarith [hs.2]
    have hs0 : 0 < s := hs.1
    change 0 ≤ 2 * (1 - s) * (f_cyl s) ^ 2 / s ^ 3
    positivity
  · refine eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)) fun s hs => ?_
    obtain ⟨hf_pos, hf_lt⟩ := f_cyl_pos_and_bound hs
    have h1s : 0 < 1 - s := by linarith [hs.2]
    have hs0 : 0 < s := hs.1
    have hsq : (f_cyl s) ^ 2 ≤ (s ^ 2 / (2 * (1 - s))) ^ 2 :=
      pow_le_pow_left₀ hf_pos.le hf_lt.le 2
    have hmul : 2 * (1 - s) * (f_cyl s) ^ 2 ≤ 2 * (1 - s) * (s ^ 2 / (2 * (1 - s))) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have hdiv :
        2 * (1 - s) * (f_cyl s) ^ 2 / s ^ 3 ≤
          2 * (1 - s) * (s ^ 2 / (2 * (1 - s))) ^ 2 / s ^ 3 :=
      div_le_div_of_nonneg_right hmul (by positivity)
    have heq : 2 * (1 - s) * (s ^ 2 / (2 * (1 - s))) ^ 2 / s ^ 3 = s / (2 * (1 - s)) := by
      field [hs0.ne', h1s.ne']
    change 2 * (1 - s) * (f_cyl s) ^ 2 / s ^ 3 ≤ s / (2 * (1 - s))
    linarith

private lemma tendsto_F_cyl_one :
    Tendsto F_cyl (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  have h_sub :
      Tendsto (fun s : ℝ => 1 - s) (nhdsWithin 1 (Set.Iio 1)) (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun s hs => sub_pos.mpr hs⟩
    have hc : ContinuousAt (fun s : ℝ => 1 - s) 1 := continuousAt_const.sub continuousAt_id
    have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    have hval : (1 : ℝ) - 1 = 0 := sub_self 1
    rwa [hval] at ht
  have h_log1 :
      Tendsto (fun s : ℝ => Real.log (1 - s) * (1 - s) ^ (1 : ℝ))
        (nhdsWithin 1 (Set.Iio 1)) (nhds 0) :=
    (tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one).comp h_sub
  have h_log_half :
      Tendsto (fun s : ℝ => Real.log (1 - s) * (1 - s) ^ (1 / 2 : ℝ))
        (nhdsWithin 1 (Set.Iio 1)) (nhds 0) :=
    (tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 1 / 2)).comp h_sub
  have h_id : Tendsto (fun s : ℝ => s) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  have h_one_sub : Tendsto (fun s : ℝ => 1 - s) (nhdsWithin 1 (Set.Iio 1)) (nhds (1 - 1)) :=
    tendsto_const_nhds.sub h_id
  let proxy : ℝ → ℝ := fun s =>
    (2 * ((1 - s) * s ^ 2 + 2 * s * (Real.log (1 - s) * (1 - s) ^ (1 : ℝ)) +
      (Real.log (1 - s) * (1 - s) ^ (1 / 2 : ℝ)) ^ 2)) / s ^ 3
  have h_proxy : Tendsto proxy (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    have ht :=
      ((((h_one_sub.mul (h_id.pow 2)).add ((h_id.const_mul 2).mul h_log1)).add
        (h_log_half.pow 2)).const_mul 2).div (h_id.pow 3) (by norm_num)
    have hval :
        (2 * (((1 : ℝ) - 1) * 1 ^ 2 + (2 * 1) * 0 + 0 ^ 2)) / 1 ^ 3 = 0 := by norm_num
    dsimp only [proxy]
    rwa [hval] at ht
  refine h_proxy.congr' ?_
  refine eventually_of_mem (Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)) fun s hs => ?_
  have h1s_nn : 0 ≤ 1 - s := by linarith [hs.2]
  have hr1 : (1 - s) ^ (1 : ℝ) = 1 - s := Real.rpow_one (1 - s)
  have hr_half : ((1 - s) ^ (1 / 2 : ℝ)) ^ 2 = 1 - s := rpow_half_sq h1s_nn
  dsimp only [proxy, F_cyl]
  rw [hr1, mul_pow (Real.log (1 - s)) ((1 - s) ^ (1 / 2 : ℝ)) 2, hr_half]
  ring

private lemma hasDerivAt_G_cyl {s : ℝ} (hs : s < 1) :
    HasDerivAt G_cyl (s * (3 - 4 * s) / ((1 - s) * (3 - 2 * s) ^ 2)) s := by
  have h1s : 1 - s ≠ 0 := by linarith
  have h32s : 3 - 2 * s ≠ 0 := by linarith
  have h_num : HasDerivAt (fun x : ℝ => 2 * x ^ 2) (2 * (2 * s * 1)) s :=
    (hasDerivAt_sq_fun (hasDerivAt_id' s)).const_mul 2
  have h_den : HasDerivAt (fun x : ℝ => 3 - 2 * x) (0 - 2 * 1) s :=
    (hasDerivAt_const s (3 : ℝ)).fun_sub ((hasDerivAt_id' s).const_mul 2)
  have h_log : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((0 - 1) / (1 - s)) s :=
    ((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)).log h1s
  have h0 := ((h_num.fun_div h_den h32s).fun_add (hasDerivAt_id' s)).fun_add h_log
  have hd :
      (((2 * (2 * s * 1)) * (3 - 2 * s) - (2 * s ^ 2) * (0 - 2 * 1)) / (3 - 2 * s) ^ 2 + 1) +
          (0 - 1) / (1 - s) =
        s * (3 - 4 * s) / ((1 - s) * (3 - 2 * s) ^ 2) := by
    field_simp [h1s, h32s]
    ring
  change HasDerivAt (fun x : ℝ => 2 * x ^ 2 / (3 - 2 * x) + x + Real.log (1 - x)) _ s
  rw [← hd]
  exact h0

private lemma hasDerivAt_F_cyl {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    HasDerivAt F_cyl (2 * f_cyl s * (3 - 2 * s) * G_cyl s / s ^ 4) s := by
  have h1s : 1 - s ≠ 0 := by linarith
  have h32s : 3 - 2 * s ≠ 0 := by linarith
  have hs_ne : s ≠ 0 := hs0.ne'
  have hs3_ne : s ^ 3 ≠ 0 := pow_ne_zero 3 hs_ne
  have h_left : HasDerivAt (fun x : ℝ => 2 * (1 - x)) (2 * (0 - 1)) s :=
    ((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)).const_mul 2
  have h_f2 : HasDerivAt (fun x : ℝ => (f_cyl x) ^ 2) (2 * f_cyl s * (s / (1 - s))) s :=
    hasDerivAt_sq_fun (hasDerivAt_f_cyl hs1)
  have h_num := h_left.fun_mul h_f2
  have h_den : HasDerivAt (fun x : ℝ => x ^ 3) (3 * s ^ 2 * 1) s :=
    hasDerivAt_cube_fun (hasDerivAt_id' s)
  have h0 := h_num.fun_div h_den hs3_ne
  have hd :
      (((2 * (0 - 1)) * (f_cyl s) ^ 2 + (2 * (1 - s)) * (2 * f_cyl s * (s / (1 - s)))) * s ^ 3 -
          (2 * (1 - s) * (f_cyl s) ^ 2) * (3 * s ^ 2 * 1)) / (s ^ 3) ^ 2 =
        2 * f_cyl s * (3 - 2 * s) * G_cyl s / s ^ 4 := by
    dsimp only [f_cyl, G_cyl]
    field_simp [h1s, h32s, hs_ne]
    ring
  change HasDerivAt (fun x : ℝ => 2 * (1 - x) * (f_cyl x) ^ 2 / x ^ 3) _ s
  rw [← hd]
  exact h0

private lemma existsUnique_F_cyl_max :
    ∃! s_star : ℝ, s_star ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ s ∈ Set.Ioo (0 : ℝ) 1, F_cyl s ≤ F_cyl s_star) ∧
      s_star ∈ Set.Ioo (3 / 4 : ℝ) 1 ∧
      StrictMonoOn F_cyl (Set.Ioc 0 s_star) ∧
      StrictAntiOn F_cyl (Set.Ico s_star 1) := by
  have hG_mono : StrictMonoOn G_cyl (Set.Icc 0 (3 / 4)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 (3 / 4))
      (fun x hx => (hasDerivAt_G_cyl (by linarith [hx.2])).continuousAt.continuousWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_G_cyl (by linarith [hx.2])).deriv]
    have hx0 : 0 < x := hx.1
    have h34x : 0 < 3 - 4 * x := by linarith [hx.2]
    have h1x : 0 < 1 - x := by linarith [hx.2]
    have h32x : 0 < 3 - 2 * x := by linarith [hx.2]
    positivity
  have hG_anti : StrictAntiOn G_cyl (Set.Ico (3 / 4) 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico (3 / 4) 1)
      (fun x hx => (hasDerivAt_G_cyl hx.2).continuousAt.continuousWithinAt) ?_
    intro x hx
    rw [interior_Ico] at hx
    rw [(hasDerivAt_G_cyl hx.2).deriv]
    have hx0 : 0 < x := by linarith [hx.1]
    have h34x : 3 - 4 * x < 0 := by linarith [hx.1]
    have h1x : 0 < 1 - x := by linarith [hx.2]
    have h32x : 0 < 3 - 2 * x := by linarith [hx.2]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hx0 h34x) (by positivity)
  have hG0 : G_cyl 0 = 0 := by simp [G_cyl]
  have hG34_pos : 0 < G_cyl (3 / 4) := by
    have hlt :=
      hG_mono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num : (0 : ℝ) < 3 / 4)
    linarith
  let b : ℝ := 1 - Real.exp (-4)
  have hexp4 : (5 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp 4]
  have hexp_pos : 0 < Real.exp (-4) := Real.exp_pos (-4)
  have hprod : Real.exp (-4) * Real.exp 4 = 1 := by
    have hsum : (-4 : ℝ) + 4 = 0 := by norm_num
    rw [← Real.exp_add, hsum, Real.exp_zero]
  have hmul5 : Real.exp (-4) * 5 ≤ Real.exp (-4) * Real.exp 4 :=
    mul_le_mul_of_nonneg_left hexp4 hexp_pos.le
  have hexp_le : Real.exp (-4) ≤ 1 / 5 := by linarith
  have hb_gt : 3 / 4 < b := by
    dsimp only [b]
    linarith
  have hb_lt : b < 1 := by
    dsimp only [b]
    linarith
  have hGb_neg : G_cyl b < 0 := by
    have h1b : 1 - b = Real.exp (-4) := by
      dsimp only [b]
      ring
    have hlog1b : Real.log (1 - b) = -4 := by rw [h1b, Real.log_exp]
    have hb_pos : 0 < b := by linarith
    have hb2_le : b ^ 2 ≤ b := by
      have hm : b * b ≤ 1 * b := mul_le_mul_of_nonneg_right hb_lt.le hb_pos.le
      rw [sq]
      linarith
    have h32b : 1 < 3 - 2 * b := by linarith
    have hfrac_lt : 2 * b ^ 2 / (3 - 2 * b) < 2 := by
      rw [div_lt_iff₀ (by linarith)]
      linarith
    dsimp only [G_cyl]
    rw [hlog1b]
    linarith
  have h_ivt :=
    intermediate_value_Ioo' hb_gt.le
      (fun x hx => (hasDerivAt_G_cyl (by linarith [hx.2])).continuousAt.continuousWithinAt)
      ⟨hGb_neg, hG34_pos⟩
  rcases h_ivt with ⟨s_star, hs_mem, hGs_zero⟩
  have hs_34_1 : s_star ∈ Set.Ioo (3 / 4 : ℝ) 1 := ⟨hs_mem.1, by linarith [hs_mem.2]⟩
  have hs_0_1 : s_star ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hs_34_1.1], hs_34_1.2⟩
  have hG_pos_left : ∀ s ∈ Set.Ioo 0 s_star, 0 < G_cyl s := by
    intro s hs
    rcases le_or_gt s (3 / 4) with hs34 | hs34
    · have hlt := hG_mono ⟨le_rfl, by norm_num⟩ ⟨hs.1.le, hs34⟩ hs.1
      linarith
    · have hlt := hG_anti ⟨hs34.le, by linarith [hs.2, hs_0_1.2]⟩ ⟨hs_34_1.1.le, hs_34_1.2⟩ hs.2
      linarith
  have hG_neg_right : ∀ s ∈ Set.Ioo s_star 1, G_cyl s < 0 := by
    intro s hs
    have hlt := hG_anti ⟨hs_34_1.1.le, hs_34_1.2⟩ ⟨by linarith [hs.1, hs_34_1.1], hs.2⟩ hs.1
    linarith
  have hF_mono : StrictMonoOn F_cyl (Set.Ioc 0 s_star) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 s_star)
      (fun x hx =>
        (hasDerivAt_F_cyl hx.1 (by linarith [hx.2, hs_0_1.2])).continuousAt.continuousWithinAt) ?_
    intro x hx
    rw [interior_Ioc] at hx
    have hx1 : x < 1 := by linarith [hx.2, hs_0_1.2]
    rw [(hasDerivAt_F_cyl hx.1 hx1).deriv]
    have hf_pos : 0 < f_cyl x := (f_cyl_pos_and_bound ⟨hx.1, hx1⟩).1
    have h32x : 0 < 3 - 2 * x := by linarith
    have hGx : 0 < G_cyl x := hG_pos_left x hx
    have hx0 : 0 < x := hx.1
    positivity
  have hF_anti : StrictAntiOn F_cyl (Set.Ico s_star 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico s_star 1)
      (fun x hx =>
        (hasDerivAt_F_cyl (by linarith [hx.1, hs_0_1.1]) hx.2).continuousAt.continuousWithinAt) ?_
    intro x hx
    rw [interior_Ico] at hx
    have hx0 : 0 < x := by linarith [hx.1, hs_0_1.1]
    rw [(hasDerivAt_F_cyl hx0 hx.2).deriv]
    have hf_pos : 0 < f_cyl x := (f_cyl_pos_and_bound ⟨hx0, hx.2⟩).1
    have h32x : 0 < 3 - 2 * x := by linarith [hx.2]
    have hGx : G_cyl x < 0 := hG_neg_right x hx
    have hnum_neg : 2 * f_cyl x * (3 - 2 * x) * G_cyl x < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hGx
    exact div_neg_of_neg_of_pos hnum_neg (by positivity)
  have hF_max : ∀ s ∈ Set.Ioo (0 : ℝ) 1, F_cyl s ≤ F_cyl s_star := by
    intro s hs
    rcases lt_trichotomy s s_star with hlt | rfl | hgt
    · exact (hF_mono ⟨hs.1, hlt.le⟩ ⟨hs_0_1.1, le_rfl⟩ hlt).le
    · exact le_rfl
    · exact (hF_anti ⟨le_rfl, hs_0_1.2⟩ ⟨hgt.le, hs.2⟩ hgt).le
  refine ⟨s_star, ⟨hs_0_1, hF_max, hs_34_1, hF_mono, hF_anti⟩, ?_⟩
  rintro y ⟨hy_01, hy_max, _, _, _⟩
  have hle : F_cyl s_star ≤ F_cyl y := hy_max s_star hs_0_1
  rcases lt_trichotomy y s_star with hlt | rfl | hgt
  · have hstrict := hF_mono ⟨hy_01.1, hlt.le⟩ ⟨hs_0_1.1, le_rfl⟩ hlt
    linarith
  · rfl
  · have hstrict := hF_anti ⟨le_rfl, hs_0_1.2⟩ ⟨hgt.le, hy_01.2⟩ hgt
    linarith

/-! ### Conjunct 2: Planar Slit Benchmark `F_slit` -/

private lemma continuousOn_mul_tan :
    ContinuousOn (fun x : ℝ => x * Real.tan x) (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :=
  fun _x hx =>
    (continuousAt_id.mul
      (Real.continuousAt_tan.mpr (Real.cos_pos_of_mem_Ioo hx).ne')).continuousWithinAt

private lemma uIcc_zero_subset_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Set.uIcc 0 θ ⊆ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have hpi : 0 < Real.pi / 2 := by positivity
  rcases le_total 0 θ with h0 | h0
  · rw [Set.uIcc_of_le h0]
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2, hθ.2]⟩
  · rw [Set.uIcc_comm, Set.uIcc_of_le h0]
    intro x hx
    exact ⟨by linarith [hx.1, hθ.1], by linarith [hx.2]⟩

private lemma intervalIntegrable_mul_tan {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    IntervalIntegrable (fun x : ℝ => x * Real.tan x) volume 0 θ :=
  (continuousOn_mul_tan.mono (uIcc_zero_subset_Ioo hθ)).intervalIntegrable

private lemma hasDerivAt_I1_slit {θ : ℝ} (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    HasDerivAt I1_slit (θ * Real.tan θ) θ :=
  intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_mul_tan hθ)
    (continuousOn_mul_tan.stronglyMeasurableAtFilter isOpen_Ioo θ hθ)
    (continuousAt_id.mul (Real.continuousAt_tan.mpr (Real.cos_pos_of_mem_Ioo hθ).ne'))

private lemma tan_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) :
    0 < Real.tan x := by
  rw [Real.tan_eq_sin_div_cos]
  have hs : 0 < Real.sin x := Real.sin_pos_of_mem_Ioo ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩
  have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
  exact div_pos hs hc

private lemma tan_nonneg_of_mem_Ico {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) (Real.pi / 2)) :
    0 ≤ Real.tan x := by
  rw [Real.tan_eq_sin_div_cos]
  have hs : 0 ≤ Real.sin x :=
    Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2, Real.pi_pos])
  have hc : 0 < Real.cos x :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
  exact div_nonneg hs hc.le

private lemma I1_slit_pos {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) :
    0 < I1_slit θ := by
  have hθ_wide : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (intervalIntegrable_mul_tan hθ_wide)
    (fun x hx => ?_) hθ.1
  have htan : 0 < Real.tan x := tan_pos_of_mem_Ioo ⟨hx.1, by linarith [hx.2, hθ.2]⟩
  exact mul_pos hx.1 htan

private lemma I1_slit_upper_zero {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) :
    I1_slit θ ≤ θ ^ 2 * Real.tan θ := by
  have hθ_wide : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hle :
      I1_slit θ ≤ ∫ _ in (0 : ℝ)..θ, (θ * Real.tan θ) := by
    refine intervalIntegral.integral_mono_on hθ.1.le (intervalIntegrable_mul_tan hθ_wide)
      intervalIntegrable_const ?_
    intro x hx
    have htan_le : Real.tan x ≤ Real.tan θ := by
      rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
      have hsin : Real.sin x ≤ Real.sin θ :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hx.1, Real.pi_pos]) hθ.2.le hx.2
      have hcos : Real.cos θ ≤ Real.cos x :=
        Real.cos_le_cos_of_nonneg_of_le_pi hx.1 (by linarith [hθ.2, Real.pi_pos]) hx.2
      have hsθ : 0 < Real.sin θ :=
        Real.sin_pos_of_mem_Ioo ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩
      have hcθ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ_wide
      exact div_le_div₀ hsθ.le hsin hcθ hcos
    have htan_nn : 0 ≤ Real.tan x := tan_nonneg_of_mem_Ico ⟨hx.1, by linarith [hx.2, hθ.2]⟩
    exact mul_le_mul hx.2 htan_le htan_nn hθ.1.le
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  linarith

private lemma integral_tan_eq {a b : ℝ} (ha : -(Real.pi / 2) < a) (hab : a ≤ b)
    (hb : b < Real.pi / 2) :
    ∫ x in a..b, Real.tan x = Real.log (Real.cos a) - Real.log (Real.cos b) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => -Real.log (Real.cos x))]
  · ring
  · rw [Set.uIcc_of_le hab]
    intro x hx
    have hc : 0 < Real.cos x :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h0 := (((hasDerivAt_id' x).cos).log hc.ne').fun_neg
    have hd : -((-Real.sin x * 1) / Real.cos x) = Real.tan x := by
      rw [Real.tan_eq_sin_div_cos]
      ring
    change HasDerivAt (fun y : ℝ => -Real.log (Real.cos y)) (Real.tan x) x
    rw [← hd]
    exact h0
  · refine ContinuousOn.intervalIntegrable_of_Icc hab (fun x hx => ?_)
    have hc : 0 < Real.cos x :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact (Real.continuousAt_tan.mpr hc.ne').continuousWithinAt

private lemma tendsto_F_slit_zero :
    Tendsto F_slit (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h_upper :
      Tendsto (fun θ : ℝ => 3 * θ * Real.tan θ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hcont : ContinuousAt (fun θ : ℝ => 3 * θ * Real.tan θ) 0 :=
      (continuousAt_const.mul continuousAt_id).mul
        (Real.continuousAt_tan.mpr (by rw [Real.cos_zero]; exact one_ne_zero))
    have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have hval : (3 : ℝ) * 0 * Real.tan 0 = 0 := by simp
    rwa [hval] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper ?_ ?_
  · refine eventually_of_mem
      (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 2)) fun θ hθ => ?_
    have hI : 0 < I1_slit θ := I1_slit_pos hθ
    have htan : 0 < Real.tan θ := tan_pos_of_mem_Ioo hθ
    have hθ0 : 0 < θ := hθ.1
    dsimp only [F_slit]
    positivity
  · refine eventually_of_mem
      (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 2)) fun θ hθ => ?_
    have hI_pos : 0 < I1_slit θ := I1_slit_pos hθ
    have hI_le : I1_slit θ ≤ θ ^ 2 * Real.tan θ := I1_slit_upper_zero hθ
    have htan : 0 < Real.tan θ := tan_pos_of_mem_Ioo hθ
    have hθ0 : 0 < θ := hθ.1
    have hsq : (I1_slit θ) ^ 2 ≤ (θ ^ 2 * Real.tan θ) ^ 2 :=
      pow_le_pow_left₀ hI_pos.le hI_le 2
    have hmul : 3 * (I1_slit θ) ^ 2 ≤ 3 * (θ ^ 2 * Real.tan θ) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by norm_num)
    have hdiv :
        3 * (I1_slit θ) ^ 2 / (θ ^ 3 * Real.tan θ) ≤
          3 * (θ ^ 2 * Real.tan θ) ^ 2 / (θ ^ 3 * Real.tan θ) :=
      div_le_div_of_nonneg_right hmul (by positivity)
    have heq : 3 * (θ ^ 2 * Real.tan θ) ^ 2 / (θ ^ 3 * Real.tan θ) = 3 * θ * Real.tan θ := by
      field [hθ0.ne', htan.ne']
    dsimp only [F_slit]
    linarith

private lemma tendsto_F_slit_pi_div_two :
    Tendsto F_slit (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) (nhds 0) := by
  have h_cos :
      Tendsto Real.cos (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2)))
        (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have ht :=
        (Real.continuous_cos.tendsto (Real.pi / 2)).mono_left
          (nhdsWithin_le_nhds (s := Set.Iio (Real.pi / 2)))
      rwa [Real.cos_pi_div_two] at ht
    · refine eventually_of_mem
        (Ioo_mem_nhdsLT (by positivity : (0 : ℝ) < Real.pi / 2)) fun θ hθ => ?_
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have h_log_cos :
      Tendsto (fun θ : ℝ => Real.log (Real.cos θ) * (Real.cos θ) ^ (1 / 2 : ℝ))
        (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) (nhds 0) :=
    (tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 1 / 2)).comp h_cos
  let C_pref : ℝ → ℝ := fun θ => 3 * Real.pi ^ 2 / (4 * θ ^ 3 * Real.sin θ)
  have h_pref :
      Tendsto C_pref (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2)))
        (nhds (C_pref (Real.pi / 2))) := by
    have hden_ne : 4 * (Real.pi / 2) ^ 3 * Real.sin (Real.pi / 2) ≠ 0 := by
      rw [Real.sin_pi_div_two]
      have hpi : 0 < Real.pi := Real.pi_pos
      positivity
    have hcont : ContinuousAt C_pref (Real.pi / 2) :=
      continuousAt_const.div
        ((continuousAt_const.mul (continuousAt_id.pow 3)).mul Real.continuous_sin.continuousAt)
        hden_ne
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  let upper : ℝ → ℝ := fun θ =>
    C_pref θ * (Real.log (Real.cos θ) * (Real.cos θ) ^ (1 / 2 : ℝ)) ^ 2
  have h_upper :
      Tendsto upper (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) (nhds 0) := by
    have ht := h_pref.mul (h_log_cos.pow 2)
    have hval : C_pref (Real.pi / 2) * (0 : ℝ) ^ 2 = 0 := by ring
    dsimp only [upper]
    rwa [hval] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper ?_ ?_
  · refine eventually_of_mem
      (Ioo_mem_nhdsLT (by positivity : (0 : ℝ) < Real.pi / 2)) fun θ hθ => ?_
    have hI : 0 < I1_slit θ := I1_slit_pos hθ
    have htan : 0 < Real.tan θ := tan_pos_of_mem_Ioo hθ
    have hθ0 : 0 < θ := hθ.1
    dsimp only [F_slit]
    positivity
  · refine eventually_of_mem
      (Ioo_mem_nhdsLT (by positivity : (0 : ℝ) < Real.pi / 2)) fun θ hθ => ?_
    have hθ_wide : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hcont_tan : ContinuousOn Real.tan (Set.Icc 0 θ) := by
      intro x hx
      have hc : 0 < Real.cos x :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, hθ.2]⟩
      exact (Real.continuousAt_tan.mpr hc.ne').continuousWithinAt
    have hI_le : I1_slit θ ≤ (Real.pi / 2) * (-Real.log (Real.cos θ)) := by
      have hm :
          I1_slit θ ≤ ∫ x in (0 : ℝ)..θ, (Real.pi / 2) * Real.tan x := by
        refine intervalIntegral.integral_mono_on hθ.1.le (intervalIntegrable_mul_tan hθ_wide)
          ((continuousOn_const.mul hcont_tan).intervalIntegrable_of_Icc hθ.1.le) ?_
        intro x hx
        have htan_nn : 0 ≤ Real.tan x := tan_nonneg_of_mem_Ico ⟨hx.1, by linarith [hx.2, hθ.2]⟩
        exact mul_le_mul_of_nonneg_right (by linarith [hx.2, hθ.2]) htan_nn
      rw [intervalIntegral.integral_const_mul,
        integral_tan_eq (by linarith [Real.pi_pos]) hθ.1.le hθ.2, Real.cos_zero, Real.log_one,
        zero_sub] at hm
      exact hm
    have hI_pos : 0 < I1_slit θ := I1_slit_pos hθ
    have htan : 0 < Real.tan θ := tan_pos_of_mem_Ioo hθ
    have hs : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩
    have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ_wide
    have hθ0 : 0 < θ := hθ.1
    have hsq : (I1_slit θ) ^ 2 ≤ ((Real.pi / 2) * (-Real.log (Real.cos θ))) ^ 2 :=
      pow_le_pow_left₀ hI_pos.le hI_le 2
    have hmul : 3 * (I1_slit θ) ^ 2 ≤ 3 * ((Real.pi / 2) * (-Real.log (Real.cos θ))) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by norm_num)
    have hdiv :
        F_slit θ ≤ 3 * ((Real.pi / 2) * (-Real.log (Real.cos θ))) ^ 2 / (θ ^ 3 * Real.tan θ) :=
      div_le_div_of_nonneg_right hmul (by positivity)
    have heq :
        3 * ((Real.pi / 2) * (-Real.log (Real.cos θ))) ^ 2 / (θ ^ 3 * Real.tan θ) = upper θ := by
      dsimp only [upper, C_pref]
      rw [Real.tan_eq_sin_div_cos, mul_pow (Real.log (Real.cos θ)) ((Real.cos θ) ^ (1 / 2 : ℝ)) 2,
        rpow_half_sq hc.le]
      field [hθ0.ne', hs.ne', hc.ne']
    linarith

private noncomputable def k_slit (θ : ℝ) : ℝ :=
  ((Real.cos θ) ^ 2 - (Real.sin θ) ^ 2) * θ - Real.sin θ * Real.cos θ

private noncomputable def q_slit (θ : ℝ) : ℝ :=
  4 * (Real.cos θ) ^ 2 - 1 + 2 * (Real.sin θ * Real.cos θ / θ) +
    3 * (Real.sin θ * Real.cos θ / θ) ^ 2

private noncomputable def H_slit (θ : ℝ) : ℝ :=
  2 * θ ^ 2 * (Real.sin θ) ^ 2 / (3 * Real.sin θ * Real.cos θ + θ) - I1_slit θ

private lemma hasDerivAt_k_slit (θ : ℝ) :
    HasDerivAt k_slit (-4 * θ * Real.sin θ * Real.cos θ) θ := by
  have hc2 : HasDerivAt (fun x : ℝ => (Real.cos x) ^ 2) (2 * Real.cos θ * (-Real.sin θ * 1)) θ :=
    hasDerivAt_sq_fun (hasDerivAt_id' θ).cos
  have hs2 : HasDerivAt (fun x : ℝ => (Real.sin x) ^ 2) (2 * Real.sin θ * (Real.cos θ * 1)) θ :=
    hasDerivAt_sq_fun (hasDerivAt_id' θ).sin
  have h_left := (hc2.fun_sub hs2).fun_mul (hasDerivAt_id' θ)
  have h_right := (hasDerivAt_id' θ).sin.fun_mul (hasDerivAt_id' θ).cos
  have h0 := h_left.fun_sub h_right
  have hd :
      ((2 * Real.cos θ * (-Real.sin θ * 1) - 2 * Real.sin θ * (Real.cos θ * 1)) * θ +
          ((Real.cos θ) ^ 2 - (Real.sin θ) ^ 2) * 1) -
        ((Real.cos θ * 1) * Real.cos θ + Real.sin θ * (-Real.sin θ * 1)) =
      -4 * θ * Real.sin θ * Real.cos θ := by
    ring
  change HasDerivAt
    (fun x : ℝ => ((Real.cos x) ^ 2 - (Real.sin x) ^ 2) * x - Real.sin x * Real.cos x) _ θ
  rw [← hd]
  exact h0

private lemma k_slit_neg {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) :
    k_slit θ < 0 := by
  have h_anti : StrictAntiOn k_slit (Set.Icc 0 (Real.pi / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 (Real.pi / 2))
      (fun x _ => (hasDerivAt_k_slit x).continuousAt.continuousWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_k_slit x).deriv]
    have hs : 0 < Real.sin x := Real.sin_pos_of_mem_Ioo ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩
    have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
    have hpos : 0 < 4 * x * Real.sin x * Real.cos x := by
      have hx0 : 0 < x := hx.1
      positivity
    linarith
  have hk0 : k_slit 0 = 0 := by simp [k_slit]
  have hlt :=
    h_anti ⟨le_rfl, by positivity⟩ ⟨hθ.1.le, hθ.2.le⟩ hθ.1
  linarith

private lemma hasDerivAt_q_slit {θ : ℝ} (hθ : θ ≠ 0) :
    HasDerivAt q_slit
      (-8 * Real.cos θ * Real.sin θ + 2 * (k_slit θ / θ ^ 2) +
        6 * (Real.sin θ * Real.cos θ / θ) * (k_slit θ / θ ^ 2)) θ := by
  have h4c2 :
      HasDerivAt (fun x : ℝ => 4 * (Real.cos x) ^ 2)
        (4 * (2 * Real.cos θ * (-Real.sin θ * 1))) θ :=
    (hasDerivAt_sq_fun (hasDerivAt_id' θ).cos).const_mul 4
  have h_sc_div :
      HasDerivAt (fun x : ℝ => Real.sin x * Real.cos x / x) (k_slit θ / θ ^ 2) θ := by
    have h0 :=
      ((hasDerivAt_id' θ).sin.fun_mul (hasDerivAt_id' θ).cos).fun_div (hasDerivAt_id' θ) hθ
    have hd :
        (((Real.cos θ * 1) * Real.cos θ + Real.sin θ * (-Real.sin θ * 1)) * θ -
            (Real.sin θ * Real.cos θ) * 1) / θ ^ 2 =
          k_slit θ / θ ^ 2 := by
      dsimp only [k_slit]
      ring
    rw [← hd]
    exact h0
  have h_term2 := h_sc_div.const_mul 2
  have h_term3 := (hasDerivAt_sq_fun h_sc_div).const_mul 3
  have h0 := ((h4c2.fun_sub (hasDerivAt_const θ (1 : ℝ))).fun_add h_term2).fun_add h_term3
  have hd :
      ((4 * (2 * Real.cos θ * (-Real.sin θ * 1)) - 0) + 2 * (k_slit θ / θ ^ 2)) +
          3 * (2 * (Real.sin θ * Real.cos θ / θ) * (k_slit θ / θ ^ 2)) =
        -8 * Real.cos θ * Real.sin θ + 2 * (k_slit θ / θ ^ 2) +
          6 * (Real.sin θ * Real.cos θ / θ) * (k_slit θ / θ ^ 2) := by
    ring
  change HasDerivAt
    (fun x : ℝ =>
      4 * (Real.cos x) ^ 2 - 1 + 2 * (Real.sin x * Real.cos x / x) +
        3 * (Real.sin x * Real.cos x / x) ^ 2) _ θ
  rw [← hd]
  exact h0

private lemma q_slit_strictAnti :
    StrictAntiOn q_slit (Set.Ioc 0 (Real.pi / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 (Real.pi / 2))
    (fun x hx => (hasDerivAt_q_slit hx.1.ne').continuousAt.continuousWithinAt) ?_
  intro x hx
  rw [interior_Ioc] at hx
  rw [(hasDerivAt_q_slit hx.1.ne').deriv]
  have hs : 0 < Real.sin x := Real.sin_pos_of_mem_Ioo ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩
  have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
  have hk : k_slit x < 0 := k_slit_neg hx
  have hx0 : 0 < x := hx.1
  have h1 : -8 * Real.cos x * Real.sin x < 0 := by
    have hp : 0 < 8 * Real.cos x * Real.sin x := by positivity
    linarith
  have hkx : k_slit x / x ^ 2 < 0 := div_neg_of_neg_of_pos hk (by positivity)
  have h2 : 2 * (k_slit x / x ^ 2) < 0 := mul_neg_of_pos_of_neg (by norm_num) hkx
  have h3 : 6 * (Real.sin x * Real.cos x / x) * (k_slit x / x ^ 2) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) hkx
  linarith

private lemma hasDerivAt_H_slit {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) :
    HasDerivAt H_slit
      ((θ ^ 3 * Real.sin θ / (Real.cos θ * (3 * Real.sin θ * Real.cos θ + θ) ^ 2)) * q_slit θ)
      θ := by
  have hθ_wide : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hs : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ_wide
  have hθ0 : 0 < θ := hθ.1
  have hden_pos : 0 < 3 * Real.sin θ * Real.cos θ + θ := by positivity
  have h_t2 : HasDerivAt (fun x : ℝ => 2 * x ^ 2) (2 * (2 * θ * 1)) θ :=
    (hasDerivAt_sq_fun (hasDerivAt_id' θ)).const_mul 2
  have h_s2 : HasDerivAt (fun x : ℝ => (Real.sin x) ^ 2) (2 * Real.sin θ * (Real.cos θ * 1)) θ :=
    hasDerivAt_sq_fun (hasDerivAt_id' θ).sin
  have h_num := h_t2.fun_mul h_s2
  have h_sc :
      HasDerivAt (fun x : ℝ => 3 * Real.sin x * Real.cos x)
        ((3 * (Real.cos θ * 1)) * Real.cos θ + (3 * Real.sin θ) * (-Real.sin θ * 1)) θ :=
    ((hasDerivAt_id' θ).sin.const_mul 3).fun_mul (hasDerivAt_id' θ).cos
  have h_den := h_sc.fun_add (hasDerivAt_id' θ)
  have h0 := (h_num.fun_div h_den hden_pos.ne').fun_sub (hasDerivAt_I1_slit hθ_wide)
  have hd :
      ((((2 * (2 * θ * 1)) * (Real.sin θ) ^ 2 +
            (2 * θ ^ 2) * (2 * Real.sin θ * (Real.cos θ * 1))) *
            (3 * Real.sin θ * Real.cos θ + θ) -
          (2 * θ ^ 2 * (Real.sin θ) ^ 2) *
            (((3 * (Real.cos θ * 1)) * Real.cos θ + (3 * Real.sin θ) * (-Real.sin θ * 1)) + 1)) /
          (3 * Real.sin θ * Real.cos θ + θ) ^ 2 -
        θ * Real.tan θ) =
      (θ ^ 3 * Real.sin θ / (Real.cos θ * (3 * Real.sin θ * Real.cos θ + θ) ^ 2)) * q_slit θ := by
    have hsc : (Real.sin θ) ^ 2 + (Real.cos θ) ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    dsimp only [q_slit]
    rw [Real.tan_eq_sin_div_cos]
    have hpoly :
        ((((2 * (2 * θ * 1)) * (Real.sin θ) ^ 2 +
              (2 * θ ^ 2) * (2 * Real.sin θ * (Real.cos θ * 1))) *
              (3 * Real.sin θ * Real.cos θ + θ) -
            (2 * θ ^ 2 * (Real.sin θ) ^ 2) *
              (((3 * (Real.cos θ * 1)) * Real.cos θ + (3 * Real.sin θ) * (-Real.sin θ * 1)) + 1)) /
            (3 * Real.sin θ * Real.cos θ + θ) ^ 2 -
          θ * (Real.sin θ / Real.cos θ)) -
        (θ ^ 3 * Real.sin θ / (Real.cos θ * (3 * Real.sin θ * Real.cos θ + θ) ^ 2)) *
          (4 * (Real.cos θ) ^ 2 - 1 + 2 * (Real.sin θ * Real.cos θ / θ) +
            3 * (Real.sin θ * Real.cos θ / θ) ^ 2) =
        (6 * (Real.sin θ) ^ 2 * θ ^ 2 / (3 * Real.sin θ * Real.cos θ + θ) ^ 2) *
          ((Real.sin θ) ^ 2 + (Real.cos θ) ^ 2 - 1) := by
      field_simp [hθ0.ne', hc.ne', hden_pos.ne']
      ring
    rw [hsc, sub_self, mul_zero] at hpoly
    linarith
  change HasDerivAt
    (fun x : ℝ => 2 * x ^ 2 * (Real.sin x) ^ 2 / (3 * Real.sin x * Real.cos x + x) - I1_slit x) _ θ
  rw [← hd]
  exact h0

private lemma H_slit_first_term_le {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) (Real.pi / 2)) :
    2 * x ^ 2 * (Real.sin x) ^ 2 / (3 * Real.sin x * Real.cos x + x) ≤ 2 * x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · simp
  · have hs : 0 < Real.sin x :=
      Real.sin_pos_of_mem_Ioo ⟨hx_pos, by linarith [hx.2, Real.pi_pos]⟩
    have hc : 0 < Real.cos x :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hx_pos, Real.pi_pos], hx.2⟩
    have hden : 0 < 3 * Real.sin x * Real.cos x + x := by positivity
    rw [div_le_iff₀ hden]
    have h1 : 2 * x ^ 2 * (Real.sin x) ^ 2 ≤ 2 * x ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left (Real.sin_sq_le_one x) (by positivity)
    have h2 : 0 ≤ 6 * x * Real.sin x * Real.cos x := by positivity
    have h3 : (2 * x) * (3 * Real.sin x * Real.cos x + x) =
        6 * x * Real.sin x * Real.cos x + 2 * x ^ 2 := by ring
    linarith

private lemma continuousOn_H_slit :
    ContinuousOn H_slit (Set.Ico (0 : ℝ) (Real.pi / 2)) := by
  intro θ hθ
  rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
  · have hA_cont :
        ContinuousWithinAt
          (fun x : ℝ => 2 * x ^ 2 * (Real.sin x) ^ 2 / (3 * Real.sin x * Real.cos x + x))
          (Set.Ico (0 : ℝ) (Real.pi / 2)) 0 := by
      have hA0 :
          (2 * (0 : ℝ) ^ 2 * (Real.sin 0) ^ 2 / (3 * Real.sin 0 * Real.cos 0 + 0)) = 0 := by simp
      rw [ContinuousWithinAt, hA0]
      have h_two :
          Tendsto (fun x : ℝ => 2 * x) (nhdsWithin 0 (Set.Ico (0 : ℝ) (Real.pi / 2))) (nhds 0) := by
        have hc : ContinuousAt (fun x : ℝ => 2 * x) 0 := continuousAt_const.mul continuousAt_id
        have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ico (0 : ℝ) (Real.pi / 2)))
        have hv : (2 : ℝ) * 0 = 0 := by norm_num
        rwa [hv] at ht
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_two ?_ ?_
      · refine eventually_nhdsWithin_of_forall fun x hx => ?_
        rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
        · simp
        · have hs : 0 < Real.sin x :=
            Real.sin_pos_of_mem_Ioo ⟨hx_pos, by linarith [hx.2, Real.pi_pos]⟩
          have hc : 0 < Real.cos x :=
            Real.cos_pos_of_mem_Ioo ⟨by linarith [hx_pos, Real.pi_pos], hx.2⟩
          positivity
      · exact eventually_nhdsWithin_of_forall fun x hx => H_slit_first_term_le hx
    have hI_cont : ContinuousWithinAt I1_slit (Set.Ico (0 : ℝ) (Real.pi / 2)) 0 :=
      (hasDerivAt_I1_slit ⟨by linarith [Real.pi_pos], by positivity⟩).continuousAt.continuousWithinAt
    exact hA_cont.sub hI_cont
  · exact (hasDerivAt_H_slit ⟨hθ_pos, hθ.2⟩).continuousAt.continuousWithinAt

private lemma hasDerivAt_F_slit {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) :
    HasDerivAt F_slit
      ((3 * I1_slit θ * (3 * Real.sin θ * Real.cos θ + θ) / (θ ^ 4 * (Real.sin θ) ^ 2)) *
        H_slit θ)
      θ := by
  have hθ_wide : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hs : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ_wide
  have htan : 0 < Real.tan θ := tan_pos_of_mem_Ioo hθ
  have hθ0 : 0 < θ := hθ.1
  have hden_pos : 0 < 3 * Real.sin θ * Real.cos θ + θ := by positivity
  have h_num :
      HasDerivAt (fun x : ℝ => 3 * (I1_slit x) ^ 2) (3 * (2 * I1_slit θ * (θ * Real.tan θ))) θ :=
    (hasDerivAt_sq_fun (hasDerivAt_I1_slit hθ_wide)).const_mul 3
  have h_den :
      HasDerivAt (fun x : ℝ => x ^ 3 * Real.tan x)
        ((3 * θ ^ 2 * 1) * Real.tan θ + θ ^ 3 * (1 / (Real.cos θ) ^ 2)) θ :=
    (hasDerivAt_cube_fun (hasDerivAt_id' θ)).fun_mul (Real.hasDerivAt_tan hc.ne')
  have hden_ne : θ ^ 3 * Real.tan θ ≠ 0 := by positivity
  have h0 := h_num.fun_div h_den hden_ne
  have hd :
      ((3 * (2 * I1_slit θ * (θ * Real.tan θ))) * (θ ^ 3 * Real.tan θ) -
          (3 * (I1_slit θ) ^ 2) *
            ((3 * θ ^ 2 * 1) * Real.tan θ + θ ^ 3 * (1 / (Real.cos θ) ^ 2))) /
          (θ ^ 3 * Real.tan θ) ^ 2 =
        (3 * I1_slit θ * (3 * Real.sin θ * Real.cos θ + θ) / (θ ^ 4 * (Real.sin θ) ^ 2)) *
          H_slit θ := by
    dsimp only [H_slit]
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hθ0.ne', hs.ne', hc.ne', hden_pos.ne']
  change HasDerivAt (fun x : ℝ => 3 * (I1_slit x) ^ 2 / (x ^ 3 * Real.tan x)) _ θ
  rw [← hd]
  exact h0

private lemma existsUnique_F_slit_max :
    ∃! θ_star : ℝ, θ_star ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) ∧
      (∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), F_slit θ ≤ F_slit θ_star) ∧
      StrictMonoOn F_slit (Set.Ioc 0 θ_star) ∧
      StrictAntiOn F_slit (Set.Ico θ_star (Real.pi / 2)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hq_pi4_pos : 0 < q_slit (Real.pi / 4) := by
    have hcos4_sq : (Real.cos (Real.pi / 4)) ^ 2 = 1 / 2 := by
      rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hs4 : 0 < Real.sin (Real.pi / 4) :=
      Real.sin_pos_of_mem_Ioo ⟨by positivity, by linarith⟩
    have hc4 : 0 < Real.cos (Real.pi / 4) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have ht4 : 0 < Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) / (Real.pi / 4) := by positivity
    dsimp only [q_slit]
    rw [hcos4_sq]
    have hextra :
        0 <
          2 * (Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) / (Real.pi / 4)) +
            3 * (Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) / (Real.pi / 4)) ^ 2 := by
      positivity
    linarith
  have hq_pi2_neg : q_slit (Real.pi / 2) < 0 := by
    dsimp only [q_slit]
    rw [Real.cos_pi_div_two]
    norm_num
  have h_ivt_q :=
    intermediate_value_Ioo' (by linarith : Real.pi / 4 ≤ Real.pi / 2)
      (fun x hx =>
        (hasDerivAt_q_slit (by linarith [hx.1] : x ≠ 0)).continuousAt.continuousWithinAt)
      ⟨hq_pi2_neg, hq_pi4_pos⟩
  rcases h_ivt_q with ⟨θ₁, hθ₁_mem, hqθ₁⟩
  have hθ₁_Ioo : θ₁ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := ⟨by linarith [hθ₁_mem.1], hθ₁_mem.2⟩
  have hq_pos : ∀ θ ∈ Set.Ioo 0 θ₁, 0 < q_slit θ := by
    intro θ hθ
    have hlt :=
      q_slit_strictAnti ⟨hθ.1, by linarith [hθ.2, hθ₁_Ioo.2]⟩ ⟨hθ₁_Ioo.1, hθ₁_Ioo.2.le⟩ hθ.2
    linarith
  have hq_neg : ∀ θ ∈ Set.Ioo θ₁ (Real.pi / 2), q_slit θ < 0 := by
    intro θ hθ
    have hlt :=
      q_slit_strictAnti ⟨hθ₁_Ioo.1, hθ₁_Ioo.2.le⟩ ⟨by linarith [hθ.1, hθ₁_Ioo.1], hθ.2.le⟩ hθ.1
    linarith
  have hH_mono : StrictMonoOn H_slit (Set.Icc 0 θ₁) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 θ₁)
      (continuousOn_H_slit.mono (fun x hx => ⟨hx.1, by linarith [hx.2, hθ₁_Ioo.2]⟩)) ?_
    intro x hx
    rw [interior_Icc] at hx
    have hx_Ioo : x ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := ⟨hx.1, by linarith [hx.2, hθ₁_Ioo.2]⟩
    rw [(hasDerivAt_H_slit hx_Ioo).deriv]
    have hs : 0 < Real.sin x := Real.sin_pos_of_mem_Ioo ⟨hx.1, by linarith [hx_Ioo.2]⟩
    have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], hx_Ioo.2⟩
    have hq : 0 < q_slit x := hq_pos x hx
    have hx0 : 0 < x := hx.1
    positivity
  have hH_anti : StrictAntiOn H_slit (Set.Ico θ₁ (Real.pi / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico θ₁ (Real.pi / 2))
      (continuousOn_H_slit.mono (fun x hx => ⟨by linarith [hx.1, hθ₁_Ioo.1], hx.2⟩)) ?_
    intro x hx
    rw [interior_Ico] at hx
    have hx_Ioo : x ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := ⟨by linarith [hx.1, hθ₁_Ioo.1], hx.2⟩
    rw [(hasDerivAt_H_slit hx_Ioo).deriv]
    have hs : 0 < Real.sin x := Real.sin_pos_of_mem_Ioo ⟨hx_Ioo.1, by linarith [hx.2]⟩
    have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx_Ioo.1], hx.2⟩
    have hq : q_slit x < 0 := hq_neg x hx
    have hx0 : 0 < x := hx_Ioo.1
    exact mul_neg_of_pos_of_neg (by positivity) hq
  have hH0 : H_slit 0 = 0 := by simp [H_slit, I1_slit]
  have hHθ₁_pos : 0 < H_slit θ₁ := by
    have hlt := hH_mono ⟨le_rfl, hθ₁_Ioo.1.le⟩ ⟨hθ₁_Ioo.1.le, le_rfl⟩ hθ₁_Ioo.1
    linarith
  have hcθ₁ : 0 < Real.cos θ₁ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ₁_Ioo.1], hθ₁_Ioo.2⟩
  have hc4 : 0 < Real.cos (Real.pi / 4) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  let c₂ : ℝ := (1 / 2) * min (Real.cos θ₁) (Real.cos (Real.pi / 4) * Real.exp (-5))
  have hc₂_pos : 0 < c₂ :=
    mul_pos (by norm_num) (lt_min hcθ₁ (mul_pos hc4 (Real.exp_pos (-5))))
  have hc₂_lt : c₂ < Real.cos θ₁ := by
    have hle : min (Real.cos θ₁) (Real.cos (Real.pi / 4) * Real.exp (-5)) ≤ Real.cos θ₁ :=
      min_le_left _ _
    dsimp only [c₂]
    linarith
  have hc₂_exp : c₂ ≤ Real.cos (Real.pi / 4) * Real.exp (-5) := by
    have hle :
        min (Real.cos θ₁) (Real.cos (Real.pi / 4) * Real.exp (-5)) ≤
          Real.cos (Real.pi / 4) * Real.exp (-5) := min_le_right _ _
    have hnn : 0 ≤ Real.cos (Real.pi / 4) * Real.exp (-5) := by positivity
    dsimp only [c₂]
    linarith
  have h_ivt_cos :=
    intermediate_value_Ioo' hθ₁_Ioo.2.le Real.continuous_cos.continuousOn
      ⟨by rw [Real.cos_pi_div_two]; exact hc₂_pos, hc₂_lt⟩
  rcases h_ivt_cos with ⟨θ₂, hθ₂_mem, hcosθ₂⟩
  have hHθ₂_neg : H_slit θ₂ < 0 := by
    have hpi4_lt_θ₂ : Real.pi / 4 < θ₂ := by linarith [hθ₁_mem.1, hθ₂_mem.1]
    have hlog_le : Real.log (Real.cos θ₂) ≤ Real.log (Real.cos (Real.pi / 4)) - 5 := by
      have hcθ₂_pos : 0 < Real.cos θ₂ := by rw [hcosθ₂]; exact hc₂_pos
      have hcθ₂_exp : Real.cos θ₂ ≤ Real.cos (Real.pi / 4) * Real.exp (-5) := by
        rw [hcosθ₂]; exact hc₂_exp
      have hl := Real.log_le_log hcθ₂_pos hcθ₂_exp
      rw [Real.log_mul hc4.ne' (Real.exp_pos (-5)).ne', Real.log_exp] at hl
      linarith
    have hint1 :
        IntervalIntegrable (fun x : ℝ => x * Real.tan x) volume 0 (Real.pi / 4) :=
      intervalIntegrable_mul_tan ⟨by linarith, by linarith⟩
    have hint2 :
        IntervalIntegrable (fun x : ℝ => x * Real.tan x) volume (Real.pi / 4) θ₂ :=
      (continuousOn_mul_tan.mono (fun x hx =>
        ⟨by linarith [hx.1], by linarith [hx.2, hθ₂_mem.2]⟩)).intervalIntegrable_of_Icc
        hpi4_lt_θ₂.le
    have hcont_tan2 : ContinuousOn Real.tan (Set.Icc (Real.pi / 4) θ₂) := by
      intro x hx
      have hc : 0 < Real.cos x :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2, hθ₂_mem.2]⟩
      exact (Real.continuousAt_tan.mpr hc.ne').continuousWithinAt
    have hsplit :
        I1_slit θ₂ =
          (∫ x in (0 : ℝ)..(Real.pi / 4), x * Real.tan x) +
            ∫ x in (Real.pi / 4)..θ₂, x * Real.tan x := by
      dsimp only [I1_slit]
      exact (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
    have hnn1 : 0 ≤ ∫ x in (0 : ℝ)..(Real.pi / 4), x * Real.tan x := by
      refine intervalIntegral.integral_nonneg (by positivity) fun x hx => ?_
      have ht : 0 ≤ Real.tan x := tan_nonneg_of_mem_Ico ⟨hx.1, by linarith [hx.2]⟩
      exact mul_nonneg hx.1 ht
    have hge2 :
        (Real.pi / 4) * 5 ≤ ∫ x in (Real.pi / 4)..θ₂, x * Real.tan x := by
      have hm :
          ∫ x in (Real.pi / 4)..θ₂, (Real.pi / 4) * Real.tan x ≤
            ∫ x in (Real.pi / 4)..θ₂, x * Real.tan x := by
        refine intervalIntegral.integral_mono_on hpi4_lt_θ₂.le
          ((continuousOn_const.mul hcont_tan2).intervalIntegrable_of_Icc hpi4_lt_θ₂.le) hint2 ?_
        intro x hx
        have ht : 0 ≤ Real.tan x :=
          tan_nonneg_of_mem_Ico ⟨by linarith [hx.1], by linarith [hx.2, hθ₂_mem.2]⟩
        exact mul_le_mul_of_nonneg_right hx.1 ht
      rw [intervalIntegral.integral_const_mul,
        integral_tan_eq (by linarith) hpi4_lt_θ₂.le hθ₂_mem.2] at hm
      have hdiff_ge : 5 ≤ Real.log (Real.cos (Real.pi / 4)) - Real.log (Real.cos θ₂) := by
        linarith
      have hmul_ge :
          (Real.pi / 4) * 5 ≤
            (Real.pi / 4) * (Real.log (Real.cos (Real.pi / 4)) - Real.log (Real.cos θ₂)) :=
        mul_le_mul_of_nonneg_left hdiff_ge (by positivity)
      linarith
    have hA_le :
        2 * θ₂ ^ 2 * (Real.sin θ₂) ^ 2 / (3 * Real.sin θ₂ * Real.cos θ₂ + θ₂) ≤ 2 * θ₂ :=
      H_slit_first_term_le ⟨by linarith [hpi4_lt_θ₂], hθ₂_mem.2⟩
    dsimp only [H_slit]
    linarith [hθ₂_mem.2]
  have h_ivt_H :=
    intermediate_value_Ioo' hθ₂_mem.1.le
      (continuousOn_H_slit.mono (fun x hx =>
        ⟨by linarith [hx.1, hθ₁_Ioo.1], by linarith [hx.2, hθ₂_mem.2]⟩))
      ⟨hHθ₂_neg, hHθ₁_pos⟩
  rcases h_ivt_H with ⟨θ_star, hθs_mem, hHθs⟩
  have hθs_Ioo : θ_star ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) :=
    ⟨by linarith [hθs_mem.1, hθ₁_Ioo.1], by linarith [hθs_mem.2, hθ₂_mem.2]⟩
  have hH_pos_left : ∀ θ ∈ Set.Ioo 0 θ_star, 0 < H_slit θ := by
    intro θ hθ
    rcases le_or_gt θ θ₁ with hle1 | hgt1
    · have hlt := hH_mono ⟨le_rfl, hθ₁_Ioo.1.le⟩ ⟨hθ.1.le, hle1⟩ hθ.1
      linarith
    · have hlt :=
        hH_anti ⟨hgt1.le, by linarith [hθ.2, hθs_Ioo.2]⟩ ⟨hθs_mem.1.le, hθs_Ioo.2⟩ hθ.2
      linarith
  have hH_neg_right : ∀ θ ∈ Set.Ioo θ_star (Real.pi / 2), H_slit θ < 0 := by
    intro θ hθ
    have hlt :=
      hH_anti ⟨hθs_mem.1.le, hθs_Ioo.2⟩ ⟨by linarith [hθ.1, hθs_mem.1], hθ.2⟩ hθ.1
    linarith
  have hF_mono : StrictMonoOn F_slit (Set.Ioc 0 θ_star) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 θ_star)
      (fun x hx =>
        (hasDerivAt_F_slit ⟨hx.1, by linarith [hx.2, hθs_Ioo.2]⟩).continuousAt.continuousWithinAt)
      ?_
    intro x hx
    rw [interior_Ioc] at hx
    have hx_Ioo : x ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := ⟨hx.1, by linarith [hx.2, hθs_Ioo.2]⟩
    rw [(hasDerivAt_F_slit hx_Ioo).deriv]
    have hI : 0 < I1_slit x := I1_slit_pos hx_Ioo
    have hs : 0 < Real.sin x := Real.sin_pos_of_mem_Ioo ⟨hx.1, by linarith [hx_Ioo.2]⟩
    have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], hx_Ioo.2⟩
    have hH : 0 < H_slit x := hH_pos_left x hx
    have hx0 : 0 < x := hx.1
    positivity
  have hF_anti : StrictAntiOn F_slit (Set.Ico θ_star (Real.pi / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico θ_star (Real.pi / 2))
      (fun x hx =>
        (hasDerivAt_F_slit ⟨by linarith [hx.1, hθs_Ioo.1], hx.2⟩).continuousAt.continuousWithinAt)
      ?_
    intro x hx
    rw [interior_Ico] at hx
    have hx_Ioo : x ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := ⟨by linarith [hx.1, hθs_Ioo.1], hx.2⟩
    rw [(hasDerivAt_F_slit hx_Ioo).deriv]
    have hI : 0 < I1_slit x := I1_slit_pos hx_Ioo
    have hs : 0 < Real.sin x := Real.sin_pos_of_mem_Ioo ⟨hx_Ioo.1, by linarith [hx.2]⟩
    have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx_Ioo.1], hx.2⟩
    have hH : H_slit x < 0 := hH_neg_right x hx
    have hx0 : 0 < x := hx_Ioo.1
    exact mul_neg_of_pos_of_neg (by positivity) hH
  have hF_max : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), F_slit θ ≤ F_slit θ_star := by
    intro θ hθ
    rcases lt_trichotomy θ θ_star with hlt | rfl | hgt
    · exact (hF_mono ⟨hθ.1, hlt.le⟩ ⟨hθs_Ioo.1, le_rfl⟩ hlt).le
    · exact le_rfl
    · exact (hF_anti ⟨le_rfl, hθs_Ioo.2⟩ ⟨hgt.le, hθ.2⟩ hgt).le
  refine ⟨θ_star, ⟨hθs_Ioo, hF_max, hF_mono, hF_anti⟩, ?_⟩
  rintro y ⟨hy_Ioo, hy_max, _, _⟩
  have hle : F_slit θ_star ≤ F_slit y := hy_max θ_star hθs_Ioo
  rcases lt_trichotomy y θ_star with hlt | rfl | hgt
  · have hstrict := hF_mono ⟨hy_Ioo.1, hlt.le⟩ ⟨hθs_Ioo.1, le_rfl⟩ hlt
    linarith
  · rfl
  · have hstrict := hF_anti ⟨le_rfl, hθs_Ioo.2⟩ ⟨hgt.le, hy_Ioo.2⟩ hgt
    linarith

/-! ### Conjunct 3: Slit Spectral Upper Bound `≤ 8` and Sharpness -/

private lemma continuous_slit_arg (h θ : ℝ) : Continuous (fun y : ℝ => θ * y / h) :=
  (continuous_id'.const_mul θ).div_const h

private lemma hasDerivAt_slit_arg (h θ x : ℝ) (hh : 0 < h) :
    HasDerivAt (fun y : ℝ => θ * y / h) (θ / h) x := by
  have h0 := ((hasDerivAt_id' x).const_mul θ).fun_div (hasDerivAt_const x h) hh.ne'
  have hd : ((θ * 1) * h - (θ * x) * 0) / h ^ 2 = θ / h := by
    field_simp [hh.ne']
    ring
  rw [← hd]
  exact h0

private lemma cos_pos_on_slit {h θ x : ℝ} (hh : 0 < h) (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2))
    (hx : x ∈ Set.Icc (-h) h) : 0 < Real.cos (θ * x / h) := by
  have h1 : -(Real.pi / 2) < θ * x / h := by
    rw [lt_div_iff₀ hh]
    have hm1 : -θ * h ≤ θ * x := by
      have hm := mul_le_mul_of_nonneg_left hx.1 hθ.1.le
      linarith
    have hm2 : -(Real.pi / 2) * h < -θ * h :=
      mul_lt_mul_of_pos_right (by linarith [hθ.2]) hh
    linarith
  have h2 : θ * x / h < Real.pi / 2 := by
    rw [div_lt_iff₀ hh]
    have hm1 : θ * x ≤ θ * h := mul_le_mul_of_nonneg_left hx.2 hθ.1.le
    have hm2 : θ * h < (Real.pi / 2) * h := mul_lt_mul_of_pos_right hθ.2 hh
    linarith
  exact Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩

private lemma slit_rayleigh_upper (h : ℝ) (hh : 0 < h) :
    ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), ∀ u : ℝ → ℝ,
      ContDiff ℝ 1 u → u (-h) = 0 → u h = 0 →
      ∫ x in (-h)..h, slitPBDensity h θ x * (u x) ^ 2 ≤ 8 * ∫ x in (-h)..h, (deriv u x) ^ 2 := by
  intro θ hθ u hu hu_neg hu_pos
  have hu_diff : Differentiable ℝ u := hu.differentiable_one
  have hcont_u : Continuous u := hu_diff.continuous
  have hcont_du : Continuous (deriv u) := hu.continuous_deriv_one
  let φ : ℝ → ℝ := fun x => -(θ / (2 * h)) * Real.tan (θ * x / h)
  let dφ : ℝ → ℝ := fun x => -(θ ^ 2 / (2 * h ^ 2 * (Real.cos (θ * x / h)) ^ 2))
  let Φ : ℝ → ℝ := fun x => (u x) ^ 2 * φ x
  let dΦ : ℝ → ℝ := fun x => 2 * u x * deriv u x * φ x + (u x) ^ 2 * dφ x
  have h_phi : ∀ x ∈ Set.Icc (-h) h, HasDerivAt φ (dφ x) x := by
    intro x hx
    have hc : 0 < Real.cos (θ * x / h) := cos_pos_on_slit hh hθ hx
    have h_tan :
        HasDerivAt (fun y : ℝ => Real.tan (θ * y / h))
          ((1 / (Real.cos (θ * x / h)) ^ 2) * (θ / h)) x := by
      have harg := hasDerivAt_slit_arg h θ x hh
      have h0 := harg.sin.fun_div harg.cos hc.ne'
      have hd :
          ((Real.cos (θ * x / h) * (θ / h)) * Real.cos (θ * x / h) -
              Real.sin (θ * x / h) * (-Real.sin (θ * x / h) * (θ / h))) /
              (Real.cos (θ * x / h)) ^ 2 =
            (1 / (Real.cos (θ * x / h)) ^ 2) * (θ / h) := by
        have hsc : (Real.sin (θ * x / h)) ^ 2 + (Real.cos (θ * x / h)) ^ 2 = 1 :=
          Real.sin_sq_add_cos_sq (θ * x / h)
        have hnum :
            (Real.cos (θ * x / h) * (θ / h)) * Real.cos (θ * x / h) -
                Real.sin (θ * x / h) * (-Real.sin (θ * x / h) * (θ / h)) =
              ((Real.sin (θ * x / h)) ^ 2 + (Real.cos (θ * x / h)) ^ 2) * (θ / h) := by
          ring
        rw [hnum, hsc]
        ring
      have hfun : (fun y : ℝ => Real.tan (θ * y / h)) =
          (fun y : ℝ => Real.sin (θ * y / h) / Real.cos (θ * y / h)) := by
        ext y
        exact Real.tan_eq_sin_div_cos (θ * y / h)
      rw [hfun, ← hd]
      exact h0
    have h0 := h_tan.const_mul (-(θ / (2 * h)))
    have hd :
        -(θ / (2 * h)) * ((1 / (Real.cos (θ * x / h)) ^ 2) * (θ / h)) = dφ x := by
      dsimp only [dφ]
      field_simp [hh.ne', hc.ne']
    change HasDerivAt (fun y : ℝ => -(θ / (2 * h)) * Real.tan (θ * y / h)) (dφ x) x
    rw [← hd]
    exact h0
  have h_Phi : ∀ x ∈ Set.Icc (-h) h, HasDerivAt Φ (dΦ x) x := by
    intro x hx
    have h0 := (hasDerivAt_sq_fun (hu_diff x).hasDerivAt).fun_mul (h_phi x hx)
    have hd : (2 * u x * deriv u x) * φ x + (u x) ^ 2 * dφ x = dΦ x := rfl
    change HasDerivAt (fun y : ℝ => (u y) ^ 2 * φ y) (dΦ x) x
    rw [← hd]
    exact h0
  have hcont_cos : Continuous (fun x : ℝ => Real.cos (θ * x / h)) :=
    Real.continuous_cos.comp' (continuous_slit_arg h θ)
  have hcont_phi : ContinuousOn φ (Set.Icc (-h) h) :=
    fun x hx => (h_phi x hx).continuousAt.continuousWithinAt
  have hcont_dphi : ContinuousOn dφ (Set.Icc (-h) h) := by
    refine ContinuousOn.neg ?_
    refine continuousOn_const.div
      (continuousOn_const.mul (hcont_cos.pow 2).continuousOn) ?_
    intro x hx
    have hc : 0 < Real.cos (θ * x / h) := cos_pos_on_slit hh hθ hx
    positivity
  have hcont_dPhi : ContinuousOn dΦ (Set.Icc (-h) h) :=
    (((continuousOn_const.mul hcont_u.continuousOn).mul hcont_du.continuousOn).mul hcont_phi).add
      ((hcont_u.pow 2).continuousOn.mul hcont_dphi)
  have hcont_du2 : ContinuousOn (fun x : ℝ => (deriv u x) ^ 2) (Set.Icc (-h) h) :=
    (hcont_du.pow 2).continuousOn
  have hcont_Wu2 :
      ContinuousOn (fun x : ℝ => slitPBDensity h θ x * (u x) ^ 2) (Set.Icc (-h) h) := by
    have hcont_W : ContinuousOn (fun x : ℝ => slitPBDensity h θ x) (Set.Icc (-h) h) :=
      (continuousOn_const : ContinuousOn (fun _ : ℝ => 2 * θ ^ 2) (Set.Icc (-h) h)).div₀
        ((hcont_cos.fun_pow 2).continuousOn.const_mul (h ^ 2))
        (fun x hx =>
          mul_ne_zero (pow_ne_zero 2 hh.ne') (pow_ne_zero 2 (cos_pos_on_slit hh hθ hx).ne'))
    exact hcont_W.fun_mul (hcont_u.fun_pow 2).continuousOn
  have hnh_le : -h ≤ h := by linarith
  have hint_dPhi : IntervalIntegrable dΦ volume (-h) h :=
    hcont_dPhi.intervalIntegrable_of_Icc hnh_le
  have hint_8dPhi : IntervalIntegrable (fun x : ℝ => 8 * dΦ x) volume (-h) h :=
    (continuousOn_const.mul hcont_dPhi).intervalIntegrable_of_Icc hnh_le
  have hint_du2 : IntervalIntegrable (fun x : ℝ => (deriv u x) ^ 2) volume (-h) h :=
    hcont_du2.intervalIntegrable_of_Icc hnh_le
  have hint_8du2 : IntervalIntegrable (fun x : ℝ => 8 * (deriv u x) ^ 2) volume (-h) h :=
    (continuousOn_const.mul hcont_du2).intervalIntegrable_of_Icc hnh_le
  have hint_Wu2 :
      IntervalIntegrable (fun x : ℝ => slitPBDensity h θ x * (u x) ^ 2) volume (-h) h :=
    hcont_Wu2.intervalIntegrable_of_Icc hnh_le
  have hint_dPhi_zero : ∫ x in (-h)..h, dΦ x = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Φ)]
    · simp [Φ, hu_pos, hu_neg]
    · rw [Set.uIcc_of_le hnh_le]
      exact h_Phi
    · exact hint_dPhi
  have hid :
      ∀ x ∈ Set.Icc (-h) h,
        8 * (deriv u x) ^ 2 - slitPBDensity h θ x * (u x) ^ 2 - 8 * dΦ x =
          8 * (deriv u x - u x * φ x) ^ 2 + (2 * θ ^ 2 / h ^ 2) * (u x) ^ 2 := by
    intro x hx
    have hc : Real.cos (θ * x / h) ≠ 0 := (cos_pos_on_slit hh hθ hx).ne'
    have hsc : (Real.sin (θ * x / h)) ^ 2 + (Real.cos (θ * x / h)) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq (θ * x / h)
    dsimp only [slitPBDensity, dΦ, φ, dφ]
    rw [Real.tan_eq_sin_div_cos]
    have hpoly :
        (8 * (deriv u x) ^ 2 -
            2 * θ ^ 2 / (h ^ 2 * (Real.cos (θ * x / h)) ^ 2) * (u x) ^ 2 -
            8 *
              (2 * u x * deriv u x *
                  (-(θ / (2 * h)) * (Real.sin (θ * x / h) / Real.cos (θ * x / h))) +
                (u x) ^ 2 * -(θ ^ 2 / (2 * h ^ 2 * (Real.cos (θ * x / h)) ^ 2)))) -
          (8 *
              (deriv u x -
                u x * (-(θ / (2 * h)) * (Real.sin (θ * x / h) / Real.cos (θ * x / h)))) ^ 2 +
            (2 * θ ^ 2 / h ^ 2) * (u x) ^ 2) =
        -(2 * θ ^ 2 * (u x) ^ 2 / (h ^ 2 * (Real.cos (θ * x / h)) ^ 2)) *
          ((Real.sin (θ * x / h)) ^ 2 + (Real.cos (θ * x / h)) ^ 2 - 1) := by
      field_simp [hh.ne', hc]
      ring
    rw [hsc, sub_self, mul_zero] at hpoly
    linarith
  have h_nn :
      0 ≤
        ∫ x in (-h)..h,
          (8 * (deriv u x) ^ 2 - slitPBDensity h θ x * (u x) ^ 2 - 8 * dΦ x) := by
    refine intervalIntegral.integral_nonneg hnh_le fun x hx => ?_
    rw [hid x hx]
    positivity
  have h_sub1 :
      IntervalIntegrable
        (fun x : ℝ => 8 * (deriv u x) ^ 2 - slitPBDensity h θ x * (u x) ^ 2) volume (-h) h :=
    ((continuousOn_const.mul hcont_du2).sub hcont_Wu2).intervalIntegrable_of_Icc hnh_le
  rw [intervalIntegral.integral_sub h_sub1 hint_8dPhi,
    intervalIntegral.integral_sub hint_8du2 hint_Wu2,
    intervalIntegral.integral_const_mul 8 (fun x => (deriv u x) ^ 2),
    intervalIntegral.integral_const_mul 8 dΦ, hint_dPhi_zero] at h_nn
  linarith

private lemma slit_rayleigh_sharp (h : ℝ) (hh : 0 < h) :
    ∀ η : ℝ, η < 8 →
      ∃ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), ∃ u : ℝ → ℝ,
        ContDiff ℝ 1 u ∧ u (-h) = 0 ∧ u h = 0 ∧
        0 < ∫ x in (-h)..h, (deriv u x) ^ 2 ∧
        η * ∫ x in (-h)..h, (deriv u x) ^ 2 <
          ∫ x in (-h)..h, slitPBDensity h θ x * (u x) ^ 2 := by
  intro η hη
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_lt4 : Real.pi < 4 := Real.pi_lt_four
  have hsqrt2_gt1 : 1 < √2 := by
    by_contra hle
    push Not at hle
    have h1 : √2 * √2 ≤ 1 * 1 := mul_le_mul hle hle (Real.sqrt_nonneg 2) zero_le_one
    have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [sq] at h2
    linarith
  let η' : ℝ := max η 0
  have hη_le : η ≤ η' := le_max_left η 0
  have hη'_nn : 0 ≤ η' := le_max_right η 0
  have hη'_lt : η' < 8 := max_lt hη (by norm_num)
  have h8_sub : 0 < 8 - η' := by linarith
  let M : ℝ := 768 / (8 - η') + 1
  let c_t : ℝ := min (1 / 2 : ℝ) (Real.exp (-M))
  have hc_t_pos : 0 < c_t := lt_min (by norm_num) (Real.exp_pos (-M))
  have hc_t_half : c_t ≤ 1 / 2 := min_le_left _ _
  have hc_t_exp : c_t ≤ Real.exp (-M) := min_le_right _ _
  have hc_t_lt_cos4 : c_t < Real.cos (Real.pi / 4) := by
    rw [Real.cos_pi_div_four]
    linarith
  have h_ivt_θ :=
    intermediate_value_Ioo' (by linarith : Real.pi / 4 ≤ Real.pi / 2)
      Real.continuous_cos.continuousOn
      ⟨by rw [Real.cos_pi_div_two]; exact hc_t_pos, hc_t_lt_cos4⟩
  rcases h_ivt_θ with ⟨θ, hθ_mem, hcosθ⟩
  have hθ_Ioo : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := ⟨by linarith [hθ_mem.1], hθ_mem.2⟩
  have hθ0 : 0 < θ := hθ_Ioo.1
  let c : ℝ := Real.cos θ
  have hc_pos : 0 < c := by
    dsimp only [c]
    rw [hcosθ]
    exact hc_t_pos
  have hc_half : c ≤ 1 / 2 := by
    dsimp only [c]
    rw [hcosθ]
    exact hc_t_half
  have hlogc_le : Real.log c ≤ -M := by
    have hc_exp : c ≤ Real.exp (-M) := by
      dsimp only [c]
      rw [hcosθ]
      exact hc_t_exp
    have hl := Real.log_le_log hc_pos hc_exp
    rwa [Real.log_exp] at hl
  let g : ℝ → ℝ := fun x => (Real.cos (θ * x / h)) ^ 2 + c ^ 2
  let r₁ : ℝ → ℝ := fun x => √(g x)
  let c₀ : ℝ := √(√(2 * c ^ 2))
  let u : ℝ → ℝ := fun x => √(r₁ x) - c₀
  have hg_pos : ∀ x : ℝ, 0 < g x := by
    intro x
    dsimp only [g]
    have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc_pos
    have hcs2 : 0 ≤ (Real.cos (θ * x / h)) ^ 2 := sq_nonneg _
    linarith
  have hr₁_pos : ∀ x : ℝ, 0 < r₁ x := fun x => Real.sqrt_pos.mpr (hg_pos x)
  have hu_cd : ContDiff ℝ 1 u := by
    have h_lin_cd : ContDiff ℝ 1 (fun x : ℝ => θ * x / h) :=
      (contDiff_const.mul contDiff_id).div_const h
    have hg_cd : ContDiff ℝ 1 g := (h_lin_cd.cos.pow 2).add contDiff_const
    have hr₁_cd : ContDiff ℝ 1 r₁ := hg_cd.sqrt (fun x => (hg_pos x).ne')
    exact (hr₁_cd.sqrt (fun x => (hr₁_pos x).ne')).sub contDiff_const
  have hu_neg : u (-h) = 0 := by
    have harg : θ * (-h) / h = -θ := by
      field_simp [hh.ne']
    dsimp only [u, r₁, g, c₀, c]
    rw [harg, Real.cos_neg]
    have htwo : (Real.cos θ) ^ 2 + (Real.cos θ) ^ 2 = 2 * (Real.cos θ) ^ 2 := by ring
    rw [htwo, sub_self]
  have hu_pos : u h = 0 := by
    have harg : θ * h / h = θ := by field_simp [hh.ne']
    dsimp only [u, r₁, g, c₀, c]
    rw [harg]
    have htwo : (Real.cos θ) ^ 2 + (Real.cos θ) ^ 2 = 2 * (Real.cos θ) ^ 2 := by ring
    rw [htwo, sub_self]
  have hu_deriv :
      ∀ x : ℝ,
        HasDerivAt u
          (-(θ / (2 * h)) * Real.cos (θ * x / h) * Real.sin (θ * x / h) /
            (r₁ x * √(r₁ x))) x := by
    intro x
    have h_cos :
        HasDerivAt (fun y : ℝ => Real.cos (θ * y / h))
          (-Real.sin (θ * x / h) * (θ / h)) x :=
      (hasDerivAt_slit_arg h θ x hh).cos
    have hg_d :
        HasDerivAt g (-(2 * θ / h) * Real.cos (θ * x / h) * Real.sin (θ * x / h)) x := by
      have h0 := (hasDerivAt_sq_fun h_cos).fun_add (hasDerivAt_const x (c ^ 2))
      have hd :
          2 * Real.cos (θ * x / h) * (-Real.sin (θ * x / h) * (θ / h)) + 0 =
            -(2 * θ / h) * Real.cos (θ * x / h) * Real.sin (θ * x / h) := by
        ring
      change HasDerivAt (fun y : ℝ => (Real.cos (θ * y / h)) ^ 2 + c ^ 2) _ x
      rw [← hd]
      exact h0
    have hr₁_d :
        HasDerivAt r₁
          (-(θ / h) * Real.cos (θ * x / h) * Real.sin (θ * x / h) / r₁ x) x := by
      have h0 := hg_d.sqrt (hg_pos x).ne'
      have hd :
          (-(2 * θ / h) * Real.cos (θ * x / h) * Real.sin (θ * x / h)) / (2 * √(g x)) =
            -(θ / h) * Real.cos (θ * x / h) * Real.sin (θ * x / h) / r₁ x := by
        change
          (-(2 * θ / h) * Real.cos (θ * x / h) * Real.sin (θ * x / h)) / (2 * r₁ x) =
            -(θ / h) * Real.cos (θ * x / h) * Real.sin (θ * x / h) / r₁ x
        have hr_ne : r₁ x ≠ 0 := (hr₁_pos x).ne'
        field_simp [hh.ne', hr_ne]
      change HasDerivAt (fun y : ℝ => √(g y)) _ x
      rw [← hd]
      exact h0
    have h0 := (hr₁_d.sqrt (hr₁_pos x).ne').fun_sub (hasDerivAt_const x c₀)
    have hd :
        ((-(θ / h) * Real.cos (θ * x / h) * Real.sin (θ * x / h) / r₁ x) / (2 * √(r₁ x))) - 0 =
          -(θ / (2 * h)) * Real.cos (θ * x / h) * Real.sin (θ * x / h) /
            (r₁ x * √(r₁ x)) := by
      have hr_ne : r₁ x ≠ 0 := (hr₁_pos x).ne'
      have hsr_ne : √(r₁ x) ≠ 0 := (Real.sqrt_pos.mpr (hr₁_pos x)).ne'
      field_simp [hh.ne', hr_ne, hsr_ne]
      ring
    change HasDerivAt (fun y : ℝ => √(r₁ y) - c₀) _ x
    rw [← hd]
    exact h0
  have hnh_lt : -h < h := by linarith
  have hnh_le : -h ≤ h := hnh_lt.le
  have hcont_du2 : ContinuousOn (fun x : ℝ => (deriv u x) ^ 2) (Set.Icc (-h) h) :=
    (hu_cd.continuous_deriv_one.pow 2).continuousOn
  have hD_pos : 0 < ∫ x in (-h)..h, (deriv u x) ^ 2 := by
    refine intervalIntegral.integral_pos hnh_lt hcont_du2 (fun x _ => sq_nonneg _) ?_
    refine ⟨h / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [(hu_deriv (h / 2)).deriv]
    have harg : θ * (h / 2) / h = θ / 2 := by
      field_simp [hh.ne']
    rw [harg]
    have hcs2 : 0 < Real.cos (θ / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [hθ_Ioo.2]⟩
    have hsn2 : 0 < Real.sin (θ / 2) :=
      Real.sin_pos_of_mem_Ioo ⟨by positivity, by linarith [hθ_Ioo.2]⟩
    have hr_p : 0 < r₁ (h / 2) * √(r₁ (h / 2)) :=
      mul_pos (hr₁_pos (h / 2)) (Real.sqrt_pos.mpr (hr₁_pos (h / 2)))
    have hnum_neg : -(θ / (2 * h)) * Real.cos (θ / 2) * Real.sin (θ / 2) < 0 := by
      have hp : 0 < (θ / (2 * h)) * Real.cos (θ / 2) * Real.sin (θ / 2) := by positivity
      linarith
    have hq_neg :
        -(θ / (2 * h)) * Real.cos (θ / 2) * Real.sin (θ / 2) /
            (r₁ (h / 2) * √(r₁ (h / 2))) < 0 :=
      div_neg_of_neg_of_pos hnum_neg hr_p
    rw [sq]
    exact mul_pos_of_neg_of_neg hq_neg hq_neg
  have hcont_cos : Continuous (fun x : ℝ => Real.cos (θ * x / h)) :=
    Real.continuous_cos.comp' (continuous_slit_arg h θ)
  have hcont_sin : Continuous (fun x : ℝ => Real.sin (θ * x / h)) :=
    Real.continuous_sin.comp' (continuous_slit_arg h θ)
  have hcont_inv_cos : ContinuousOn (fun x : ℝ => 1 / Real.cos (θ * x / h)) (Set.Icc (-h) h) :=
    continuousOn_const.div hcont_cos.continuousOn fun x hx => (cos_pos_on_slit hh hθ_Ioo hx).ne'
  have hint_du2 : IntervalIntegrable (fun x : ℝ => (deriv u x) ^ 2) volume (-h) h :=
    hcont_du2.intervalIntegrable_of_Icc hnh_le
  have hint_inv_cos :
      IntervalIntegrable (fun x : ℝ => 1 / Real.cos (θ * x / h)) volume (-h) h :=
    hcont_inv_cos.intervalIntegrable_of_Icc hnh_le
  have hD_le :
      ∫ x in (-h)..h, (deriv u x) ^ 2 ≤
        (θ ^ 2 / (4 * h ^ 2)) * ∫ x in (-h)..h, (1 / Real.cos (θ * x / h)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hnh_le hint_du2
      ((continuousOn_const.mul hcont_inv_cos).intervalIntegrable_of_Icc hnh_le) ?_
    intro x hx
    rw [(hu_deriv x).deriv]
    set cs := Real.cos (θ * x / h)
    set sn := Real.sin (θ * x / h)
    have hcs : 0 < cs := cos_pos_on_slit hh hθ_Ioo hx
    have hdu_sq :
        (-(θ / (2 * h)) * cs * sn / (r₁ x * √(r₁ x))) ^ 2 =
          (θ ^ 2 / (4 * h ^ 2)) * ((cs ^ 2 * sn ^ 2) / (g x * r₁ x)) := by
      rw [div_pow, mul_pow (r₁ x) (√(r₁ x)) 2, Real.sq_sqrt (hr₁_pos x).le]
      have hr₁_sq : (r₁ x) ^ 2 = g x := Real.sq_sqrt (hg_pos x).le
      rw [hr₁_sq]
      have hg_ne : g x ≠ 0 := (hg_pos x).ne'
      have hr_ne : r₁ x ≠ 0 := (hr₁_pos x).ne'
      field_simp [hh.ne', hg_ne, hr_ne]
      ring
    rw [hdu_sq]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hnum_le : cs ^ 2 * sn ^ 2 ≤ cs ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left (Real.sin_sq_le_one (θ * x / h)) (sq_nonneg cs)
      linarith
    have hg_ge : cs ^ 2 ≤ g x := by
      dsimp only [g]
      linarith [sq_nonneg c]
    have hr₁_ge : cs ≤ r₁ x := by
      rw [← Real.sqrt_sq hcs.le]
      exact Real.sqrt_le_sqrt hg_ge
    have hden_ge : cs ^ 3 ≤ g x * r₁ x := by
      calc
        cs ^ 3 = cs ^ 2 * cs := by ring
        _ ≤ g x * r₁ x := mul_le_mul hg_ge hr₁_ge hcs.le (hg_pos x).le
    have hdiv : (cs ^ 2 * sn ^ 2) / (g x * r₁ x) ≤ cs ^ 2 / cs ^ 3 :=
      div_le_div₀ (sq_nonneg cs) hnum_le (by positivity) hden_ge
    have heq : cs ^ 2 / cs ^ 3 = 1 / cs := by
      field_simp [hcs.ne']
    linarith
  let e : ℝ → ℝ :=
    fun x => 1 / (Real.cos (θ * x / h) * √(Real.cos (θ * x / h)))
  have hcont_e : ContinuousOn e (Set.Icc (-h) h) := by
    refine continuousOn_const.div
      (hcont_cos.continuousOn.mul (Real.continuous_sqrt.comp' hcont_cos).continuousOn) ?_
    intro x hx
    have hcs : 0 < Real.cos (θ * x / h) := cos_pos_on_slit hh hθ_Ioo hx
    have hrs : 0 < √(Real.cos (θ * x / h)) := Real.sqrt_pos.mpr hcs
    positivity
  have hcont_Wu2 :
      ContinuousOn (fun x : ℝ => slitPBDensity h θ x * (u x) ^ 2) (Set.Icc (-h) h) := by
    have hcont_W : ContinuousOn (fun x : ℝ => slitPBDensity h θ x) (Set.Icc (-h) h) :=
      (continuousOn_const : ContinuousOn (fun _ : ℝ => 2 * θ ^ 2) (Set.Icc (-h) h)).div₀
        ((hcont_cos.fun_pow 2).continuousOn.const_mul (h ^ 2))
        (fun x hx =>
          mul_ne_zero (pow_ne_zero 2 hh.ne') (pow_ne_zero 2 (cos_pos_on_slit hh hθ_Ioo hx).ne'))
    exact hcont_W.fun_mul (hu_cd.continuous.fun_pow 2).continuousOn
  have hc0_le : c₀ ≤ 2 * √c := by
    have h1 : 2 * c ^ 2 ≤ (2 * c) ^ 2 := by
      have hsq : 0 ≤ c ^ 2 := sq_nonneg c
      linarith [show (2 * c) ^ 2 = 4 * c ^ 2 by ring]
    have h2 : √(2 * c ^ 2) ≤ 2 * c := by
      calc
        √(2 * c ^ 2) ≤ √((2 * c) ^ 2) := Real.sqrt_le_sqrt h1
        _ = 2 * c := Real.sqrt_sq (by positivity)
    have h3 : 2 * c ≤ (2 * √c) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hc_pos.le]
      linarith
    calc
      c₀ = √(√(2 * c ^ 2)) := rfl
      _ ≤ √((2 * √c) ^ 2) := Real.sqrt_le_sqrt (h2.trans h3)
      _ = 2 * √c := Real.sqrt_sq (by positivity)
  have hN_ge :
      (2 * θ ^ 2 / h ^ 2) * (∫ x in (-h)..h, (1 / Real.cos (θ * x / h))) -
          (16 * θ ^ 2 / h ^ 2) * √c * (∫ x in (-h)..h, e x) ≤
        ∫ x in (-h)..h, slitPBDensity h θ x * (u x) ^ 2 := by
    have hint1 :
        IntervalIntegrable
          (fun x : ℝ => (2 * θ ^ 2 / h ^ 2) * (1 / Real.cos (θ * x / h))) volume (-h) h :=
      (continuousOn_const.mul hcont_inv_cos).intervalIntegrable_of_Icc hnh_le
    have hint2 :
        IntervalIntegrable
          (fun x : ℝ => ((16 * θ ^ 2 / h ^ 2) * √c) * e x) volume (-h) h :=
      (continuousOn_const.mul hcont_e).intervalIntegrable_of_Icc hnh_le
    have hint_diff :
        IntervalIntegrable
          (fun x : ℝ =>
            (2 * θ ^ 2 / h ^ 2) * (1 / Real.cos (θ * x / h)) -
              ((16 * θ ^ 2 / h ^ 2) * √c) * e x) volume (-h) h :=
      ((continuousOn_const.mul hcont_inv_cos).sub
        (continuousOn_const.mul hcont_e)).intervalIntegrable_of_Icc hnh_le
    rw [← intervalIntegral.integral_const_mul (2 * θ ^ 2 / h ^ 2),
      ← intervalIntegral.integral_const_mul ((16 * θ ^ 2 / h ^ 2) * √c),
      ← intervalIntegral.integral_sub hint1 hint2]
    refine intervalIntegral.integral_mono_on hnh_le hint_diff
      (hcont_Wu2.intervalIntegrable_of_Icc hnh_le) ?_
    intro x hx
    set cs := Real.cos (θ * x / h)
    have hcs : 0 < cs := cos_pos_on_slit hh hθ_Ioo hx
    have hc_le_cs : c ≤ cs := by
      dsimp only [c, cs]
      rcases le_or_gt 0 x with hx0 | hx0
      · have harg0 : 0 ≤ θ * x / h := by positivity
        have harg_le : θ * x / h ≤ θ := by
          rw [div_le_iff₀ hh]
          exact mul_le_mul_of_nonneg_left hx.2 hθ0.le
        exact Real.cos_le_cos_of_nonneg_of_le_pi harg0 (by linarith [hθ_Ioo.2]) harg_le
      · have hneg : -(θ * x / h) = θ * (-x) / h := by ring
        rw [← Real.cos_neg (θ * x / h), hneg]
        have harg0 : 0 ≤ θ * (-x) / h := by
          have hnx : 0 ≤ -x := by linarith
          positivity
        have harg_le : θ * (-x) / h ≤ θ := by
          rw [div_le_iff₀ hh]
          have hnx : -x ≤ h := by linarith [hx.1]
          exact mul_le_mul_of_nonneg_left hnx hθ0.le
        exact Real.cos_le_cos_of_nonneg_of_le_pi harg0 (by linarith [hθ_Ioo.2]) harg_le
    have ha_le : √(r₁ x) ≤ 2 * √cs := by
      have hg_le : g x ≤ (2 * cs) ^ 2 := by
        have hc2_le : c ^ 2 ≤ cs ^ 2 := pow_le_pow_left₀ hc_pos.le hc_le_cs 2
        dsimp only [g]
        have h4 : (2 * cs) ^ 2 = 4 * cs ^ 2 := by ring
        linarith [sq_nonneg cs]
      have hr₁_le : r₁ x ≤ 2 * cs := by
        calc
          r₁ x = √(g x) := rfl
          _ ≤ √((2 * cs) ^ 2) := Real.sqrt_le_sqrt hg_le
          _ = 2 * cs := Real.sqrt_sq (by positivity)
      have h3 : 2 * cs ≤ (2 * √cs) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hcs.le]
        linarith
      calc
        √(r₁ x) ≤ √((2 * √cs) ^ 2) := Real.sqrt_le_sqrt (hr₁_le.trans h3)
        _ = 2 * √cs := Real.sqrt_sq (by positivity)
    have hr₁_ge : cs ≤ r₁ x := by
      rw [← Real.sqrt_sq hcs.le]
      exact Real.sqrt_le_sqrt (by dsimp only [g]; linarith [sq_nonneg c])
    have hu_sq_ge : cs - 8 * √c * √cs ≤ (u x) ^ 2 := by
      have hprod : c₀ * √(r₁ x) ≤ (2 * √c) * (2 * √cs) :=
        mul_le_mul hc0_le ha_le (Real.sqrt_nonneg _) (by positivity)
      have ha_sq : (√(r₁ x)) ^ 2 = r₁ x := Real.sq_sqrt (hr₁_pos x).le
      have hc0_sq : 0 ≤ c₀ ^ 2 := sq_nonneg c₀
      have hexp_u : (u x) ^ 2 = (√(r₁ x)) ^ 2 - 2 * (c₀ * √(r₁ x)) + c₀ ^ 2 := by
        dsimp only [u]
        ring
      linarith
    have hmul_W :
        slitPBDensity h θ x * (cs - 8 * √c * √cs) ≤ slitPBDensity h θ x * (u x) ^ 2 :=
      mul_le_mul_of_nonneg_left hu_sq_ge (by dsimp only [slitPBDensity]; positivity)
    have heq_W :
        slitPBDensity h θ x * (cs - 8 * √c * √cs) =
          (2 * θ ^ 2 / h ^ 2) * (1 / cs) - ((16 * θ ^ 2 / h ^ 2) * √c) * e x := by
      dsimp only [slitPBDensity, e]
      change
        2 * θ ^ 2 / (h ^ 2 * cs ^ 2) * (cs - 8 * √c * √cs) =
          2 * θ ^ 2 / h ^ 2 * (1 / cs) - 16 * θ ^ 2 / h ^ 2 * √c * (1 / (cs * √cs))
      set r := √cs
      have hr : r ≠ 0 := (Real.sqrt_pos.mpr hcs).ne'
      have hcs_eq : cs = r ^ 2 := (Real.sq_sqrt hcs.le).symm
      rw [hcs_eq]
      field_simp [hh.ne', hr]
      ring
    linarith
  have hJ_ge :
      (h / θ) * (-2 * Real.log c) ≤ ∫ x in (-h)..h, (1 / Real.cos (θ * x / h)) := by
    let Ψ₁ : ℝ → ℝ := fun x =>
      (h / (2 * θ)) *
        (Real.log (1 + Real.sin (θ * x / h)) - Real.log (1 - Real.sin (θ * x / h)))
    have h1pm_pos :
        ∀ x ∈ Set.Icc (-h) h,
          0 < 1 + Real.sin (θ * x / h) ∧ 0 < 1 - Real.sin (θ * x / h) := by
      intro x hx
      set cs := Real.cos (θ * x / h)
      set sn := Real.sin (θ * x / h)
      have hcs : 0 < cs := cos_pos_on_slit hh hθ_Ioo hx
      have hsc : sn ^ 2 + cs ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ * x / h)
      have hcs2 : 0 < cs ^ 2 := sq_pos_of_pos hcs
      refine ⟨?_, ?_⟩
      · by_contra hle
        push Not at hle
        have hm : 0 ≤ (-1 - sn) * (1 - sn) := mul_nonneg (by linarith) (by linarith)
        have hid_sn : (-1 - sn) * (1 - sn) = sn ^ 2 - 1 := by ring
        linarith
      · by_contra hle
        push Not at hle
        have hm : 0 ≤ (sn - 1) * (sn + 1) := mul_nonneg (by linarith) (by linarith)
        have hid_sn : (sn - 1) * (sn + 1) = sn ^ 2 - 1 := by ring
        linarith
    have hJ_eq : ∫ x in (-h)..h, (1 / Real.cos (θ * x / h)) = Ψ₁ h - Ψ₁ (-h) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Ψ₁) ?_ hint_inv_cos
      rw [Set.uIcc_of_le hnh_le]
      intro x hx
      obtain ⟨hp1, hm1⟩ := h1pm_pos x hx
      have hcs : 0 < Real.cos (θ * x / h) := cos_pos_on_slit hh hθ_Ioo hx
      have h_sin :
          HasDerivAt (fun y : ℝ => Real.sin (θ * y / h))
            (Real.cos (θ * x / h) * (θ / h)) x :=
        (hasDerivAt_slit_arg h θ x hh).sin
      have h_l1 := ((hasDerivAt_const x (1 : ℝ)).fun_add h_sin).log hp1.ne'
      have h_l2 := ((hasDerivAt_const x (1 : ℝ)).fun_sub h_sin).log hm1.ne'
      have h0 := (h_l1.fun_sub h_l2).const_mul (h / (2 * θ))
      have hd :
          (h / (2 * θ)) *
              (((0 + Real.cos (θ * x / h) * (θ / h)) / (1 + Real.sin (θ * x / h))) -
                ((0 - Real.cos (θ * x / h) * (θ / h)) / (1 - Real.sin (θ * x / h)))) =
            1 / Real.cos (θ * x / h) := by
        have hsc : (Real.sin (θ * x / h)) ^ 2 + (Real.cos (θ * x / h)) ^ 2 = 1 :=
          Real.sin_sq_add_cos_sq (θ * x / h)
        have hpoly :
            (h / (2 * θ)) *
                (((0 + Real.cos (θ * x / h) * (θ / h)) / (1 + Real.sin (θ * x / h))) -
                  ((0 - Real.cos (θ * x / h) * (θ / h)) / (1 - Real.sin (θ * x / h)))) -
              1 / Real.cos (θ * x / h) =
            (1 /
                (Real.cos (θ * x / h) * (1 + Real.sin (θ * x / h)) *
                  (1 - Real.sin (θ * x / h)))) *
              ((Real.sin (θ * x / h)) ^ 2 + (Real.cos (θ * x / h)) ^ 2 - 1) := by
          field_simp [hh.ne', hθ0.ne', hcs.ne', hp1.ne', hm1.ne']
          ring
        rw [hsc, sub_self, mul_zero] at hpoly
        linarith
      change HasDerivAt
        (fun y : ℝ =>
          (h / (2 * θ)) *
            (Real.log (1 + Real.sin (θ * y / h)) - Real.log (1 - Real.sin (θ * y / h)))) _ x
      rw [← hd]
      exact h0
    rw [hJ_eq]
    have hargh : θ * h / h = θ := by field_simp [hh.ne']
    have hargnh : θ * (-h) / h = -θ := by
      field_simp [hh.ne']
    have hΨ_diff :
        Ψ₁ h - Ψ₁ (-h) =
          (h / θ) * (Real.log (1 + Real.sin θ) - Real.log (1 - Real.sin θ)) := by
      dsimp only [Ψ₁]
      rw [hargh, hargnh, Real.sin_neg]
      have h1 : 1 + -Real.sin θ = 1 - Real.sin θ := by ring
      have h2 : 1 - -Real.sin θ = 1 + Real.sin θ := by ring
      rw [h1, h2]
      field_simp [hθ0.ne']
      ring
    rw [hΨ_diff]
    have hsθ_pos : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo ⟨hθ0, by linarith [hθ_Ioo.2]⟩
    have hlog_add_nn : 0 ≤ Real.log (1 + Real.sin θ) :=
      Real.log_nonneg (by linarith)
    have h1_sub_pos : 0 < 1 - Real.sin θ := by
      have hp := (h1pm_pos h ⟨hnh_le, le_rfl⟩).2
      rwa [hargh] at hp
    have h1_sub_le : 1 - Real.sin θ ≤ c ^ 2 := by
      have hm : (1 - Real.sin θ) * 1 ≤ (1 - Real.sin θ) * (1 + Real.sin θ) :=
        mul_le_mul_of_nonneg_left (by linarith) h1_sub_pos.le
      have hsc : (1 - Real.sin θ) * (1 + Real.sin θ) = c ^ 2 := by
        dsimp only [c]
        have h1 : (1 - Real.sin θ) * (1 + Real.sin θ) = 1 - (Real.sin θ) ^ 2 := by ring
        linarith [Real.sin_sq_add_cos_sq θ]
      linarith
    have hlog_sub_le : Real.log (1 - Real.sin θ) ≤ 2 * Real.log c := by
      have hl := Real.log_le_log h1_sub_pos h1_sub_le
      rw [Real.log_pow] at hl
      push_cast at hl
      exact hl
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hE_le :
      (∫ x in (-h)..h, e x) ≤ (h / θ) * (16 + 8 / √c) := by
    let a : ℝ := (Real.pi / 4) * h / θ
    have ha_pos : 0 < a := by
      dsimp only [a]
      positivity
    have ha_lt_h : a < h := by
      dsimp only [a]
      rw [div_lt_iff₀ hθ0]
      linarith [mul_lt_mul_of_pos_right hθ_mem.1 hh]
    have hint_e_1 : IntervalIntegrable e volume (-h) (-a) :=
      ContinuousOn.intervalIntegrable_of_Icc (by linarith)
        (hcont_e.mono fun x hx => ⟨hx.1, by linarith [hx.2]⟩)
    have hint_e_2 : IntervalIntegrable e volume (-a) a :=
      ContinuousOn.intervalIntegrable_of_Icc (by linarith)
        (hcont_e.mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    have hint_e_12 : IntervalIntegrable e volume (-h) a :=
      ContinuousOn.intervalIntegrable_of_Icc (by linarith)
        (hcont_e.mono fun x hx => ⟨hx.1, by linarith [hx.2]⟩)
    have hint_e_3 : IntervalIntegrable e volume a h :=
      ContinuousOn.intervalIntegrable_of_Icc ha_lt_h.le
        (hcont_e.mono fun x hx => ⟨by linarith [hx.1], hx.2⟩)
    have h_split :
        (∫ x in (-h)..h, e x) =
          (∫ x in (-h)..(-a), e x) + (∫ x in (-a)..a, e x) + (∫ x in a..h, e x) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_e_12 hint_e_3,
        ← intervalIntegral.integral_add_adjacent_intervals hint_e_1 hint_e_2]
    have h_mid : (∫ x in (-a)..a, e x) ≤ 8 * h := by
      have hm : (∫ x in (-a)..a, e x) ≤ ∫ _ in (-a)..a, (4 : ℝ) := by
        refine intervalIntegral.integral_mono_on (by linarith) hint_e_2
          intervalIntegrable_const ?_
        intro x hx
        set cs := Real.cos (θ * x / h)
        have hcs : 0 < cs := cos_pos_on_slit hh hθ_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hcos4_le : Real.cos (Real.pi / 4) ≤ cs := by
          dsimp only [cs]
          rcases le_or_gt 0 x with hx0 | hx0
          · have harg0 : 0 ≤ θ * x / h := by positivity
            have harg_le : θ * x / h ≤ Real.pi / 4 := by
              rw [div_le_iff₀ hh]
              have hm1 : θ * x ≤ θ * a := mul_le_mul_of_nonneg_left hx.2 hθ0.le
              have ha_eq : θ * a = (Real.pi / 4) * h := by
                dsimp only [a]
                field_simp [hθ0.ne']
              linarith
            exact Real.cos_le_cos_of_nonneg_of_le_pi harg0 (by linarith) harg_le
          · have hneg : -(θ * x / h) = θ * (-x) / h := by ring
            rw [← Real.cos_neg (θ * x / h), hneg]
            have hnx0 : 0 ≤ -x := by linarith
            have harg0 : 0 ≤ θ * (-x) / h := by positivity
            have harg_le : θ * (-x) / h ≤ Real.pi / 4 := by
              rw [div_le_iff₀ hh]
              have hnx : -x ≤ a := by linarith [hx.1]
              have hm1 : θ * (-x) ≤ θ * a := mul_le_mul_of_nonneg_left hnx hθ0.le
              have ha_eq : θ * a = (Real.pi / 4) * h := by
                dsimp only [a]
                field_simp [hθ0.ne']
              linarith
            exact Real.cos_le_cos_of_nonneg_of_le_pi harg0 (by linarith) harg_le
        have hhalf_le_cs : 1 / 2 ≤ cs := by
          rw [Real.cos_pi_div_four] at hcos4_le
          linarith
        have hhalf_le_rcs : 1 / 2 ≤ √cs := by
          by_contra hlt
          push Not at hlt
          have h1 : √cs * √cs ≤ (1 / 2) * (1 / 2) :=
            mul_le_mul hlt.le hlt.le (Real.sqrt_nonneg cs) (by norm_num)
          have h2 : (√cs) ^ 2 = cs := Real.sq_sqrt hcs.le
          rw [sq] at h2
          linarith
        have hquarter : 1 / 4 ≤ cs * √cs := by
          have hm1 : (1 / 2 : ℝ) * (1 / 2) ≤ cs * √cs :=
            mul_le_mul hhalf_le_cs hhalf_le_rcs (by norm_num) hcs.le
          linarith
        dsimp only [e]
        change 1 / (cs * √cs) ≤ 4
        have hrp : 0 < cs * √cs := mul_pos hcs (Real.sqrt_pos.mpr hcs)
        rw [div_le_iff₀ hrp]
        linarith
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      linarith
    have h_right : (∫ x in a..h, e x) ≤ (4 * h / θ) / √c := by
      let dΨ₂ : ℝ → ℝ := fun x =>
        2 * Real.sin (θ * x / h) / (Real.cos (θ * x / h) * √(Real.cos (θ * x / h)))
      let Ψ₂ : ℝ → ℝ := fun x => (4 * h / θ) / √(Real.cos (θ * x / h))
      have hcont_dΨ₂ : ContinuousOn dΨ₂ (Set.Icc a h) := by
        refine ((continuousOn_const.mul hcont_sin.continuousOn).div
          (hcont_cos.continuousOn.mul (Real.continuous_sqrt.comp' hcont_cos).continuousOn) ?_)
        intro x hx
        have hcs : 0 < Real.cos (θ * x / h) :=
          cos_pos_on_slit hh hθ_Ioo ⟨by linarith [hx.1], hx.2⟩
        have hrs : 0 < √(Real.cos (θ * x / h)) := Real.sqrt_pos.mpr hcs
        positivity
      have hint_dΨ₂ : IntervalIntegrable dΨ₂ volume a h :=
        hcont_dΨ₂.intervalIntegrable_of_Icc ha_lt_h.le
      have hm : (∫ x in a..h, e x) ≤ ∫ x in a..h, dΨ₂ x := by
        refine intervalIntegral.integral_mono_on ha_lt_h.le hint_e_3 hint_dΨ₂ ?_
        intro x hx
        have hcs : 0 < Real.cos (θ * x / h) :=
          cos_pos_on_slit hh hθ_Ioo ⟨by linarith [hx.1], hx.2⟩
        have hrs : 0 < √(Real.cos (θ * x / h)) := Real.sqrt_pos.mpr hcs
        have harg_ge : Real.pi / 4 ≤ θ * x / h := by
          rw [le_div_iff₀ hh]
          have hm1 : θ * a ≤ θ * x := mul_le_mul_of_nonneg_left hx.1 hθ0.le
          have ha_eq : θ * a = (Real.pi / 4) * h := by
            dsimp only [a]
            field_simp [hθ0.ne']
          linarith
        have harg_le : θ * x / h ≤ Real.pi / 2 := by
          rw [div_le_iff₀ hh]
          have hm1 : θ * x ≤ θ * h := mul_le_mul_of_nonneg_left hx.2 hθ0.le
          have hm2 : θ * h ≤ (Real.pi / 2) * h := mul_le_mul_of_nonneg_right hθ_Ioo.2.le hh.le
          linarith
        have hsin_ge : Real.sin (Real.pi / 4) ≤ Real.sin (θ * x / h) :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) harg_le harg_ge
        rw [Real.sin_pi_div_four] at hsin_ge
        have h1_le_2sin : 1 ≤ 2 * Real.sin (θ * x / h) := by linarith
        dsimp only [e, dΨ₂]
        exact div_le_div_of_nonneg_right h1_le_2sin (by positivity)
      have hftc : ∫ x in a..h, dΨ₂ x = Ψ₂ h - Ψ₂ a := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Ψ₂) ?_ hint_dΨ₂
        rw [Set.uIcc_of_le ha_lt_h.le]
        intro x hx
        have hcs : 0 < Real.cos (θ * x / h) :=
          cos_pos_on_slit hh hθ_Ioo ⟨by linarith [hx.1], hx.2⟩
        have hrs : 0 < √(Real.cos (θ * x / h)) := Real.sqrt_pos.mpr hcs
        have h_sqrt := ((hasDerivAt_slit_arg h θ x hh).cos).sqrt hcs.ne'
        have h0 := (hasDerivAt_const x (4 * h / θ)).fun_div h_sqrt hrs.ne'
        have hd :
            (0 * √(Real.cos (θ * x / h)) -
                (4 * h / θ) *
                  ((-Real.sin (θ * x / h) * (θ / h)) / (2 * √(Real.cos (θ * x / h))))) /
                (√(Real.cos (θ * x / h))) ^ 2 =
              dΨ₂ x := by
          dsimp only [dΨ₂]
          rw [Real.sq_sqrt hcs.le]
          field_simp [hh.ne', hθ0.ne', hcs.ne', hrs.ne']
          ring
        change HasDerivAt (fun y : ℝ => (4 * h / θ) / √(Real.cos (θ * y / h))) (dΨ₂ x) x
        rw [← hd]
        exact h0
      rw [hftc] at hm
      have hΨa_nn : 0 ≤ Ψ₂ a := by
        dsimp only [Ψ₂]
        have hcsa : 0 < Real.cos (θ * a / h) :=
          cos_pos_on_slit hh hθ_Ioo ⟨by linarith, ha_lt_h.le⟩
        have hrsa : 0 < √(Real.cos (θ * a / h)) := Real.sqrt_pos.mpr hcsa
        positivity
      have hΨh : Ψ₂ h = (4 * h / θ) / √c := by
        dsimp only [Ψ₂, c]
        have hargh : θ * h / h = θ := by field_simp [hh.ne']
        rw [hargh]
      linarith
    have h_left : (∫ x in (-h)..(-a), e x) = ∫ x in a..h, e x := by
      rw [← intervalIntegral.integral_comp_neg e]
      refine intervalIntegral.integral_congr fun x _ => ?_
      dsimp only [e]
      have harg : θ * (-x) / h = -(θ * x / h) := by ring
      rw [harg, Real.cos_neg]
    have h8h_le : 8 * h ≤ 16 * (h / θ) := by
      have hθ_lt2 : θ < 2 := by linarith [hθ_Ioo.2]
      rw [show 16 * (h / θ) = (16 * h) / θ by ring, le_div_iff₀ hθ0]
      have hm : 8 * h * θ ≤ 8 * h * 2 :=
        mul_le_mul_of_nonneg_left hθ_lt2.le (by positivity)
      linarith
    have hsum_eq :
        16 * (h / θ) + (4 * h / θ) / √c + (4 * h / θ) / √c = (h / θ) * (16 + 8 / √c) := by
      have hrc : √c ≠ 0 := (Real.sqrt_pos.mpr hc_pos).ne'
      field_simp [hθ0.ne', hrc]
      ring
    linarith
  have hrc_le1 : √c ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have h1 : 1 * 1 ≤ √c * √c := mul_le_mul hgt.le hgt.le zero_le_one (Real.sqrt_nonneg c)
    have h2 : (√c) ^ 2 = c := Real.sq_sqrt hc_pos.le
    rw [sq] at h2
    linarith
  have herr_le :
      (16 * θ ^ 2 / h ^ 2) * √c * (∫ x in (-h)..h, e x) ≤ 384 * (θ / h) := by
    have hm1 :
        (16 * θ ^ 2 / h ^ 2) * √c * (∫ x in (-h)..h, e x) ≤
          (16 * θ ^ 2 / h ^ 2) * √c * ((h / θ) * (16 + 8 / √c)) :=
      mul_le_mul_of_nonneg_left hE_le (by positivity)
    have hid_err :
        (16 * θ ^ 2 / h ^ 2) * √c * ((h / θ) * (16 + 8 / √c)) =
          (16 * θ / h) * (16 * √c + 8) := by
      have hrc : √c ≠ 0 := (Real.sqrt_pos.mpr hc_pos).ne'
      field_simp [hh.ne', hθ0.ne', hrc]
    have hm2 : (16 * θ / h) * (16 * √c + 8) ≤ (16 * θ / h) * 24 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h384 : (16 * θ / h) * 24 = 384 * (θ / h) := by ring
    linarith
  refine ⟨θ, hθ_Ioo, u, hu_cd, hu_neg, hu_pos, hD_pos, ?_⟩
  set D := ∫ x in (-h)..h, (deriv u x) ^ 2
  set N := ∫ x in (-h)..h, slitPBDensity h θ x * (u x) ^ 2
  set J := ∫ x in (-h)..h, (1 / Real.cos (θ * x / h))
  have hηD_le : η * D ≤ η' * ((θ ^ 2 / (4 * h ^ 2)) * J) := by
    calc
      η * D ≤ η' * D := mul_le_mul_of_nonneg_right hη_le hD_pos.le
      _ ≤ η' * ((θ ^ 2 / (4 * h ^ 2)) * J) := mul_le_mul_of_nonneg_left hD_le hη'_nn
  have hN_lower : (2 * θ ^ 2 / h ^ 2) * J - 384 * (θ / h) ≤ N := by linarith
  have hgap_alg :
      ((2 * θ ^ 2 / h ^ 2) * J - 384 * (θ / h)) - η' * ((θ ^ 2 / (4 * h ^ 2)) * J) =
        ((8 - η') / 4) * ((θ ^ 2 / h ^ 2) * J) - 384 * (θ / h) := by
    ring
  have hJ_scaled : (θ / h) * (-2 * Real.log c) ≤ (θ ^ 2 / h ^ 2) * J := by
    have hm := mul_le_mul_of_nonneg_left hJ_ge (by positivity : 0 ≤ θ ^ 2 / h ^ 2)
    have heq : (θ ^ 2 / h ^ 2) * ((h / θ) * (-2 * Real.log c)) = (θ / h) * (-2 * Real.log c) := by
      field_simp [hh.ne', hθ0.ne']
    linarith
  have hgap_ge :
      (θ / h) * (((8 - η') / 2) * (-Real.log c) - 384) ≤
        ((8 - η') / 4) * ((θ ^ 2 / h ^ 2) * J) - 384 * (θ / h) := by
    have hm := mul_le_mul_of_nonneg_left hJ_scaled (by positivity : 0 ≤ (8 - η') / 4)
    have heq :
        ((8 - η') / 4) * ((θ / h) * (-2 * Real.log c)) - 384 * (θ / h) =
          (θ / h) * (((8 - η') / 2) * (-Real.log c) - 384) := by
      ring
    linarith
  have hlog_large : 384 < ((8 - η') / 2) * (-Real.log c) := by
    have hm : ((8 - η') / 2) * M ≤ ((8 - η') / 2) * (-Real.log c) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hM_val : ((8 - η') / 2) * M = 384 + (8 - η') / 2 := by
      dsimp only [M]
      field_simp [h8_sub.ne']
      ring
    linarith
  have hgap_pos : 0 < (θ / h) * (((8 - η') / 2) * (-Real.log c) - 384) :=
    mul_pos (div_pos hθ0 hh) (by linarith)
  linarith

/-! ### Main Theorem -/

theorem theorem_2c_canonical_benchmarks_and_sharpness_proof :
    (Tendsto F_cyl (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
     Tendsto F_cyl (nhdsWithin 1 (Set.Iio 1)) (nhds 0) ∧
     ∃! s_star : ℝ, s_star ∈ Set.Ioo (0 : ℝ) 1 ∧
       (∀ s ∈ Set.Ioo (0 : ℝ) 1, F_cyl s ≤ F_cyl s_star) ∧
       s_star ∈ Set.Ioo (3 / 4 : ℝ) 1 ∧
       StrictMonoOn F_cyl (Set.Ioc 0 s_star) ∧
       StrictAntiOn F_cyl (Set.Ico s_star 1)) ∧
    (Tendsto F_slit (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
     Tendsto F_slit (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) (nhds 0) ∧
     ∃! θ_star : ℝ, θ_star ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) ∧
       (∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), F_slit θ ≤ F_slit θ_star) ∧
       StrictMonoOn F_slit (Set.Ioc 0 θ_star) ∧
       StrictAntiOn F_slit (Set.Ico θ_star (Real.pi / 2))) ∧
    (∀ h : ℝ, 0 < h →
      (∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), ∀ u : ℝ → ℝ,
        ContDiff ℝ 1 u → u (-h) = 0 → u h = 0 →
        ∫ x in (-h)..h, slitPBDensity h θ x * (u x) ^ 2 ≤ 8 * ∫ x in (-h)..h, (deriv u x) ^ 2) ∧
      (∀ η : ℝ, η < 8 →
        ∃ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), ∃ u : ℝ → ℝ,
          ContDiff ℝ 1 u ∧ u (-h) = 0 ∧ u h = 0 ∧
          0 < ∫ x in (-h)..h, (deriv u x) ^ 2 ∧
          η * ∫ x in (-h)..h, (deriv u x) ^ 2 < ∫ x in (-h)..h, slitPBDensity h θ x * (u x) ^ 2)) := by
  exact ⟨⟨tendsto_F_cyl_zero, tendsto_F_cyl_one, existsUnique_F_cyl_max⟩,
    ⟨tendsto_F_slit_zero, tendsto_F_slit_pi_div_two, existsUnique_F_slit_max⟩,
    fun h hh => ⟨slit_rayleigh_upper h hh, slit_rayleigh_sharp h hh⟩⟩

end ElectrokineticTransportLaw.Proofs.Thm2Benchmarks
