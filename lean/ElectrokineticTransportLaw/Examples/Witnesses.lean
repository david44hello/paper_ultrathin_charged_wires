-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ElectrokineticTransportLaw.ChallengeDefs
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic

/-!
# Concrete Non-Vacuous Witnesses for All Input Structures in `ChallengeDefs`

Every typed input structure in `ElectrokineticTransportLaw.ChallengeDefs`
is instantiated here by a concrete, non-degenerate (non-zero coupling / non-zero velocity /
non-empty domain) compiled witness proving joint consistency of all hypotheses.
-/

@[expose] public section

namespace ElectrokineticTransportLaw.Examples.Witnesses

open MeasureTheory Filter Topology

/-- Non-vacuous witness of `SymElectrolyteParams` (unit physical constants, `κ = √2`). -/
noncomputable def symParamsWitness : SymElectrolyteParams where
  ε := 1
  kBT := 1
  e := 1
  μ := 1
  z := 1
  c_inf := 1
  Dp := 1
  Dm := 2
  κ := Real.sqrt 2
  hε := by norm_num
  hkBT := by norm_num
  he := by norm_num
  hμ := by norm_num
  hz := by norm_num
  hc_inf := by norm_num
  hDp := by norm_num
  hDm := by norm_num
  hκ := Real.sqrt_pos.mpr (by norm_num)
  hκ_sq := by rw [Real.sq_sqrt (by norm_num)]; norm_num

/-- Non-vacuous witness of `CtrElectrolyteParams`. -/
def ctrParamsWitness : CtrElectrolyteParams where
  ε := 1
  kBT := 1
  e := 1
  μ := 1
  z_c := 1
  D_c := 1
  hε := by norm_num
  hkBT := by norm_num
  he := by norm_num
  hμ := by norm_num
  hz_c := by norm_num
  hD_c := by norm_num

/-- Non-vacuous witness of `Onsager2x2` with nonzero coupling `L12 = 1 ≠ 0`. -/
def onsager2x2Witness : Onsager2x2 where
  L11 := 2
  L12 := 1
  L22 := 2
  hL11 := by norm_num
  hL22 := by norm_num
  hdet := by norm_num

theorem onsager2x2Witness_nontrivial : onsager2x2Witness.L12 ≠ 0 := by
  simp [onsager2x2Witness]

/-- Non-vacuous witness of `PeriodicLatticeTroyanovInputs` for `L = 4`, `ξ = 1/2`. -/
noncomputable def periodicLatticeWitness : PeriodicLatticeTroyanovInputs 4 (1 / 2) where
  hL := by norm_num
  hξ0 := by norm_num
  hξ1 := by norm_num
  gradFNormSq := 1
  hgradF_nn := by norm_num
  C_oh := fun _ => 2 * Real.pi
  L11 := fun a => (4 ^ 4 / (2 * Real.pi)) * Real.log (4 / a)
  L12 := fun a => 4 ^ 2 * Real.log (4 / a)
  B_conv := fun a => (4 ^ 2 * Real.log (4 / a)) ^ 2 / ((4 ^ 4 / (2 * Real.pi)) * Real.log (4 / a)) + 1
  gradWNorm := fun _ => 1
  hL11_pos := fun a ha ha2 => by
    have h1 : 1 < 4 / a := by rw [one_lt_div ha]; linarith
    have hlog : 0 < Real.log (4 / a) := Real.log_pos h1
    positivity
  hgradW_nn := fun _ _ _ => by norm_num
  h_weak_orth := fun _ _ _ => by norm_num
  h_BA_le_w := fun _ _ _ => by constructor <;> linarith
  hCoh_asymp := ⟨1, by norm_num, fun a ha _ => by
    refine ⟨by positivity, ?_⟩
    have : 4 * Real.pi * (1 / 2 : ℝ) = 2 * Real.pi := by ring
    rw [this, sub_self, abs_zero]
    positivity⟩
  hL11_asymp := ⟨1, by norm_num, fun a ha ha4 => by
    have h1 : 1 < 4 / a := by rw [one_lt_div ha]; linarith
    have hlog : 0 < Real.log (4 / a) := Real.log_pos h1
    refine ⟨by positivity, ?_⟩
    rw [sub_self, abs_zero]; positivity⟩
  hL12_asymp := ⟨1, by norm_num, fun a _ _ => by
    have : 2 * (1 / 2 : ℝ) * 4 ^ 2 * Real.log (4 / a) = 4 ^ 2 * Real.log (4 / a) := by ring
    rw [this, sub_self, abs_zero]; positivity⟩

private lemma kuw_q_pos {a : ℝ} (ha : 0 < a) (hae : a < Real.exp (-2)) :
    2 < Real.log (1 / a) ∧
    0 < 3 * a * Real.log (1 / a) - 2 * a * Real.log (Real.log (1 / a)) := by
  have h1 : Real.exp 2 < 1 / a := by
    rw [lt_div_iff₀ ha]
    have hmul : Real.exp 2 * a < Real.exp 2 * Real.exp (-2) :=
      mul_lt_mul_of_pos_left hae (Real.exp_pos 2)
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  have hℓ2 : 2 < Real.log (1 / a) := by
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ < Real.log (1 / a) := Real.log_lt_log (Real.exp_pos 2) h1
  have hlogℓ : Real.log (Real.log (1 / a)) < Real.log (1 / a) := by
    have hle := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < Real.log (1 / a))
    linarith
  exact ⟨hℓ2, by nlinarith⟩

/-- Non-vacuous witness of `SphericalKuwabaraInputs` for `m = 1`, `z_c = 1`. -/
noncomputable def sphericalKuwabaraWitness : SphericalKuwabaraInputs 1 1 where
  hm := by norm_num
  hz_c := by norm_num
  C_oh_true := fun a =>
    let ℓ := Real.log (1 / a)
    4 * Real.pi * (3 * a * ℓ - 2 * a * Real.log ℓ)
  L11_0 := fun a => 8 * Real.pi / (27 * a)
  L11_true := fun a => 8 * Real.pi / (27 * a)
  L12_unif := fun a =>
    let ℓ := Real.log (1 / a)
    4 * Real.pi * (3 * a * ℓ - 2 * a * Real.log ℓ) * (2 / (9 * a))
  L12_stag := fun a =>
    let ℓ := Real.log (1 / a)
    4 * Real.pi * (3 * a * ℓ - 2 * a * Real.log ℓ) * (2 / (9 * a))
  L12_true := fun a =>
    let ℓ := Real.log (1 / a)
    4 * Real.pi * (3 * a * ℓ - 2 * a * Real.log ℓ) * (2 / (9 * a))
  L22_true := fun a =>
    let ℓ := Real.log (1 / a)
    let q := 3 * a * ℓ - 2 * a * Real.log ℓ
    let L12 := 4 * Real.pi * q * (2 / (9 * a))
    2 * (4 * Real.pi * q) + L12 ^ 2 / (8 * Real.pi / (27 * a))
  D_eta := fun _ => 0
  Q_exc := fun _ => 0
  hD_nn := fun _ _ _ => le_refl 0
  hQ_exc_bound := ⟨1, by norm_num, fun a ha hae => by
    dsimp only
    obtain ⟨hℓ2, hq_pos⟩ := kuw_q_pos ha hae
    exact ⟨le_refl 0, by positivity⟩⟩
  hCoh_bounds := ⟨1, by norm_num, fun a ha hae => by
    dsimp only
    obtain ⟨hℓ2, hq_pos⟩ := kuw_q_pos ha hae
    refine ⟨?_, le_refl _⟩
    have hpos : 0 < 4 * Real.pi * (3 * a * Real.log (1 / a) - 2 * a * Real.log (Real.log (1 / a))) := by
      positivity
    have h1 : 1 - 1 / Real.log (1 / a) ^ 3 ≤ 1 := by
      have : 0 < 1 / Real.log (1 / a) ^ 3 := by positivity
      linarith
    nlinarith⟩
  hL11_0_bounds := ⟨1, by norm_num, fun _ _ _ => by rw [sub_self, abs_zero]; norm_num⟩
  hL12_unif_bounds := ⟨1, by norm_num, fun a ha hae => by
    dsimp only; rw [sub_self, abs_zero]
    obtain ⟨hℓ2, hq_pos⟩ := kuw_q_pos ha hae
    positivity⟩
  hL12_stag_bounds := ⟨1, by norm_num, fun a ha hae => by
    dsimp only; rw [sub_self, abs_zero]
    obtain ⟨hℓ2, hq_pos⟩ := kuw_q_pos ha hae
    positivity⟩
  hL11_true_bounds := ⟨1, by norm_num, fun a ha hae => by
    dsimp only
    obtain ⟨hℓ2, _⟩ := kuw_q_pos ha hae
    refine ⟨?_, le_refl _⟩
    have hpos : 0 < 8 * Real.pi / (27 * a) := by positivity
    have h1 : 1 - 1 / Real.log (1 / a) ^ 2 ≤ 1 := by
      have : 0 < 1 / Real.log (1 / a) ^ 2 := by positivity
      linarith
    nlinarith⟩
  hL12_recip := ⟨1, by norm_num, fun a _ _ => by dsimp only; rw [sub_self, abs_zero]; positivity⟩
  hL22_var := ⟨1, by norm_num, fun a ha hae => by
    dsimp only
    obtain ⟨hℓ2, hq_pos⟩ := kuw_q_pos ha hae
    constructor
    · ring_nf; linarith
    · have : 0 ≤ 1 * (3 * a * Real.log (1 / a) - 2 * a * Real.log (Real.log (1 / a))) /
          Real.log (1 / a) ^ 2 := by positivity
      linarith⟩

/-- Concrete non-degenerate witness of `Onsager3x3System` with nonzero coupling
    `L12 = 1/2`, `L13 = 1/2`, `L23 = 1/4`, `γ = 1`.
    Realized by an explicit 2-port + 1-port coupled quadratic dissipation network. -/
noncomputable def onsager3x3Witness : Onsager3x3System where
  L11 := 2
  L12 := 1 / 2
  L13 := 1 / 2
  L22 := 3
  L23 := 1 / 4
  L33 := 3
  L11_0 := 2
  L22_0 := 2
  L23_0 := 0
  L33_0 := 2
  γ := 1
  hγ := by norm_num
  hL11 := by norm_num
  hL11_0 := by norm_num
  hL22 := by norm_num
  hL33 := by norm_num
  hdetM := by norm_num
  hschur := by unfold quadInv2; norm_num
  hL22_0 := by norm_num
  hL33_0 := by norm_num
  hdetM0 := by norm_num
  h_load_balance := fun ΔP ΔV Δμs => by
    let s := ΔV + Δμs
    refine ⟨(2 * ΔP + (1 / 2) * s) ^ 2 / 2,
            (23 / 8) * ΔV ^ 2 + (1 / 4) * ΔV * Δμs + (23 / 8) * Δμs ^ 2,
            -(1 / 4) * s * (2 * ΔP + (1 / 2) * s), ?_, ?_, ?_, ?_, ?_⟩
    · positivity
    · nlinarith [sq_nonneg (ΔV + Δμs), sq_nonneg (ΔV - Δμs)]
    · dsimp only [s]; ring
    · dsimp only [s]; ring
    · dsimp only [s]
      have h1 : (23 / 8 : ℝ) * ΔV ^ 2 + (1 / 4) * ΔV * Δμs + (23 / 8) * Δμs ^ 2 ≥
          (1 / 8) * (ΔV + Δμs) ^ 2 := by
        nlinarith [sq_nonneg (ΔV - Δμs), sq_nonneg (ΔV + Δμs)]
      have h2 : 0 ≤ (2 * ΔP + (1 / 2) * (ΔV + Δμs)) ^ 2 / 2 := by positivity
      nlinarith
  h_saddle_Mee := fun x1 x2 => by
    refine ⟨Unit,
      fun _ => 2 * x1 ^ 2 + 2 * x2 ^ 2,
      fun _ => x1 ^ 2 + (1 / 2) * x1 * x2 + x2 ^ 2,
      (), (), ?_, ?_, ?_, ?_, ?_⟩
    · intro _; refine ⟨by positivity, ?_, ?_⟩
      · nlinarith [sq_nonneg (x1 + x2)]
      · nlinarith [sq_nonneg (x1 - x2)]
    · ring
    · intro _; linarith
    · ring
    · intro _; linarith
  h_var_L11 := by
    refine ⟨ℝ, fun α u => α * u,
      fun u => 2 * u,
      fun u => 2 * u ^ 2,
      fun u => (2 * quadInv2 3 (1 / 4) 3 (1 / 2) (1 / 2) / (2 - quadInv2 3 (1 / 4) 3 (1 / 2) (1 / 2))) * u ^ 2,
      fun _ => 0,
      (2 - quadInv2 3 (1 / 4) 3 (1 / 2) (1 / 2)) / 2, 1, 1,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u
      have hq : quadInv2 3 (1 / 4) 3 (1 / 2) (1 / 2) = 2 / 13 := by unfold quadInv2; norm_num
      rw [hq]
      refine ⟨by positivity, by positivity, ?_⟩
      nlinarith [sq_nonneg u]
    · intro α u; constructor <;> ring
    · have hq : quadInv2 3 (1 / 4) 3 (1 / 2) (1 / 2) = 2 / 13 := by unfold quadInv2; norm_num
      rw [hq]; ring
    · intro u
      have hq : quadInv2 3 (1 / 4) 3 (1 / 2) (1 / 2) = 2 / 13 := by unfold quadInv2; norm_num
      rw [hq]
      nlinarith [sq_nonneg (u - 12 / 13)]
    · constructor <;> norm_num
    · ring
    · constructor <;> norm_num
    · intro u; nlinarith [sq_nonneg (u - 1)]

/-! ### Unit-Cube Helpers and Remaining Concrete Non-Vacuous Witnesses -/

/-- Open unit cube `(0, 1)^d ⊂ ℝ^d` used for concrete non-vacuous spatial witnesses. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Ioo (0 : ℝ) 1}

lemma unitCube_measurableSet (d : ℕ) : MeasurableSet (unitCube d) := by
  have heq : unitCube d = ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) => x i) ⁻¹' Set.Ioo 0 1 := by
    ext x; simp [unitCube]
  rw [heq]
  exact MeasurableSet.iInter fun i =>
    measurableSet_Ioo.preimage ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).measurable)

lemma volume_unitCube (d : ℕ) : volume (unitCube d) = 1 := by
  have hmp := PiLp.volume_preserving_toLp (Fin d)
  rw [← hmp.measure_preimage (unitCube_measurableSet d).nullMeasurableSet]
  have hpre : (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹' unitCube d =
      Set.univ.pi (fun _ : Fin d => Set.Ioo (0 : ℝ) 1) := by
    ext x; simp [unitCube]
  rw [hpre]
  change (Measure.pi fun _ : Fin d => (volume : Measure ℝ))
    (Set.univ.pi (fun _ : Fin d => Set.Ioo (0 : ℝ) 1)) = 1
  rw [Measure.pi_pi]
  simp [Real.volume_Ioo]

lemma integral_const_unitCube {d : ℕ} (c : ℝ) :
    ∫ _ in unitCube d, c = c := by
  rw [setIntegral_const, smul_eq_mul, Measure.real, volume_unitCube, ENNReal.toReal_one, one_mul]

lemma integrableOn_const_unitCube {d : ℕ} (c : ℝ) :
    IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) => c) (unitCube d) volume :=
  integrableOn_const (by rw [volume_unitCube]; exact ENNReal.one_ne_top)

/-- Concrete non-degenerate witness of `PNPStokesLoadState` on `(0, 1) ⊂ ℝ¹` with
    `ΔP = 1, ΔV = 1, Q = 1, I = 2, C_coup = -1`. -/
noncomputable def pnpStokesLoadStateWitness : PNPStokesLoadState 1 Unit (unitCube 1) where
  hΩ := unitCube_measurableSet 1
  μ := 1
  kBT := 1
  e := 1
  hμ := by norm_num
  hkBT := by norm_num
  he := by norm_num
  z := fun _ => 1
  D := fun _ => 1
  hD := fun _ => by norm_num
  c0 := fun _ _ => 1
  hc0 := fun _ _ _ => by norm_num
  u := fun _ => EuclideanSpace.single 0 1
  gradUNormSq := fun _ => 2
  hgradU_nn := fun _ _ => by norm_num
  gradMu := fun _ _ => EuclideanSpace.single 0 (-1)
  ΔP := 1
  ΔV := 1
  Q := 1
  I := 2
  Φ_visc := 2
  Φ_diff := 1
  C_coup := -1
  hint_gradU := integrableOn_const_unitCube 2
  hint_ug := fun _ => integrableOn_const_unitCube _
  hint_cug := fun _ => integrableOn_const_unitCube _
  hint_diff := fun _ => integrableOn_const_unitCube _
  hΦ_visc_def := by rw [integral_const_unitCube]; norm_num
  hΦ_diff_def := by
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
    have hnorm : ‖(EuclideanSpace.single (0 : Fin 1) (-1 : ℝ) : EuclideanSpace ℝ (Fin 1))‖ = 1 := by
      simp [PiLp.norm_single]
    simp only [hnorm, one_pow, mul_one, div_one]
    rw [integral_const_unitCube]
  hC_def := by
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
    have hinn : inner ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
        (EuclideanSpace.single (0 : Fin 1) (-1 : ℝ)) = -1 := by
      simp [EuclideanSpace.inner_single_left]
    simp only [hinn, one_mul]
    rw [integral_const_unitCube]
  h_stokes := by norm_num
  h_np := by norm_num
  h_div_ibp := fun _ => by
    have hinn : inner ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
        (EuclideanSpace.single (0 : Fin 1) (-1 : ℝ)) = -1 := by
      simp [EuclideanSpace.inner_single_left]
    simp only [hinn]
    rw [integral_const_unitCube]; norm_num

/-- Concrete non-degenerate witness of `StraightChannelData` on `(0, 1)²` with `L12 = 1 ≠ 0`. -/
noncomputable def straightChannelWitness : StraightChannelData Unit (unitCube 2) where
  hω := unitCube_measurableSet 2
  μ := 1
  kBT := 1
  e := 1
  hμ := by norm_num
  hkBT := by norm_num
  he := by norm_num
  z := fun _ => 1
  D := fun _ => 1
  hD := fun _ => by norm_num
  c0 := fun _ _ => 1
  hc0 := fun _ _ _ => by norm_num
  uP := fun _ => 1
  gradUP := fun _ => EuclideanSpace.single 0 1
  uEO := fun _ => 1
  gradUEO := fun _ => EuclideanSpace.single 0 1
  γ_asym := 1
  hγ_nn := by norm_num
  hint_σ := integrableOn_const_unitCube _
  hσ_pos := by
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
    norm_num [Measure.real, volume_unitCube]
  hint_gradUP := integrableOn_const_unitCube _
  hint_gradUEO := integrableOn_const_unitCube _
  hint_gradProd := integrableOn_const_unitCube _
  hint_ρuP := integrableOn_const_unitCube _
  hint_wt_uP := integrableOn_const_unitCube _
  hL11_pos := by
    have hnorm : ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      simp [PiLp.norm_single]
    simp only [hnorm, one_pow]
    rw [integral_const_unitCube]; norm_num
  h_reciprocity := by
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
    have hinn : inner ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 1 := by
      simp
    simp only [hinn, one_mul, integral_const_unitCube]
  h_rayleigh_uP := by
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
    have hnorm : ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      simp [PiLp.norm_single]
    simp only [hnorm, one_pow]
    norm_num [Measure.real, volume_unitCube]

/-- Concrete non-degenerate witness of `NavierSlip3DInputs` on `(0, 1)³` with nonzero
    `u₀`, `u_h`, and slip surface energy `surfUtNormSq = 1`. -/
noncomputable def navierSlip3DWitness : NavierSlip3DInputs 3 (unitCube 3) where
  hΩ := unitCube_measurableSet 3
  W_PB := fun _ => 1
  hW_nn := fun _ _ => by norm_num
  b := 1
  κ_max := 0
  hb := by norm_num
  hbκ := by norm_num
  Λ0_scal := 1
  hΛ0_nn := by norm_num
  S_eff := 1
  hSeff_nn := by norm_num
  u := fun _ => EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
  u0 := fun _ => EuclideanSpace.single 0 1
  uh := fun _ => EuclideanSpace.single 1 1
  hu_decomp := fun _ _ => rfl
  gradU0NormSq := fun _ => 1
  gradUhNormSq := fun _ => 1
  surfUtNormSq := 1
  hgradU0_nn := fun _ _ => by norm_num
  hgradUh_nn := fun _ _ => by norm_num
  hsurf_nn := by norm_num
  Φ_slip_dimless := 3
  hint_Wu := integrableOn_const_unitCube _
  hint_Wu0 := integrableOn_const_unitCube _
  hint_Wuh := integrableOn_const_unitCube _
  hint_Wcross := integrableOn_const_unitCube _
  hint_gradU0 := integrableOn_const_unitCube _
  hint_gradUh := integrableOn_const_unitCube _
  h_korn_slip := by rw [integral_const_unitCube]; norm_num
  h_rayleigh_u0 := by
    have hnorm : ‖(EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
      simp [PiLp.norm_single]
    simp only [hnorm, one_pow, one_mul, integral_const_unitCube, le_refl]
  h_green_uh := by
    have hnorm : ‖(EuclideanSpace.single (1 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
      simp [PiLp.norm_single]
    simp only [hnorm, one_pow, one_mul, integral_const_unitCube, le_refl]

/-- 1D Poincaré inequality on the unit cube `(0, 1)^{n+1}` along the first coordinate:
    for `u ∈ C¹` vanishing outside `(0, 1)^{n+1}`, `∫_{(0,1)^{n+1}} u² ≤ ∫_{(0,1)^{n+1}} ‖∇u‖²`. -/
private lemma poincare_unitCube_succ (n : ℕ) (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (hu : ContDiff ℝ 1 u) (h0 : ∀ x, x ∉ unitCube (n + 1) → u x = 0)
    (hi1 : IntegrableOn (fun x => (u x) ^ 2) (unitCube (n + 1)) volume)
    (hi2 : IntegrableOn (fun x => ‖fderiv ℝ u x‖ ^ 2) (unitCube (n + 1)) volume) :
    ∫ x in unitCube (n + 1), (u x) ^ 2 ≤ ∫ x in unitCube (n + 1), ‖fderiv ℝ u x‖ ^ 2 := by
  -- Transport integrals to ℝ × (Fin n → ℝ) via Fin.cons / MeasurableEquiv.toLp
  let e1 : (Fin (n + 1) → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (n + 1)) :=
    MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)
  let e2 : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm
  let e : ℝ × (Fin n → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (n + 1)) := e2.trans e1
  have hmp1 : MeasurePreserving e1 volume volume :=
    PiLp.volume_preserving_toLp (Fin (n + 1))
  have hmp2 : MeasurePreserving e2 (volume.prod volume) volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
  have hmp : MeasurePreserving e (volume.prod volume) volume := hmp1.comp hmp2
  let S : Set (ℝ × (Fin n → ℝ)) := Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ.pi (fun _ : Fin n => Set.Ioo (0 : ℝ) 1)
  have hS_meas : MeasurableSet S :=
    measurableSet_Ioo.prod (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)
  have hpre : e ⁻¹' unitCube (n + 1) = S := by
    ext ⟨t, y⟩
    simp only [Set.mem_preimage, unitCube, Set.mem_ofPred_eq, S, Set.mem_prod, Set.mem_pi,
      Set.mem_univ, forall_true_left, e, e1, e2, MeasurableEquiv.trans_apply]
    constructor
    · intro h
      refine ⟨?_, fun i => ?_⟩
      · simpa using h 0
      · simpa using h i.succ
    · rintro ⟨ht, hy⟩ j
      refine Fin.cases ?_ ?_ j
      · simpa using ht
      · intro i; simpa using hy i
  -- Pointwise 1D FTC + Cauchy-Schwarz on the fiber for any y ∈ (0,1)^n and t ∈ (0,1)
  have hpt : ∀ (t : ℝ) (y : Fin n → ℝ), t ∈ Set.Ioo (0 : ℝ) 1 →
      (u (e (t, y))) ^ 2 ≤ ∫ s in (0 : ℝ)..1, ‖fderiv ℝ u (e (s, y))‖ ^ 2 := by
    intro t y ht
    let γ : ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun s => e (s, y)
    have hγ_eq : ∀ s : ℝ, γ s = γ 0 + s • EuclideanSpace.single 0 1 := by
      intro s
      ext j
      refine Fin.cases ?_ ?_ j
      · simp [γ, e, e1, e2]
      · intro i; simp [γ, e, e1, e2]
    have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (EuclideanSpace.single 0 1) s := by
      intro s
      have hγ_fun : γ = fun r : ℝ => γ 0 + r • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) :=
        funext hγ_eq
      rw [hγ_fun]
      have hlin : HasDerivAt (fun r : ℝ => γ 0 + r • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ))
          ((1 : ℝ) • EuclideanSpace.single 0 1) s :=
        ((hasDerivAt_id s).smul_const _).const_add (γ 0)
      simpa [one_smul] using hlin
    let g : ℝ → ℝ := fun s => u (γ s)
    let dg : ℝ → ℝ := fun s => (fderiv ℝ u (γ s)) (EuclideanSpace.single 0 1)
    have hg_deriv : ∀ s : ℝ, HasDerivAt g (dg s) s := fun s =>
      ((hu.differentiable (by norm_num) (γ s)).hasFDerivAt).comp_hasDerivAt s (hγ_deriv s)
    have hg0 : g 0 = 0 := by
      apply h0
      intro hmem
      have h0mem := hmem 0
      simp [γ, e, e1, e2] at h0mem
    have hγ_cont : Continuous γ := by
      have : γ = fun s => γ 0 + s • EuclideanSpace.single 0 1 := funext hγ_eq
      rw [this]; fun_prop
    have hdg_cont : Continuous dg := by
      have h1 : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by norm_num)
      exact (h1.comp hγ_cont).clm_apply continuous_const
    have hftc : g t = ∫ s in (0 : ℝ)..t, dg s := by
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hg_deriv s)
        (hdg_cont.intervalIntegrable 0 t)
      linarith
    have hdg_le : ∀ s, (dg s) ^ 2 ≤ ‖fderiv ℝ u (γ s)‖ ^ 2 := by
      intro s
      have h1 : |dg s| ≤ ‖fderiv ℝ u (γ s)‖ := by
        have hnorm : ‖(EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) :
            EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := by simp [PiLp.norm_single]
        calc |dg s| = ‖(fderiv ℝ u (γ s)) (EuclideanSpace.single 0 1)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖fderiv ℝ u (γ s)‖ * ‖EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ = ‖fderiv ℝ u (γ s)‖ := by rw [hnorm, mul_one]
      rw [← sq_abs (dg s)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hcs : (∫ s in (0 : ℝ)..t, dg s) ^ 2 ≤ t * ∫ s in (0 : ℝ)..t, (dg s) ^ 2 := by
      have hnn : ∀ c : ℝ, 0 ≤ ∫ s in (0 : ℝ)..t, (dg s - c) ^ 2 := fun c =>
        intervalIntegral.integral_nonneg (le_of_lt ht.1) fun s _ => sq_nonneg _
      have hexp : ∀ c : ℝ, ∫ s in (0 : ℝ)..t, (dg s - c) ^ 2 =
          (∫ s in (0 : ℝ)..t, (dg s) ^ 2) - 2 * c * (∫ s in (0 : ℝ)..t, dg s) + c ^ 2 * t := by
        intro c
        have hi_sq : IntervalIntegrable (fun s => (dg s) ^ 2) volume 0 t :=
          (hdg_cont.pow 2).intervalIntegrable 0 t
        have hi_dg : IntervalIntegrable dg volume 0 t := hdg_cont.intervalIntegrable 0 t
        have hi_c : IntervalIntegrable (fun _ => c ^ 2) volume 0 t :=
          continuous_const.intervalIntegrable 0 t
        have hrew : (fun s => (dg s - c) ^ 2) = fun s => ((dg s) ^ 2 - (2 * c) * dg s) + c ^ 2 := by
          ext s; ring
        rw [hrew, intervalIntegral.integral_add (hi_sq.sub (hi_dg.const_mul _)) hi_c,
            intervalIntegral.integral_sub hi_sq (hi_dg.const_mul _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
        simp [smul_eq_mul]; ring
      have h0' := hnn ((∫ s in (0 : ℝ)..t, dg s) / t)
      rw [hexp] at h0'
      have htne : t ≠ 0 := ne_of_gt ht.1
      have hsimp : (∫ s in (0 : ℝ)..t, (dg s) ^ 2) -
          2 * ((∫ s in (0 : ℝ)..t, dg s) / t) * (∫ s in (0 : ℝ)..t, dg s) +
          ((∫ s in (0 : ℝ)..t, dg s) / t) ^ 2 * t =
          (∫ s in (0 : ℝ)..t, (dg s) ^ 2) - (∫ s in (0 : ℝ)..t, dg s) ^ 2 / t := by
        field_simp [htne]; ring
      rw [hsimp] at h0'
      have : (∫ s in (0 : ℝ)..t, dg s) ^ 2 / t ≤ ∫ s in (0 : ℝ)..t, (dg s) ^ 2 := by linarith
      rwa [div_le_iff₀ ht.1, mul_comm] at this
    have hmono1 : ∫ s in (0 : ℝ)..t, (dg s) ^ 2 ≤ ∫ s in (0 : ℝ)..t, ‖fderiv ℝ u (γ s)‖ ^ 2 :=
      intervalIntegral.integral_mono_on (le_of_lt ht.1)
        ((hdg_cont.pow 2).intervalIntegrable 0 t)
        ((((hu.continuous_fderiv (by norm_num)).comp hγ_cont).norm.pow 2).intervalIntegrable 0 t)
        fun s _ => hdg_le s
    have hmono2 : ∫ s in (0 : ℝ)..t, ‖fderiv ℝ u (γ s)‖ ^ 2 ≤
        ∫ s in (0 : ℝ)..1, ‖fderiv ℝ u (γ s)‖ ^ 2 := by
      have hint : IntervalIntegrable (fun s => ‖fderiv ℝ u (γ s)‖ ^ 2) volume t 1 :=
        (((hu.continuous_fderiv (by norm_num)).comp hγ_cont).norm.pow 2).intervalIntegrable t 1
      have hint0 : IntervalIntegrable (fun s => ‖fderiv ℝ u (γ s)‖ ^ 2) volume 0 t :=
        (((hu.continuous_fderiv (by norm_num)).comp hγ_cont).norm.pow 2).intervalIntegrable 0 t
      have hadd := intervalIntegral.integral_add_adjacent_intervals hint0 hint
      have hnn : 0 ≤ ∫ s in t..1, ‖fderiv ℝ u (γ s)‖ ^ 2 :=
        intervalIntegral.integral_nonneg (le_of_lt ht.2) fun _ _ => sq_nonneg _
      linarith
    have hnn_tot : 0 ≤ ∫ s in (0 : ℝ)..1, ‖fderiv ℝ u (γ s)‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
    change (g t) ^ 2 ≤ _
    rw [hftc]
    calc (∫ s in (0 : ℝ)..t, dg s) ^ 2
        ≤ t * ∫ s in (0 : ℝ)..t, (dg s) ^ 2 := hcs
      _ ≤ t * ∫ s in (0 : ℝ)..1, ‖fderiv ℝ u (γ s)‖ ^ 2 := by
          exact mul_le_mul_of_nonneg_left (le_trans hmono1 hmono2) (le_of_lt ht.1)
      _ ≤ 1 * ∫ s in (0 : ℝ)..1, ‖fderiv ℝ u (γ s)‖ ^ 2 := by
          exact mul_le_mul_of_nonneg_right (le_of_lt ht.2) hnn_tot
      _ = ∫ s in (0 : ℝ)..1, ‖fderiv ℝ u (γ s)‖ ^ 2 := one_mul _
  -- Rewrite both sides on S = (0,1) × (0,1)^n via hmp and Fubini
  have hLHS : ∫ x in unitCube (n + 1), (u x) ^ 2 = ∫ p in S, (u (e p)) ^ 2 := by
    rw [← hpre]
    exact (hmp.setIntegral_preimage_emb e.measurableEmbedding (fun x => (u x) ^ 2) (unitCube (n + 1))).symm
  have hRHS : ∫ x in unitCube (n + 1), ‖fderiv ℝ u x‖ ^ 2 = ∫ p in S, ‖fderiv ℝ u (e p)‖ ^ 2 := by
    rw [← hpre]
    exact (hmp.setIntegral_preimage_emb e.measurableEmbedding (fun x => ‖fderiv ℝ u x‖ ^ 2) (unitCube (n + 1))).symm
  rw [hLHS, hRHS]
  let I : Set ℝ := Set.Ioo (0 : ℝ) 1
  let Q : Set (Fin n → ℝ) := Set.univ.pi (fun _ : Fin n => Set.Ioo (0 : ℝ) 1)
  have hi1' : IntegrableOn (fun p : ℝ × (Fin n → ℝ) => (u (e p)) ^ 2) S (volume.prod volume) := by
    rw [← hpre]
    exact (hmp.integrableOn_comp_preimage e.measurableEmbedding).mpr hi1
  have hi2' : IntegrableOn (fun p : ℝ × (Fin n → ℝ) => ‖fderiv ℝ u (e p)‖ ^ 2) S (volume.prod volume) := by
    rw [← hpre]
    exact (hmp.integrableOn_comp_preimage e.measurableEmbedding).mpr hi2
  -- Use integral_prod_symm to integrate t first, then y
  have hrest : (volume.prod volume).restrict S = (volume.restrict I).prod (volume.restrict Q) :=
    (Measure.prod_restrict I Q).symm
  have hprod1 : ∫ p in S, (u (e p)) ^ 2 = ∫ y in Q, ∫ t in I, (u (e (t, y))) ^ 2 := by
    change ∫ p, (u (e p)) ^ 2 ∂((volume.prod volume).restrict S) = _
    rw [hrest, MeasureTheory.integral_prod_symm _ (by rwa [← hrest])]
  have hprod2 : ∫ p in S, ‖fderiv ℝ u (e p)‖ ^ 2 = ∫ y in Q, ∫ t in I, ‖fderiv ℝ u (e (t, y))‖ ^ 2 := by
    change ∫ p, ‖fderiv ℝ u (e p)‖ ^ 2 ∂((volume.prod volume).restrict S) = _
    rw [hrest, MeasureTheory.integral_prod_symm _ (by rwa [← hrest])]
  rw [hprod1, hprod2]
  have hint1_y : Integrable (fun y => ∫ t in I, (u (e (t, y))) ^ 2) (volume.restrict Q) :=
    (show Integrable (fun p => (u (e p)) ^ 2) ((volume.restrict I).prod (volume.restrict Q))
      by rwa [← hrest]).integral_prod_right
  have hint2_y : Integrable (fun y => ∫ t in I, ‖fderiv ℝ u (e (t, y))‖ ^ 2) (volume.restrict Q) :=
    (show Integrable (fun p => ‖fderiv ℝ u (e p)‖ ^ 2) ((volume.restrict I).prod (volume.restrict Q))
      by rwa [← hrest]).integral_prod_right
  refine MeasureTheory.integral_mono hint1_y hint2_y fun y => ?_
  have hconv : ∫ t in I, ‖fderiv ℝ u (e (t, y))‖ ^ 2 = ∫ s in (0 : ℝ)..1, ‖fderiv ℝ u (e (s, y))‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hcont_t : Continuous (fun t : ℝ => (u (e (t, y))) ^ 2) := by
    have hγ_cont : Continuous (fun t : ℝ => e (t, y)) := by
      have : (fun t : ℝ => e (t, y)) = fun t => e (0, y) + t • EuclideanSpace.single 0 1 := by
        ext t j
        refine Fin.cases ?_ ?_ j
        · simp [e, e1, e2]
        · intro i; simp [e, e1, e2]
      rw [this]; fun_prop
    exact (hu.continuous.comp hγ_cont).pow 2
  have hint_t : IntegrableOn (fun t : ℝ => (u (e (t, y))) ^ 2) I volume :=
    (hcont_t.continuousOn.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hconst_int : IntegrableOn (fun _ : ℝ => ∫ s in (0 : ℝ)..1, ‖fderiv ℝ u (e (s, y))‖ ^ 2) I volume :=
    integrableOn_const (by simp [I, Real.volume_Ioo])
  calc ∫ t in I, (u (e (t, y))) ^ 2
      ≤ ∫ _ in I, ∫ s in (0 : ℝ)..1, ‖fderiv ℝ u (e (s, y))‖ ^ 2 :=
        MeasureTheory.setIntegral_mono_on hint_t hconst_int measurableSet_Ioo fun t ht => hpt t y ht
    _ = ∫ s in (0 : ℝ)..1, ‖fderiv ℝ u (e (s, y))‖ ^ 2 := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo]; norm_num
    _ = ∫ t in I, ‖fderiv ℝ u (e (t, y))‖ ^ 2 := hconv.symm

/-- Concrete non-vacuous witness of `Conformal2DInputs` on `(0, 1)²` (`M_distort = 2`). -/
noncomputable def conformal2DWitness : Conformal2DInputs (unitCube 2) where
  hω := unitCube_measurableSet 2
  v_max := fun _ => 0
  gradVmaxNormSq := fun _ => 0
  M_distort := 2
  hM_nn := by norm_num
  h_bieberbach := fun _ _ => by norm_num
  h_mckean := fun u hu h0 hi1 hi2 => by
    simp only [Real.exp_zero, one_mul] at hi1 ⊢
    have h1 := poincare_unitCube_succ 1 u hu h0 hi1 hi2
    have hnn : 0 ≤ ∫ x in unitCube 2, ‖fderiv ℝ u x‖ ^ 2 :=
      MeasureTheory.setIntegral_nonneg (unitCube_measurableSet 2) fun _ _ => sq_nonneg _
    linarith

/-- Concrete non-vacuous witness of `Superharmonic3DInputs` on `(0, 1)³` with `C3 = 1`
    (proving `h_ko_strict` by comparison with the elementary subsolution `U(r) = r²`). -/
noncomputable def superharmonic3DWitness : Superharmonic3DInputs (unitCube 3) where
  hΩ := unitCube_measurableSet 3
  d_wall := fun _ => 1
  hd_pos := fun _ _ => by norm_num
  C3 := 1
  hC3_pos := by norm_num
  h_ko_strict := fun W dW hW0 hdW0 hW_deriv h0_d2 h_ode h_blow => by
    -- Elementary comparison with U(r) = r² (Δ_{3D} U = 6 > e ≥ e^{r²} on [0, 1])
    by_contra hle
    have hW0_le : W 0 ≤ 0 := by
      by_contra hpos
      have : (1 : ℝ) < Real.exp (W 0) := by
        simpa [Real.exp_zero] using Real.exp_lt_exp.mpr (not_le.mp hpos)
      exact hle this
    -- Find b ∈ (0, 1) where W(b) > 1 (so f(b) = b² - W(b) < 0)
    have hev : ∀ᶠ r in nhdsWithin (1 : ℝ) (Set.Iio 1), (2 : ℝ) < W r :=
      h_blow.eventually (Filter.eventually_gt_atTop 2)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ_pos, hδ⟩ := hev
    set b := max (1 / 2 : ℝ) (1 - δ / 2)
    have hb_pos : 0 < b := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hb_lt1 : b < 1 := max_lt (by norm_num) (by linarith)
    have hWb : 2 < W b := by
      apply hδ
      · rw [Real.dist_eq, abs_lt]
        have : 1 - δ / 2 ≤ b := le_max_right _ _
        constructor <;> linarith
      · exact hb_lt1
    let f : ℝ → ℝ := fun r => r ^ 2 - W r
    have hf_cont : ContinuousOn f (Set.Icc 0 b) := by
      intro r hr
      have hWr : ContinuousWithinAt W (Set.Icc 0 b) r := by
        rcases eq_or_lt_of_le hr.1 with rfl | hrpos
        · exact hW0.mono fun x hx => hx.1
        · exact (hW_deriv r ⟨hr.1, lt_of_le_of_lt hr.2 hb_lt1⟩).continuousAt.continuousWithinAt
      exact (continuous_pow 2).continuousWithinAt.sub hWr
    obtain ⟨r0, hr0_mem, hr0_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_refl 0, le_of_lt hb_pos⟩ hf_cont
    have hf0_nn : 0 ≤ f 0 := by simp [f]; linarith
    have hfr0_nn : 0 ≤ f r0 := le_trans hf0_nn (hr0_max ⟨le_refl 0, le_of_lt hb_pos⟩)
    have hr0_lt_b : r0 < b := by
      by_contra hge
      have heq : r0 = b := le_antisymm hr0_mem.2 (not_lt.mp hge)
      rw [heq] at hfr0_nn
      have : b ^ 2 < 1 := by nlinarith
      simp only [f] at hfr0_nn; linarith
    have hWr0_le : W r0 ≤ r0 ^ 2 := by simp only [f] at hfr0_nn; linarith
    have hexp_le : Real.exp (W r0) ≤ Real.exp 1 :=
      Real.exp_le_exp.mpr (le_trans hWr0_le (by nlinarith [hr0_mem.1, lt_trans hr0_lt_b hb_lt1]))
    have he_lt5 : Real.exp 1 ≤ 4 := by
      have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
      have h2 : Real.exp (1 / 2) ≤ 2 := by
        have hprod : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by
          rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 / 2)]
      have h3 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2)]
    -- Helper: if f'(r0) = 0 and f''(r0) > 0, then f(r) > f(r0) for some r ∈ (r0, b)
    have hsecond_deriv_le : ∀ (df0 d2f0 : ℝ),
        HasDerivAt f 0 r0 →
        (∀ r ∈ Set.Icc r0 b, HasDerivAt f (2 * r - dW r) r) →
        HasDerivAt (fun r => 2 * r - dW r) d2f0 r0 →
        d2f0 ≤ 0 := by
      intro _ d2f0 _ hdf hdd
      by_contra hgt
      have hd2_pos : 0 < d2f0 := not_le.mp hgt
      -- Since (2r - dW r) has positive derivative at r0 and vanishes at r0,
      -- it is strictly positive on some (r0, r1) ⊂ (r0, b)
      have h0val : 2 * r0 - dW r0 = 0 := by
        have h1 := hdf r0 ⟨le_refl r0, le_of_lt hr0_lt_b⟩
        exact h1.unique ‹HasDerivAt f 0 r0›
      have hlim := hdd.tendsto_slope_zero_right
      rw [h0val] at hlim
      have hev' : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), (0 : ℝ) < t⁻¹ * (2 * (r0 + t) - dW (r0 + t)) := by
        simpa [slope_def_field, sub_zero] using hlim.eventually (Ioi_mem_nhds hd2_pos)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev'
      obtain ⟨ε, hε_pos, hε⟩ := hev'
      set r1 := min b (r0 + ε / 2)
      have hr0_lt_r1 : r0 < r1 := lt_min hr0_lt_b (by linarith)
      have hpos_on : ∀ r ∈ Set.Ioo r0 r1, 0 < 2 * r - dW r := by
        intro r hr
        have ht_pos : 0 < r - r0 := by linarith [hr.1]
        have h1 : 0 < (r - r0)⁻¹ * (2 * (r0 + (r - r0)) - dW (r0 + (r - r0))) := by
          apply hε
          · rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
            have : r ≤ r0 + ε / 2 := le_trans (le_of_lt hr.2) (min_le_right _ _)
            linarith
          · exact ht_pos
        rw [add_sub_cancel] at h1
        exact (mul_pos_iff_of_pos_left (inv_pos.mpr ht_pos)).mp h1
      have hdiff_on : ∀ r ∈ Set.Ioo r0 r1, HasDerivAt f (2 * r - dW r) r := fun r hr =>
        hdf r ⟨le_of_lt hr.1, le_trans (le_of_lt hr.2) (min_le_left _ _)⟩
      have hcont_on : ContinuousOn f (Set.Icc r0 r1) :=
        hf_cont.mono (Set.Icc_subset_Icc hr0_mem.1 (min_le_left _ _))
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f (fun r => 2 * r - dW r)
        hr0_lt_r1 hcont_on hdiff_on
      have hpos_c : 0 < 2 * c - dW c := hpos_on c hc_mem
      have hfr1_gt : f r0 < f r1 := by
        rw [hc_eq, lt_div_iff₀ (by linarith : 0 < r1 - r0), zero_mul] at hpos_c
        linarith
      have hfr1_le : f r1 ≤ f r0 := hr0_max ⟨le_trans hr0_mem.1 (le_of_lt hr0_lt_r1), min_le_left _ _⟩
      linarith
    have hdf_all : ∀ r ∈ Set.Icc r0 b, HasDerivAt f (2 * r - dW r) r := fun r hr => by
      have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
        simpa using hasDerivAt_pow 2 r
      exact h1.sub (hW_deriv r ⟨le_trans hr0_mem.1 hr.1, lt_of_le_of_lt hr.2 hb_lt1⟩)
    rcases eq_or_lt_of_le hr0_mem.1 with h0eq | hr0_pos
    · subst h0eq
      obtain ⟨d2W0, hd2W0, h3d2⟩ := h0_d2
      have hdf0 : HasDerivAt f 0 0 := by
        have := hdf_all 0 ⟨le_refl 0, le_of_lt hb_pos⟩
        simpa [hdW0] using this
      have hdd0 : HasDerivAt (fun r : ℝ => 2 * r - dW r) (2 - d2W0) 0 := by
        have h2 : HasDerivAt (fun r : ℝ => 2 * r) 2 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
        exact h2.sub hd2W0
      have hle0 : 2 - d2W0 ≤ 0 := hsecond_deriv_le 0 (2 - d2W0) hdf0 hdf_all hdd0
      have hW0_exp : Real.exp (W 0) ≤ 1 := by
        simpa [Real.exp_zero] using Real.exp_le_exp.mpr hW0_le
      linarith
    · -- Interior maximum r0 ∈ (0, b)
      have hlocmax : IsLocalMax f r0 := by
        filter_upwards [Ioo_mem_nhds hr0_pos hr0_lt_b] with r hr
        exact hr0_max ⟨le_of_lt hr.1, le_of_lt hr.2⟩
      have hdf_r0 : HasDerivAt f (2 * r0 - dW r0) r0 := hdf_all r0 ⟨le_refl r0, le_of_lt hr0_lt_b⟩
      have h0val : 2 * r0 - dW r0 = 0 := hlocmax.hasDerivAt_eq_zero hdf_r0
      rw [h0val] at hdf_r0
      obtain ⟨d2W, hd2W, hode_r0⟩ := h_ode r0 ⟨hr0_pos, lt_trans hr0_lt_b hb_lt1⟩
      have hdd : HasDerivAt (fun r : ℝ => 2 * r - dW r) (2 - d2W) r0 := by
        have h2 : HasDerivAt (fun r : ℝ => 2 * r) 2 r0 := by
          simpa using (hasDerivAt_id r0).const_mul (2 : ℝ)
        exact h2.sub hd2W
      have hle0 : 2 - d2W ≤ 0 := hsecond_deriv_le 0 (2 - d2W) hdf_r0 hdf_all hdd
      have hdW_eq : dW r0 = 2 * r0 := by linarith
      rw [hdW_eq] at hode_r0
      have h2r : 2 / r0 * (2 * r0) = 4 := by field_simp [ne_of_gt hr0_pos]; ring
      linarith
  h_hardy_3d := fun u hu h0 hi1 hi2 => by
    simp only [one_pow, div_one] at hi1 ⊢
    have hcomp_cont : ∀ j : Fin 3, ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 3) => u x j) := fun j =>
      show ContDiff ℝ 1 ((EuclideanSpace.proj j) ∘ u) from (EuclideanSpace.proj j).contDiff.comp hu
    have hcomp_zero : ∀ j : Fin 3, ∀ x, x ∉ unitCube 3 → u x j = 0 := fun j x hx => by
      rw [h0 x hx]; simp
    have hnorm_eq : ∀ x, ‖u x‖ ^ 2 = ∑ j : Fin 3, (u x j) ^ 2 := fun x => by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    have hi1_j : ∀ j : Fin 3, IntegrableOn (fun x => (u x j) ^ 2) (unitCube 3) volume := fun j =>
      hi1.mono' (((hcomp_cont j).continuous.pow 2).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (sq_nonneg _), hnorm_eq]
          exact Finset.single_le_sum (f := fun k : Fin 3 => (u x k) ^ 2)
            (fun k _ => sq_nonneg _) (Finset.mem_univ j))
    have hi2_j : ∀ j : Fin 3,
        IntegrableOn (fun x => ‖fderiv ℝ (fun y => u y j) x‖ ^ 2) (unitCube 3) volume := fun j =>
      hi2.mono' ((((hcomp_cont j).continuous_fderiv (by norm_num)).norm.pow 2).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact Finset.single_le_sum (f := fun k : Fin 3 => ‖fderiv ℝ (fun y => u y k) x‖ ^ 2)
            (fun k _ => sq_nonneg _) (Finset.mem_univ j))
    have hsum_lhs : ∫ x in unitCube 3, ‖u x‖ ^ 2 =
        ∑ j : Fin 3, ∫ x in unitCube 3, (u x j) ^ 2 := by
      simp_rw [hnorm_eq, Fin.sum_univ_three]
      have h01 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) => (u x 0) ^ 2 + (u x 1) ^ 2)
          (unitCube 3) volume := (hi1_j 0).add (hi1_j 1)
      rw [MeasureTheory.integral_add h01 (hi1_j 2), MeasureTheory.integral_add (hi1_j 0) (hi1_j 1)]
    have hsum_rhs : ∫ x in unitCube 3, vecGradNormSq u x =
        ∑ j : Fin 3, ∫ x in unitCube 3, ‖fderiv ℝ (fun y => u y j) x‖ ^ 2 := by
      unfold vecGradNormSq
      simp_rw [Fin.sum_univ_three]
      have h01 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) =>
          ‖fderiv ℝ (fun y => u y 0) x‖ ^ 2 + ‖fderiv ℝ (fun y => u y 1) x‖ ^ 2)
          (unitCube 3) volume := (hi2_j 0).add (hi2_j 1)
      rw [MeasureTheory.integral_add h01 (hi2_j 2), MeasureTheory.integral_add (hi2_j 0) (hi2_j 1)]
    rw [hsum_lhs, hsum_rhs]
    have hle : ∑ j : Fin 3, ∫ x in unitCube 3, (u x j) ^ 2 ≤
        ∑ j : Fin 3, ∫ x in unitCube 3, ‖fderiv ℝ (fun y => u y j) x‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      exact poincare_unitCube_succ 2 (fun x => u x j) (hcomp_cont j) (hcomp_zero j)
        (hi1_j j) (hi2_j j)
    have hnn : 0 ≤ ∑ j : Fin 3, ∫ x in unitCube 3, ‖fderiv ℝ (fun y => u y j) x‖ ^ 2 :=
      Finset.sum_nonneg fun j _ =>
        MeasureTheory.setIntegral_nonneg (unitCube_measurableSet 3) fun _ _ => sq_nonneg _
    linarith

end ElectrokineticTransportLaw.Examples.Witnesses
