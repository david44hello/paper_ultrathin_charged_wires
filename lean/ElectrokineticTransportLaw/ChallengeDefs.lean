-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ElectrokineticTransportLaw.RadialDefs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Core Definitions and Typed Input Structures (Version 1)

Definitions and typed input structures used by the 13 formal theorems covering
Version 1 of *Ultrathin Charged Wires Break the Pressure-to-Electricity Efficiency
Ceiling of Straight No-Slip Pores* (`david44hello/paper_ultrathin_charged_wires`, `v1`):
* Theorem 1 (`thm:master`) & Corollary 1 (`cor:straight_asym`)
* Theorem 2 (`thm:enclosed`): Parts (a), (b), and (c)
* Theorem 3 (`thm:escape`): Parts (a1)–(a4) and (b)
* Theorem 4 (`thm:slip_steric`): Parts (a) and (b)
* Theorem 5 (`thm:onsager3x3`): 3×3 Onsager matrix, Löwner sandwich, and electroviscous laws

No tactics appear inside definitions or theorem types. Theorems 2(c), 3(a1), 3(a2),
3(a4), the 1D slip attainment part of Theorem 4(a), and the 1D steric parts of Theorem 4(b)
use no external structures. For the 2D/3D PDE and variational results (Theorems 1,
Corollary 1, 2(a), 2(b), 3(a3), 3(b), 4(a) Part 1, and 5), the structures below package
the paper's weak-form balances, conformal/Keller–Osserman/Kato comparisons, Hardy/McKean
estimates, Troyanov/Kuwabara transport asymptotics, curved-wall Korn/Green trace bounds,
and `γ`-controlled saddle/open-port variational characterizations as explicit typed
hypotheses rather than deriving them from 3D Sobolev PDE theory in Lean. Every structure
has a concrete compiled non-vacuous witness in `ElectrokineticTransportLaw.Examples.Witnesses`.
-/

@[expose] public section

namespace ElectrokineticTransportLaw

open MeasureTheory Filter Topology

/-! ## 1. Universal Dimensionless Figures of Merit & Electrolyte Parameters -/

/-- Two-port electrokinetic figure of merit `β_EK = L₁₂² / (L₁₁ L₂₂ - L₁₂²)`. -/
noncomputable def betaEK (L11 L12 L22 : ℝ) : ℝ :=
  L12 ^ 2 / (L11 * L22 - L12 ^ 2)

/-- Migration-only figure of merit `β_migr = L₁₂² / (L₁₁ L₂₂^migr)`. -/
noncomputable def betaMigr (L11 L12 L22_migr : ℝ) : ℝ :=
  L12 ^ 2 / (L11 * L22_migr)

/-- Bulk electrolyte parameter `m = 2 ε (k_B T / e)² / (μ D)`. -/
noncomputable def mElectrolyte (ε kBT e μ D : ℝ) : ℝ :=
  2 * ε * (kBT / e) ^ 2 / (μ * D)

/-- Ambipolar harmonic-mean diffusivity `D_amb = 2 D_+ D_- / (D_+ + D_-)`. -/
noncomputable def Damb (Dp Dm : ℝ) : ℝ :=
  2 * Dp * Dm / (Dp + Dm)

/-- Symmetric `z:z` Poisson–Boltzmann weight `W_PB(x) = 2 κ² (cosh(z ψ(x)) - 1)`. -/
noncomputable def W_PB_sym {α : Type*} (κ z : ℝ) (ψ : α → ℝ) (x : α) : ℝ :=
  2 * κ ^ 2 * (Real.cosh (z * ψ x) - 1)

/-- Counter-ion-only Poisson–Boltzmann weight `W_PB(x) = exp(v(x))`. -/
noncomputable def W_PB_ctr {α : Type*} (v : α → ℝ) (x : α) : ℝ :=
  Real.exp (v x)

/-- Symmetric `z:z` electrolyte parameters `(R-Sym)` (eq. (3)). -/
structure SymElectrolyteParams where
  ε : ℝ
  kBT : ℝ
  e : ℝ
  μ : ℝ
  z : ℝ
  c_inf : ℝ
  Dp : ℝ
  Dm : ℝ
  κ : ℝ
  hε : 0 < ε
  hkBT : 0 < kBT
  he : 0 < e
  hμ : 0 < μ
  hz : 0 < z
  hc_inf : 0 < c_inf
  hDp : 0 < Dp
  hDm : 0 < Dm
  hκ : 0 < κ
  hκ_sq : κ ^ 2 = 2 * z ^ 2 * e ^ 2 * c_inf / (ε * kBT)

/-- Ambipolar electrolyte number `m_amb = 2 ε (k_B T / e)² / (μ D_amb)` in `(R-Sym)`. -/
noncomputable def SymElectrolyteParams.mAmb (P : SymElectrolyteParams) : ℝ :=
  mElectrolyte P.ε P.kBT P.e P.μ (Damb P.Dp P.Dm)

/-- Counter-ion-only electrolyte parameters `(R-Ctr)` (eq. (4)). -/
structure CtrElectrolyteParams where
  ε : ℝ
  kBT : ℝ
  e : ℝ
  μ : ℝ
  z_c : ℝ
  D_c : ℝ
  hε : 0 < ε
  hkBT : 0 < kBT
  he : 0 < e
  hμ : 0 < μ
  hz_c : 0 < z_c
  hD_c : 0 < D_c

/-- Counter-ion electrolyte number `m = 2 ε (k_B T / e)² / (μ D_c)` in `(R-Ctr)`. -/
noncomputable def CtrElectrolyteParams.mVal (P : CtrElectrolyteParams) : ℝ :=
  mElectrolyte P.ε P.kBT P.e P.μ P.D_c

/-! ## 2. Theorem 1 & Corollary 1: 3D Linearized PNP–Stokes & Straight-Channel Data -/

/-- A single-load steady 3D linearized PNP–Stokes transport state on a measurable domain
    `Ω ⊆ ℝ^d` at imposed drops `(ΔP, ΔV)` with `Δμ_s = 0`.
    The three load-wise balances (`h_stokes`, `h_np`, `h_div_ibp`) package the paper's
    weak-form Stokes, Nernst–Planck, and port-integration balances (motivated by Looker &
    Carnie 2006, Transp. Porous Media 65:107–131; Allaire, Mikelić & Piatnitski 2010,
    J. Math. Phys. 51:123103). Bulk-salt cancellation, L² Cauchy–Schwarz, and efficiency
    maximization are proved in Lean from these balances. -/
structure PNPStokesLoadState (d : ℕ) (ι : Type*) [Fintype ι]
    (Ω : Set (EuclideanSpace ℝ (Fin d))) where
  hΩ : MeasurableSet Ω
  μ : ℝ
  kBT : ℝ
  e : ℝ
  hμ : 0 < μ
  hkBT : 0 < kBT
  he : 0 < e
  z : ι → ℝ
  D : ι → ℝ
  hD : ∀ i, 0 < D i
  c0 : ι → EuclideanSpace ℝ (Fin d) → ℝ
  hc0 : ∀ i x, x ∈ Ω → 0 < c0 i x
  u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  gradUNormSq : EuclideanSpace ℝ (Fin d) → ℝ
  hgradU_nn : ∀ x, x ∈ Ω → 0 ≤ gradUNormSq x
  gradMu : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  ΔP : ℝ
  ΔV : ℝ
  Q : ℝ
  I : ℝ
  Φ_visc : ℝ
  Φ_diff : ℝ
  C_coup : ℝ
  hint_gradU : IntegrableOn gradUNormSq Ω volume
  hint_ug : ∀ i, IntegrableOn (fun x => inner ℝ (u x) (gradMu i x)) Ω volume
  hint_cug : ∀ i, IntegrableOn (fun x => c0 i x * inner ℝ (u x) (gradMu i x)) Ω volume
  hint_diff : ∀ i, IntegrableOn (fun x => (D i * c0 i x / kBT) * ‖gradMu i x‖ ^ 2) Ω volume
  hΦ_visc_def : Φ_visc = μ * ∫ x in Ω, gradUNormSq x
  hΦ_diff_def : Φ_diff = ∑ i, ∫ x in Ω, (D i * c0 i x / kBT) * ‖gradMu i x‖ ^ 2
  hC_def : C_coup = ∑ i, ∫ x in Ω, c0 i x * inner ℝ (u x) (gradMu i x)
  h_stokes : Φ_visc = Q * ΔP - C_coup
  h_np : Φ_diff = C_coup + I * ΔV
  h_div_ibp : ∀ i, ∫ x in Ω, inner ℝ (u x) (gradMu i x) = -Q * (z i * e * ΔV)

/-- Symmetric positive-definite 2×2 Onsager conductance matrix `L^{(2)}` for Theorem 1. -/
structure Onsager2x2 where
  L11 : ℝ
  L12 : ℝ
  L22 : ℝ
  hL11 : 0 < L11
  hL22 : 0 < L22
  hdet : 0 < L11 * L22 - L12 ^ 2

/-- Straight prismatic channel (or axial Kuwabara cell) multivalent asymmetric transport data
    for Corollary 1 (`cor:straight_asym`) on a cross-section `ω ⊆ ℝ²`. -/
structure StraightChannelData (ι : Type*) [Fintype ι]
    (ω : Set (EuclideanSpace ℝ (Fin 2))) where
  hω : MeasurableSet ω
  μ : ℝ
  kBT : ℝ
  e : ℝ
  hμ : 0 < μ
  hkBT : 0 < kBT
  he : 0 < e
  z : ι → ℝ
  D : ι → ℝ
  hD : ∀ i, 0 < D i
  c0 : ι → EuclideanSpace ℝ (Fin 2) → ℝ
  hc0 : ∀ i x, x ∈ ω → 0 < c0 i x
  /-- Poiseuille axial velocity profile `u_P` and gradient `∇u_P`. -/
  uP : EuclideanSpace ℝ (Fin 2) → ℝ
  gradUP : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
  /-- Electro-osmotic axial velocity profile `u_EO` and gradient `∇u_EO`. -/
  uEO : EuclideanSpace ℝ (Fin 2) → ℝ
  gradUEO : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
  /-- Weighted Rayleigh quotient constant `γ_asym` (on `H₀¹(ω)` or mixed `V_a`). -/
  γ_asym : ℝ
  hγ_nn : 0 ≤ γ_asym
  hint_σ : IntegrableOn
    (fun x => ∑ i, (D i / kBT) * (z i * e) ^ 2 * c0 i x) ω volume
  hσ_pos : 0 < ∫ x in ω, ∑ i, (D i / kBT) * (z i * e) ^ 2 * c0 i x
  hint_gradUP : IntegrableOn (fun x => ‖gradUP x‖ ^ 2) ω volume
  hint_gradUEO : IntegrableOn (fun x => ‖gradUEO x‖ ^ 2) ω volume
  hint_gradProd : IntegrableOn (fun x => inner ℝ (gradUP x) (gradUEO x)) ω volume
  hint_ρuP : IntegrableOn (fun x => (∑ i, z i * e * c0 i x) * uP x) ω volume
  hint_wt_uP : IntegrableOn
    (fun x => (∑ i, z i * e * c0 i x) ^ 2 /
      (∑ i, (D i / kBT) * (z i * e) ^ 2 * c0 i x) * (uP x) ^ 2) ω volume
  hL11_pos : 0 < μ * ∫ x in ω, ‖gradUP x‖ ^ 2
  /-- Weak Poiseuille/EO reciprocity `∫ ρ₀ u_P = μ ∫ ⟨∇u_P, ∇u_EO⟩`. -/
  h_reciprocity :
    ∫ x in ω, (∑ i, z i * e * c0 i x) * uP x =
    μ * ∫ x in ω, inner ℝ (gradUP x) (gradUEO x)
  /-- Weighted Rayleigh bound applied to `u_P`. -/
  h_rayleigh_uP :
    ∫ x in ω, (∑ i, z i * e * c0 i x) ^ 2 /
      (∑ i, (D i / kBT) * (z i * e) ^ 2 * c0 i x) * (uP x) ^ 2 ≤
    μ * γ_asym * ∫ x in ω, ‖gradUP x‖ ^ 2

/-- Equilibrium charge density `ρ₀(x) = ∑_i z_i e c_{i,0}(x)` in `StraightChannelData`. -/
noncomputable def StraightChannelData.rho0 {ι : Type*} [Fintype ι]
    {ω : Set (EuclideanSpace ℝ (Fin 2))} (S : StraightChannelData ι ω)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i, S.z i * S.e * S.c0 i x

/-- Equilibrium local conductivity `σ_cond(x) = ∑_i (D_i / k_B T) (z_i e)² c_{i,0}(x)`. -/
noncomputable def StraightChannelData.sigmaCond {ι : Type*} [Fintype ι]
    {ω : Set (EuclideanSpace ℝ (Fin 2))} (S : StraightChannelData ι ω)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i, (S.D i / S.kBT) * (S.z i * S.e) ^ 2 * S.c0 i x

/-! ## 3. Theorem 2: Conformal 2D, Annulus, 3D Superharmonic, and Canonical Benchmarks -/

/-- Pointwise Euclidean squared Frobenius norm of the gradient `|∇u(x)|²` of a vector field
    `u : ℝ^d → ℝ^d`. -/
noncomputable def vecGradNormSq {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, ‖fderiv ℝ (fun y => u y i) x‖ ^ 2

/-- Published classical conformal & spectral inputs for Theorem 2(a1), (a3), (a4) on a
    nonempty simply connected proper open domain `ω ⊂neq ℝ²`:
    * `OT-1/OT-2`: Riemann mapping + Ahlfors–Schwarz–Pick comparison `v ≤ v_max`
      (Ahlfors 1938; Bandle 1980).
    * `OT-3`: McKean's spectral theorem `λ₁(ℍ², K = -1/2) = 1/8` giving
      `∫_ω e^{v_max} u² ≤ 8 ∫_ω |∇u|²` for smooth Dirichlet fields (McKean 1970,
      J. Diff. Geom. 4:359–366).
    * `OT-4`: Univalent distortion `|∇v_max|² ≤ M e^{v_max}` (`M = 2` convex Study–Loewner,
      `M = 8` simply connected Bieberbach; Duren 1983, *Univalent Functions*, Ch. 2).
    * `OT-6/OT-7`: Kato's inequality + elliptic comparison on exhausting subdomains
      (Kato 1972; Gilbarg & Trudinger 2001). -/
structure Conformal2DInputs (ω : Set (EuclideanSpace ℝ (Fin 2))) where
  hω : MeasurableSet ω
  v_max : EuclideanSpace ℝ (Fin 2) → ℝ
  gradVmaxNormSq : EuclideanSpace ℝ (Fin 2) → ℝ
  M_distort : ℝ
  hM_nn : 0 ≤ M_distort
  h_bieberbach : ∀ x ∈ ω, gradVmaxNormSq x ≤ M_distort * Real.exp (v_max x)
  h_mckean : ∀ (u : EuclideanSpace ℝ (Fin 2) → ℝ),
    ContDiff ℝ 1 u → (∀ x, x ∉ ω → u x = 0) →
    IntegrableOn (fun x => Real.exp (v_max x) * (u x) ^ 2) ω volume →
    IntegrableOn (fun x => ‖fderiv ℝ u x‖ ^ 2) ω volume →
    ∫ x in ω, Real.exp (v_max x) * (u x) ^ 2 ≤ 8 * ∫ x in ω, ‖fderiv ℝ u x‖ ^ 2

/-- Published classical 3D Keller–Osserman and superharmonic Hardy inputs for Theorem 2(b):
    * `OT-8`: Maximal radial explosive solution `V₁` on `B₁ ⊂ ℝ³` (Keller 1957; Osserman 1957)
      giving `C₃ = exp(V₁(0))` and comparison `e^{v(x)} ≤ C₃ / d_Σ(x)²`, plus strict
      comparison `C₃ < exp(W(0))` against any strict radial explosive supersolution `W`.
    * `OT-9`: 3D superharmonic Hardy inequality `Δ d_Σ ≤ 0` in `D'(Ω̃)` implies
      `∫_Ω |u|² / d_Σ² ≤ 4 ∫_Ω |∇u|²` (Lewis 1988; Marcus–Mizel–Pinchover 1998;
      Barbatis–Filippas–Tertikas 2004). -/
structure Superharmonic3DInputs (Ω : Set (EuclideanSpace ℝ (Fin 3))) where
  hΩ : MeasurableSet Ω
  d_wall : EuclideanSpace ℝ (Fin 3) → ℝ
  hd_pos : ∀ x ∈ Ω, 0 < d_wall x
  C3 : ℝ
  hC3_pos : 0 < C3
  /-- Strict comparison of `C₃ = e^{V₁(0)}` against any strict radial `C²` 3D supersolution
      on `B₁` with `W'(0) = 0`, `3 W''(0) ≤ e^{W(0)}`, `Δ_{3D} W(r) < e^{W(r)}` for `r ∈ (0, 1)`,
      and `W(r) → +∞` as `r → 1⁻`. -/
  h_ko_strict : ∀ (W dW : ℝ → ℝ),
    ContinuousWithinAt W (Set.Ici 0) 0 →
    dW 0 = 0 →
    (∀ r ∈ Set.Ico (0 : ℝ) 1, HasDerivAt W (dW r) r) →
    (∃ d2W0 : ℝ, HasDerivAt dW d2W0 0 ∧ 3 * d2W0 ≤ Real.exp (W 0)) →
    (∀ r ∈ Set.Ioo (0 : ℝ) 1, ∃ d2W : ℝ, HasDerivAt dW d2W r ∧
      d2W + (2 / r) * dW r < Real.exp (W r)) →
    Tendsto W (nhdsWithin 1 (Set.Iio 1)) atTop →
    C3 < Real.exp (W 0)
  /-- 3D superharmonic Hardy inequality `OT-9`. -/
  h_hardy_3d : ∀ (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
    ContDiff ℝ 1 u → (∀ x, x ∉ Ω → u x = 0) →
    IntegrableOn (fun x => ‖u x‖ ^ 2 / (d_wall x) ^ 2) Ω volume →
    IntegrableOn (fun x => vecGradNormSq u x) Ω volume →
    ∫ x in Ω, ‖u x‖ ^ 2 / (d_wall x) ^ 2 ≤ 4 * ∫ x in Ω, vecGradNormSq u x

/-- Canonical radial 2D circular-capillary migration objective
    `F_cyl(s) = 2 (1 - s) (-s - ln(1 - s))² / s³` on `(0, 1)` (Theorem 2(c)). -/
noncomputable def F_cyl (s : ℝ) : ℝ :=
  2 * (1 - s) * (-s - Real.log (1 - s)) ^ 2 / s ^ 3

/-- Slit integral `I₁(θ) = ∫₀^θ x tan(x) dx` on `[0, π/2)` (Theorem 2(c)). -/
noncomputable def I1_slit (θ : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..θ, x * Real.tan x

/-- Canonical symmetric 1D planar-slit migration objective
    `F_slit(θ) = 3 I₁(θ)² / (θ³ tan(θ))` on `(0, π/2)` (Theorem 2(c)). -/
noncomputable def F_slit (θ : ℝ) : ℝ :=
  3 * (I1_slit θ) ^ 2 / (θ ^ 3 * Real.tan θ)

/-- Symmetric 1D slit PB density `e^{v_θ(x)} = 2 θ² / (h² cos²(θ x / h))` (Theorem 2(c)). -/
noncomputable def slitPBDensity (h θ x : ℝ) : ℝ :=
  2 * θ ^ 2 / (h ^ 2 * (Real.cos (θ * x / h)) ^ 2)

/-! ## 4. Theorem 3: No-Slip Escape (Periodic Lattice & 3D Sphere Inputs) -/

/-- Troyanov-motivated conical metric & periodic Green's function transport inputs for
    Theorem 3(a3) on the periodic square lattice `Ω_a = T_L² \ B̄_a(0)` (motivated by
    Troyanov 1991, Trans. AMS 324:793–821, Theorem A; McOwen 1988, Proc. AMS 103:222–224;
    packaging the paper's Step 5 transport asymptotics and weak mismatch bounds as typed inputs). -/
structure PeriodicLatticeTroyanovInputs (L ξ : ℝ) where
  hL : 0 < L
  hξ0 : 0 < ξ
  hξ1 : ξ < 1
  /-- `‖∇F‖_{L²(T_L²)}² < ∞` for `F = -v_ξ^* + 4πξ G_T ∈ H¹(T_L²)`. -/
  gradFNormSq : ℝ
  hgradF_nn : 0 ≤ gradFNormSq
  /-- Per-radius lattice transport quantities `C_oh(a), L11(a), L12(a), B(a)` and
      `w_a = u_EO - (4πξ/L²) u_P ∈ H₀¹(Ω_a)` with `B_a - L12_a² / L11_a ≤ ‖∇w_a‖²`
      and weak equation `‖∇w_a‖² = ⟨∇F, ∇w_a⟩_{Ω_a} ≤ ‖∇F‖_{T_L²} ‖∇w_a‖`. -/
  C_oh : ℝ → ℝ
  L11 : ℝ → ℝ
  L12 : ℝ → ℝ
  B_conv : ℝ → ℝ
  gradWNorm : ℝ → ℝ
  hL11_pos : ∀ a, 0 < a → a < L / 2 → 0 < L11 a
  hgradW_nn : ∀ a, 0 < a → a < L / 2 → 0 ≤ gradWNorm a
  h_weak_orth : ∀ a, 0 < a → a < L / 2 →
    (gradWNorm a) ^ 2 ≤ Real.sqrt gradFNormSq * gradWNorm a
  h_BA_le_w : ∀ a, 0 < a → a < L / 2 →
    0 ≤ B_conv a - (L12 a) ^ 2 / L11 a ∧ B_conv a - (L12 a) ^ 2 / L11 a ≤ (gradWNorm a) ^ 2
  hCoh_asymp : ∃ C > 0, ∀ a, 0 < a → a < L / 4 →
    0 < C_oh a ∧ |C_oh a - 4 * Real.pi * ξ| ≤ C * a ^ (2 - 2 * ξ)
  hL11_asymp : ∃ C > 0, ∀ a, 0 < a → a < L / 4 →
    0 < L11 a ∧ |L11 a - (L ^ 4 / (2 * Real.pi)) * Real.log (L / a)| ≤ C * L ^ 4
  hL12_asymp : ∃ C > 0, ∀ a, 0 < a → a < L / 4 →
    |L12 a - 2 * ξ * L ^ 2 * Real.log (L / a)| ≤ C * L ^ 2

/-- Published 3D Kuwabara Stokes & vorticity-dissipation variational inputs for Theorem 3(b)
    on `B_1 \ B̄_a` (Kuwabara 1959, J. Phys. Soc. Jpn. 14:527–532; Happel & Brenner 1983).
    The global excess-mass integral bound `Q_exc = O(q / ℓ³)` is proved directly in Lean
    (Step 7), and the coupled bootstrap + Schur cancellation + `β_EK` divergence are proved
    in Lean (Step 8). -/
structure SphericalKuwabaraInputs (m z_c : ℝ) where
  hm : 0 < m
  hz_c : 0 < z_c
  /-- Dimensionless transport entries parameterized by `a ∈ (0, 1/e²)` with `ℓ = ln(1/a)`,
      `q(a) = 3 a ℓ - 2 a ln ℓ`, `U_P(a) = (2 K(a)) / (9 a)`, `L11_0(a) = (4π/3) U_P(a)`. -/
  C_oh_true : ℝ → ℝ
  L11_0 : ℝ → ℝ
  L11_true : ℝ → ℝ
  L12_unif : ℝ → ℝ
  L12_stag : ℝ → ℝ
  L12_true : ℝ → ℝ
  L22_true : ℝ → ℝ
  D_eta : ℝ → ℝ
  Q_exc : ℝ → ℝ
  hD_nn : ∀ a, 0 < a → a < Real.exp (-2) → 0 ≤ D_eta a
  hQ_exc_bound : ∃ C > 0, ∀ a, 0 < a → a < Real.exp (-2) →
    let ℓ := Real.log (1 / a)
    let q := 3 * a * ℓ - 2 * a * Real.log ℓ
    0 ≤ Q_exc a ∧ Q_exc a ≤ C * q / ℓ ^ 3
  hCoh_bounds : ∃ C > 0, ∀ a, 0 < a → a < Real.exp (-2) →
    let ℓ := Real.log (1 / a)
    let q := 3 * a * ℓ - 2 * a * Real.log ℓ
    4 * Real.pi * q * (1 - C / ℓ ^ 3) ≤ C_oh_true a ∧ C_oh_true a ≤ 4 * Real.pi * q
  hL11_0_bounds : ∃ C > 0, ∀ a, 0 < a → a < Real.exp (-2) →
    |L11_0 a - 8 * Real.pi / (27 * a)| ≤ C
  hL12_unif_bounds : ∃ C > 0, ∀ a, 0 < a → a < Real.exp (-2) →
    let ℓ := Real.log (1 / a)
    let q := 3 * a * ℓ - 2 * a * Real.log ℓ
    |L12_unif a - 4 * Real.pi * q * (2 / (9 * a))| ≤ C * q / (a * ℓ)
  hL12_stag_bounds : ∃ C > 0, ∀ a, 0 < a → a < Real.exp (-2) →
    let ℓ := Real.log (1 / a)
    let q := 3 * a * ℓ - 2 * a * Real.log ℓ
    |L12_stag a - L12_unif a| ≤ C * q / (a * ℓ)
  hL11_true_bounds : ∃ C > 0, ∀ a, 0 < a → a < Real.exp (-2) →
    let ℓ := Real.log (1 / a)
    L11_0 a * (1 - C / ℓ ^ 2) ≤ L11_true a ∧ L11_true a ≤ L11_0 a
  /-- Coupled Lorentz reciprocity bound `|L12_true - L12_unif| ≤ C U_P √Q_exc (√(q/ℓ³) + √D_η)`. -/
  hL12_recip : ∃ C > 0, ∀ a, 0 < a → a < Real.exp (-2) →
    let ℓ := Real.log (1 / a)
    let q := 3 * a * ℓ - 2 * a * Real.log ℓ
    |L12_true a - L12_unif a| ≤
      C * (1 / a) * Real.sqrt (Q_exc a) * (Real.sqrt (q / ℓ ^ 3) + Real.sqrt (D_eta a))
  /-- Kuwabara reduced variational upper and lower bounds on `L22_true`. -/
  hL22_var : ∃ C > 0, ∀ a, 0 < a → a < Real.exp (-2) →
    let ℓ := Real.log (1 / a)
    let q := 3 * a * ℓ - 2 * a * Real.log ℓ
    (2 * z_c ^ 2 / m) * (C_oh_true a + D_eta a) + (L12_true a) ^ 2 / L11_0 a ≤ L22_true a ∧
    L22_true a ≤ (2 * z_c ^ 2 / m) * (4 * Real.pi * q) + (L12_unif a) ^ 2 / L11_0 a + C * q / ℓ ^ 2

/-! ## 5. Theorem 4: Navier Slip & Two-Regime Bikerman Steric Crowding -/

/-- Published curved-wall Korn and harmonic-lift Green's-identity inputs for Theorem 4(a)
    (Einzel, Panzer & Liu 1990, Phys. Rev. Lett. 64:2269; standard Green's second identity
    for `φ_aux ∈ H²(Ω)` solving `-Δφ_aux = W_PB`, `φ_aux|_Σ = 0`). -/
structure NavierSlip3DInputs (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) where
  hΩ : MeasurableSet Ω
  W_PB : EuclideanSpace ℝ (Fin d) → ℝ
  hW_nn : ∀ x ∈ Ω, 0 ≤ W_PB x
  b : ℝ
  κ_max : ℝ
  hb : 0 < b
  hbκ : b * κ_max < 1
  Λ0_scal : ℝ
  hΛ0_nn : 0 ≤ Λ0_scal
  S_eff : ℝ
  hSeff_nn : 0 ≤ S_eff
  /-- Decomposition of an admissible slip velocity `u = u₀ + u_h` with `Φ_visc^(b) / μ ≥ ∫ |∇u|² + b_eff⁻¹ ∫_Σ |u_t|²`. -/
  u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  u0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  uh : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  hu_decomp : ∀ x ∈ Ω, u x = u0 x + uh x
  gradU0NormSq : EuclideanSpace ℝ (Fin d) → ℝ
  gradUhNormSq : EuclideanSpace ℝ (Fin d) → ℝ
  surfUtNormSq : ℝ
  hgradU0_nn : ∀ x ∈ Ω, 0 ≤ gradU0NormSq x
  hgradUh_nn : ∀ x ∈ Ω, 0 ≤ gradUhNormSq x
  hsurf_nn : 0 ≤ surfUtNormSq
  Φ_slip_dimless : ℝ
  hint_Wu : IntegrableOn (fun x => W_PB x * ‖u x‖ ^ 2) Ω volume
  hint_Wu0 : IntegrableOn (fun x => W_PB x * ‖u0 x‖ ^ 2) Ω volume
  hint_Wuh : IntegrableOn (fun x => W_PB x * ‖uh x‖ ^ 2) Ω volume
  hint_Wcross : IntegrableOn (fun x => W_PB x * ‖u0 x‖ * ‖uh x‖) Ω volume
  hint_gradU0 : IntegrableOn gradU0NormSq Ω volume
  hint_gradUh : IntegrableOn gradUhNormSq Ω volume
  /-- Curved-wall Korn + Green orthogonality (`OT-12`, Einzel–Panzer–Liu 1990). -/
  h_korn_slip :
    (∫ x in Ω, gradU0NormSq x) + (∫ x in Ω, gradUhNormSq x) +
      (b⁻¹ - κ_max) * surfUtNormSq ≤ Φ_slip_dimless
  /-- Scalar Dirichlet Rayleigh bound on `u₀` (`u₀|_Σ = 0`). -/
  h_rayleigh_u0 :
    ∫ x in Ω, W_PB x * ‖u0 x‖ ^ 2 ≤ Λ0_scal * ∫ x in Ω, gradU0NormSq x
  /-- Subharmonic Green's-identity trace bound on `u_h` (`Δ u_h = 0`). -/
  h_green_uh :
    ∫ x in Ω, W_PB x * ‖uh x‖ ^ 2 ≤ S_eff * surfUtNormSq

/-- Bikerman steric mobile counter-ion density `n(v) = e^v / (1 + α_s e^v)` (Theorem 4(b)). -/
noncomputable def bikermanDensity (α_s v : ℝ) : ℝ :=
  Real.exp v / (1 + α_s * Real.exp v)

/-! ## 6. Theorem 5: 3×3 Onsager Matrix, Löwner Sandwich, and Electroviscous Laws -/

/-- Exact 2×2 quadratic form `bᵀ M⁻¹ b` for symmetric `M = [[m22, m23], [m23, m33]]`. -/
noncomputable def quadInv2 (m22 m23 m33 b2 b3 : ℝ) : ℝ :=
  (m33 * b2 ^ 2 - 2 * m23 * b2 * b3 + m22 * b3 ^ 2) / (m22 * m33 - m23 ^ 2)

/-- Joint 3×3 mechanical figure of merit `β_{3×3}^{mech} = bᵀ M⁻¹ b / (L₁₁ - bᵀ M⁻¹ b)`. -/
noncomputable def beta3x3Mech (L11 m22 m23 m33 b2 b3 : ℝ) : ℝ :=
  quadInv2 m22 m23 m33 b2 b3 / (L11 - quadInv2 m22 m23 m33 b2 b3)

/-- 2×2 symmetric matrix builder from `(m22, m23, m33)`. -/
def symMat2 (m22 m23 m33 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![m22, m23; m23, m33]

/-- Symmetric positive-definite 3×3 Onsager matrix `L^{(3)}` together with the published
    infinite-dimensional PNP–Stokes saddle-point variational characterizations (`OT-11`:
    Looker & Carnie 2006; Allaire et al. 2010; Peters et al. 2016) for Theorem 5
    (covering both 3D no-slip domains with `γ` and axial Kuwabara cells `V_a` with `γ^mix`). -/
structure Onsager3x3System where
  L11 : ℝ
  L12 : ℝ
  L13 : ℝ
  L22 : ℝ
  L23 : ℝ
  L33 : ℝ
  L11_0 : ℝ
  L22_0 : ℝ
  L23_0 : ℝ
  L33_0 : ℝ
  γ : ℝ
  hγ : 0 ≤ γ
  hL11 : 0 < L11
  hL11_0 : 0 < L11_0
  hL22 : 0 < L22
  hL33 : 0 < L33
  hdetM : 0 < L22 * L33 - L23 ^ 2
  hschur : 0 < L11 - quadInv2 L22 L23 L33 L12 L13
  hL22_0 : 0 < L22_0
  hL33_0 : 0 < L33_0
  hdetM0 : 0 < L22_0 * L33_0 - L23_0 ^ 2
  /-- For every thermodynamic force triple `(ΔP, ΔV, Δμ_s)`, the linear-response state
      satisfies the 3×3 bulk-cancelled balances `Q ΔP = Φ_v + C_ex`,
      `I ΔV + J_s Δμ_s = Φ_d - C_ex`, `C_ex² ≤ γ Φ_v Φ_d` (derived in Step 1 from Theorem 1). -/
  h_load_balance : ∀ (ΔP ΔV Δμs : ℝ),
    let Q := L11 * ΔP + L12 * ΔV + L13 * Δμs
    let I := L12 * ΔP + L22 * ΔV + L23 * Δμs
    let Js := L13 * ΔP + L23 * ΔV + L33 * Δμs
    ∃ Φ_v Φ_d C_ex : ℝ,
      0 ≤ Φ_v ∧ 0 ≤ Φ_d ∧
      Q * ΔP = Φ_v + C_ex ∧
      I * ΔV + Js * Δμs = Φ_d - C_ex ∧
      C_ex ^ 2 ≤ γ * Φ_v * Φ_d
  /-- Saddle variational characterization of `M_ee` vs stagnant `M_ee^{(0)}` (`OT-11`, Step 3):
      for every `x_e = (ΔV, Δμ_s)`, there is a space of admissible potentials `δμ` with
      diffusive dissipation `Φ_d` and Stokes-response viscous dissipation `Φ_v*` such that
      `x_eᵀ M_ee x_e` is the minimum of `Φ_d + Φ_v*` and `x_eᵀ M_ee^{(0)} x_e` is the minimum
      of `Φ_d`, with `0 ≤ Φ_v*(δμ) ≤ γ Φ_d(δμ)` for every admissible `δμ`. -/
  h_saddle_Mee : ∀ (x1 x2 : ℝ),
    ∃ (Adm : Type) (Φ_d Φ_vstar : Adm → ℝ) (opt stag : Adm),
      (∀ a, 0 ≤ Φ_d a ∧ 0 ≤ Φ_vstar a ∧ Φ_vstar a ≤ γ * Φ_d a) ∧
      (L22 * x1 ^ 2 + 2 * L23 * x1 * x2 + L33 * x2 ^ 2 = Φ_d opt + Φ_vstar opt) ∧
      (∀ a, L22 * x1 ^ 2 + 2 * L23 * x1 * x2 + L33 * x2 ^ 2 ≤ Φ_d a + Φ_vstar a) ∧
      (L22_0 * x1 ^ 2 + 2 * L23_0 * x1 * x2 + L33_0 * x2 ^ 2 = Φ_d stag) ∧
      (∀ a, L22_0 * x1 ^ 2 + 2 * L23_0 * x1 * x2 + L33_0 * x2 ^ 2 ≤ Φ_d a)
  /-- Open-port & short-circuit variational maximization characterizations of `L11^open`, `L11`,
      and `L11^{(0)}` (`OT-11`, Step 4): with scaling `u ↦ α u` (`Q(α u) = α Q(u)`,
      `Φ_v(α u) = α² Φ_v(u)`), open-port NP dissipation `0 ≤ Φ_d*(u) ≤ γ Φ_v(u)`, and
      short-circuit NP dissipation `0 ≤ Φ_d_sc(u_sc)` (whence `L11 ≤ L11_0` is proved). -/
  h_var_L11 :
    ∃ (Vel : Type) (scale : ℝ → Vel → Vel) (Q_v Φ_v Φ_dstar Φ_d_sc : Vel → ℝ)
      (u_open u_sc u_0 : Vel),
      (∀ u, 0 ≤ Φ_v u ∧ 0 ≤ Φ_dstar u ∧ Φ_dstar u ≤ γ * Φ_v u) ∧
      (∀ α u, Q_v (scale α u) = α * Q_v u ∧ Φ_v (scale α u) = α ^ 2 * Φ_v u) ∧
      (L11 - quadInv2 L22 L23 L33 L12 L13 = 2 * Q_v u_open - Φ_v u_open - Φ_dstar u_open) ∧
      (∀ u, 2 * Q_v u - Φ_v u - Φ_dstar u ≤ L11 - quadInv2 L22 L23 L33 L12 L13) ∧
      (0 ≤ Φ_d_sc u_sc ∧ L11 = 2 * Q_v u_sc - Φ_v u_sc - Φ_d_sc u_sc) ∧
      (L11_0 = 2 * Q_v u_0 - Φ_v u_0) ∧
      (Q_v u_0 = L11_0 ∧ Φ_v u_0 = L11_0) ∧
      (∀ u, 2 * Q_v u - Φ_v u ≤ L11_0)

end ElectrokineticTransportLaw
