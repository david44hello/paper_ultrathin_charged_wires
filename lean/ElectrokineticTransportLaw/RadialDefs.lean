-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Radial Nanowire Escape Core Definitions (Version 1)

Pure-Mathlib definitions shared by the three unconditional radial escape theorems
(`theorem_3a1_kuwabara_upper_bound`, `theorem_3a2_manning_escape`, and
`theorem_3a4_finite_salt_escape`) in Version 1 of *Ultrathin Charged Wires Break
the Pressure-to-Electricity Efficiency Ceiling of Straight No-Slip Pores*
(`david44hello/paper_ultrathin_charged_wires`, `v1`).
-/

@[expose] public section

namespace ElectrokineticTransportLaw

open MeasureTheory Filter Topology

/-- Maximum electrokinetic efficiency as a function of figure of merit `β ≥ 0`:
    `η(β) = (√(1 + β) - 1) / (√(1 + β) + 1)`. -/
noncomputable def etaMax (β : ℝ) : ℝ :=
  (Real.sqrt (1 + β) - 1) / (Real.sqrt (1 + β) + 1)

/-- Critical Manning PB profile `w(s) = ln 2 - 2 ln(1 - s)` on `s < 1`. -/
noncomputable def wManning (s : ℝ) : ℝ :=
  Real.log 2 - 2 * Real.log (1 - s)

/-- Critical Manning Poiseuille velocity `u_P(s) = (s + ℓ)/2 - (e^{2s} - e^{-2ℓ})/4`. -/
noncomputable def uPManning (ℓ s : ℝ) : ℝ :=
  (s + ℓ) / 2 - (Real.exp (2 * s) - Real.exp (-2 * ℓ)) / 4

/-- Critical Manning electro-osmotic velocity `u_EO(s) = 2(ℓ + s) - 2 ln((1 + ℓ)/(1 - s))`. -/
noncomputable def uEOManning (ℓ s : ℝ) : ℝ :=
  2 * (ℓ + s) - 2 * Real.log ((1 + ℓ) / (1 - s))

/-- Manning Ohmic conductance integral `C_oh(ℓ) = ∫_{-ℓ}^0 e^{w(s)} ds`. -/
noncomputable def manningCoh (ℓ : ℝ) : ℝ :=
  ∫ s in (-ℓ)..(0 : ℝ), Real.exp (wManning s)

/-- Manning hydraulic conductance integral `L₁₁(ℓ) = ∫_{-ℓ}^0 u_P(s) e^{2s} ds`. -/
noncomputable def manningL11 (ℓ : ℝ) : ℝ :=
  ∫ s in (-ℓ)..(0 : ℝ), uPManning ℓ s * Real.exp (2 * s)

/-- Manning electro-osmotic coupling integral `L₁₂(ℓ) = ∫_{-ℓ}^0 u_EO(s) e^{2s} ds`. -/
noncomputable def manningL12 (ℓ : ℝ) : ℝ :=
  ∫ s in (-ℓ)..(0 : ℝ), uEOManning ℓ s * Real.exp (2 * s)

/-- Manning EO viscous dissipation integral `B(ℓ) = ∫_{-ℓ}^0 (2 - 2/(1 - s))² ds`. -/
noncomputable def manningB (ℓ : ℝ) : ℝ :=
  ∫ s in (-ℓ)..(0 : ℝ), (2 - 2 / (1 - s)) ^ 2

/-- Constant `I₀ = 2 ∫₀^∞ ln(1 + u) e^{-2u} du = e² E₁(2)`. -/
noncomputable def manningI0 : ℝ :=
  2 * ∫ u in Set.Ioi (0 : ℝ), Real.log (1 + u) * Real.exp (-2 * u)

/-- Exact constant `c₀ = 5 - 8 I₀ = 5 - 8 e² E₁(2)`. -/
noncomputable def manningC0 : ℝ :=
  5 - 8 * manningI0

end ElectrokineticTransportLaw
