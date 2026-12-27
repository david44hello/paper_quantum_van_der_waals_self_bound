module

public import Mathlib

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace QuantumVDW

/-- Points of `ℝ^d` (with the maximum norm and Lebesgue measure). -/
abbrev Pt (d : ℕ) := Fin d → ℝ

/-- The Euclidean length. -/
noncomputable def eucl {d : ℕ} (x : Pt d) : ℝ := Real.sqrt (∑ i, x i ^ 2)

variable {d : ℕ}

/-- The short force `φ` with range `r`. The hard core is imposed by `separated` in `Gas.normalized`, so the
values of `φ` at Euclidean lengths below `1` play no role. For longer vectors `φ` is bounded, it is Borel measurable, even,
and zero from the length `r ≥ 1` on. -/
structure IsShortForce (φ : Pt d → ℝ) (r : ℝ) : Prop where
  one_le : 1 ≤ r
  even : ∀ x, φ (-x) = φ x
  measurable : Measurable φ
  bounded : ∃ C, ∀ x, 1 ≤ eucl x → |φ x| ≤ C
  range : ∀ x, r ≤ eucl x → φ x = 0

/-- The long force `J`: nonnegative, even, bounded, Borel measurable, continuous almost everywhere, zero outside of
`[-1,1]^d`, and with a positive integral. -/
structure IsLongForce (J : Pt d → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ J x
  even : ∀ x, J (-x) = J x
  measurable : Measurable J
  bounded : ∃ C, ∀ x, J x ≤ C
  continuous_ae : ∀ᵐ x, ContinuousAt J x
  support : ∀ x, x ∉ Set.univ.pi (fun _ : Fin d => Icc (-1 : ℝ) 1) → J x = 0
  integral_pos : 0 < ∫ x, J x

end QuantumVDW
