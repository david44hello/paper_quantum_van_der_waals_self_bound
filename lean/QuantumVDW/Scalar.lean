module

public import QuantumVDW.RegistryDefs
public import Mathlib

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace QuantumVDW


/-- Theorem 1.2 for an arbitrary admissible function, first part. -/
def ScalarAE : Prop := ∀ (a : ℝ → EReal) (R : ℝ), Admissible a R →
  ∀ᵐ α : ℝ, alphaCv a < α → (∃ μ, ¬ DifferentiableAt ℝ (pv a α) μ) ∧
    ∀ μ, ¬ DifferentiableAt ℝ (pv a α) μ → ∃ ρ₁ ρ₂, NondegKink a α μ ρ₁ ρ₂

/-- Theorem 1.2(a), second part. -/
def ScalarLarge : Prop := ∀ (a : ℝ → EReal) (R : ℝ), Admissible a R → ∀ ρ ∈ Ioo 0 R, ∃ A : ℝ, ∀ α ≥ A,
  ∃ μ ρ₁ ρ₂ : ℝ, KinkWith a α μ ρ₁ ρ₂ ∧ ρ₁ < ρ ∧ ρ < ρ₂

/-- What the proof of Theorem 1.2(b) uses: at almost every `α` there is a nondegenerate kink whose two densities are
continuous in `α` there. -/
def ScalarCont : Prop := ∀ (a : ℝ → EReal) (R : ℝ), Admissible a R →
  ∀ᵐ α : ℝ, alphaCv a < α → ∃ μ ρ₁ ρ₂, NondegKink a α μ ρ₁ ρ₂ ∧ ∀ ε > 0, ∃ s > 0, ∀ α' : ℝ, |α' - α| < s →
    ∃ μ' ρ₁' ρ₂', KinkWith a α' μ' ρ₁' ρ₂' ∧ |ρ₁' - ρ₁| ≤ ε ∧ |ρ₂' - ρ₂| ≤ ε

/-- A kink has two different densities, both in `[0, R]`, and `W ≥ 0`. -/
def ScalarBasic : Prop := ∀ (a : ℝ → EReal) (R : ℝ), Admissible a R → ∀ α μ ρ₁ ρ₂ : ℝ, KinkWith a α μ ρ₁ ρ₂ →
  0 ≤ ρ₁ ∧ ρ₁ < ρ₂ ∧ ρ₂ ≤ R ∧ ∀ ρ, 0 ≤ Wv a α μ ρ

end QuantumVDW
