module

public import QuantumVDW.Relative

/-! # Main assertions in pressure and energy variables -/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped ENNReal

noncomputable section
namespace QuantumVDW

variable {d : ℕ}

structure Jump (p : ℝ → ℝ) (μ l r : ℝ) : Prop where
  lt : l < r
  kink : ¬ DifferentiableAt ℝ p μ
  left : HasDerivWithinAt p l (Iio μ) μ
  right : HasDerivWithinAt p r (Ioi μ) μ

def AffineInterval (f : ℝ → EReal) (x y : ℝ) : Prop :=
  ∃ a b : ℝ, ∀ ρ ∈ Icc x y, f ρ = ((a + b * ρ : ℝ) : EReal)

/-- Theorem 1.1, with all temperatures and both statistics included in the model. -/
def DensityJump (g : Gas d) : Prop :=
  ∀ α > 0, ∀ μ l r, NondegKink g.reference α μ l r →
  ∀ ε > 0, ∃ γ₀ > 0, ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∃ x u v, |x - μ| ≤ ε ∧ Jump (g.p α γ) x u v ∧ |u - l| ≤ ε ∧ |v - r| ≤ ε ∧
      AffineInterval (dual (g.p α γ)) (l + ε) (r - ε)

/-- Theorem 1.2(a), including the prescribed density for all sufficiently large strengths. -/
def TypicalStrengths (a : ℝ → EReal) (R : ℝ) : Prop :=
  (∀ᵐ α : ℝ, alphaCv a < α →
    (∃ μ, ¬ DifferentiableAt ℝ (pv a α) μ) ∧
    ∀ μ, ¬ DifferentiableAt ℝ (pv a α) μ → ∃ l r, NondegKink a α μ l r) ∧
  ∀ q ∈ Ioo 0 R, ∃ A : ℝ, ∀ α ≥ A, ∃ μ l r, KinkWith a α μ l r ∧ l < q ∧ q < r

/-- Theorem 1.2(b). Each selected interval is order connected. -/
def UniformRange (a : ℝ → EReal) (p : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, alphaCv a < x → x < y → ∀ ε η : ℝ, 0 < ε → 0 < η →
    ∃ γ₀ > 0, ∃ I : Finset (Set ℝ), (∀ s ∈ I, s.OrdConnected) ∧
      (⋃ s ∈ I, s) ⊆ Icc x y ∧ volume (Icc x y \ ⋃ s ∈ I, s) ≤ ENNReal.ofReal η ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ α ∈ ⋃ s ∈ I, s,
        ∃ μ l r z u v, KinkWith a α μ l r ∧ l < r ∧ Jump (p α γ) z u v ∧
          |u - l| ≤ ε ∧ |v - r| ≤ ε

structure SelfBoundData (g : Gas d) (α μ r : ℝ) : Prop where
  temp : g.T = 0
  repulsive : ∀ x, 1 ≤ eucl x → 0 ≤ g.φ x
  strength : 0 < α
  negative : μ < 0
  minimum : IsLeast ((fun ρ : ℝ => (g.reference ρ).toReal / ρ - α / 2 * ρ) ''
    {ρ | 0 < ρ ∧ g.reference ρ < ⊤}) μ
  nondegenerate : NondegKink g.reference α μ 0 r

def BindingAt (p : ℝ → ℝ) (E : ℕ → ℝ) (μ r ε : ℝ) : Prop :=
  μ < 0 ∧ (∀ x ≤ μ, p x = 0) ∧
  (∃ v, HasDerivWithinAt p v (Ioi μ) μ ∧ |v - r| ≤ ε) ∧
  (∀ ρ ∈ Icc 0 (r - ε), dual p ρ = ((μ * ρ : ℝ) : EReal)) ∧
  (∀ n : ℕ, μ * n ≤ E n) ∧ Tendsto (fun n : ℕ => E n / n) atTop (𝓝 μ)

/-- Theorem 1.3. -/
def SelfBinding (g : Gas d) : Prop :=
  ∀ α μ r, SelfBoundData g α μ r →
  ∀ ε > 0, ∃ γ₀ > 0, ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∃ z : ℝ, |z - μ| ≤ ε ∧ BindingAt (g.p α γ) (g.E α γ) z r ε

def surfaceScale (d : ℕ) (γ : ℝ) (n : ℕ) : ℝ :=
  min (n : ℝ) ((n : ℝ) ^ (((d : ℝ) - 1) / d) / γ)

def StrictSplit (E : ℕ → ℝ) (n : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → k < n → E n < E k + E (n - k)

/-- Theorem 1.4. The bulk coefficient is the limit in Theorem 1.3(c). -/
def Drop (g : Gas d) : Prop :=
  ∀ α μ r, SelfBoundData g α μ r →
  ∃ c > 0, ∃ C > 0, ∃ γ₀ > 0, ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∃ z : ℝ, z < 0 ∧ Tendsto (fun n : ℕ => g.E α γ n / n) atTop (𝓝 z) ∧
    (∀ n : ℕ, 1 ≤ n →
      c * surfaceScale d γ n ≤ g.E α γ n - z * n ∧
      g.E α γ n - z * n ≤ C * surfaceScale d γ n) ∧
    (∀ N₀ : ℝ, (γ ^ d)⁻¹ ≤ N₀ → ∃ n : ℕ, N₀ ≤ n ∧ (n : ℝ) ≤ C * N₀ ∧
      StrictSplit (g.E α γ) n ∧ g.boundCluster (g.potential α γ) n) ∧
    ∀ n : ℕ, 1 < n → StrictSplit (g.E α γ) n → g.boundCluster (g.potential α γ) n

end QuantumVDW
