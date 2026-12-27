module

public import QuantumVDW.Model

/-!
# Removing the center of mass

For n + 1 particles put yᵢ = xᵢ - x₀ for i > 0. The derivative with respect
to x₀ is minus the sum of the derivatives with respect to yᵢ after removing
the common translation. The relative kinetic energy thus includes a second
square in addition to the ordinary gradient norm.
-/

@[expose] public section

open MeasureTheory Set
noncomputable section

namespace QuantumVDW

variable {d n : ℕ}

def anchored (y : Position d n) : Position d (n + 1) := Fin.cons 0 y

def relative (x : Position d (n + 1)) : Position d n :=
  fun i => x i.succ - x 0

theorem relative_anchored (y : Position d n) : relative (anchored y) = y := by
  funext i
  simp [relative, anchored]

theorem relative_translation (x : Position d (n + 1)) (u : Pt d) :
    relative (fun i => x i + u) = relative x := by
  funext i
  simp [relative]

theorem anchored_relative (x : Position d (n + 1)) (i : Fin (n + 1)) :
    anchored (relative x) i = x i - x 0 := by
  cases i using Fin.cases <;> simp [anchored, relative]

theorem pair_relative (v : Pt d → ℝ) (x : Position d (n + 1)) :
    interaction v (anchored (relative x)) = interaction v x := by
  simp [interaction, anchored_relative]

abbrev Internal (g : Gas d) (n : ℕ) := Wave d n (g.spin ^ (n + 1))

def Gas.internalUnit (g : Gas d) (ψ : Internal g n) : Prop :=
  ψ.mass = 1 ∧
  (∀ σ, ∀ᵐ y ∂volume, ψ.val σ y ≠ 0 → separated (anchored y)) ∧
  (∀ π : Equiv.Perm (Fin (n + 1)), ∀ σ : Spins g.spin (n + 1), ∀ᵐ y : Position d n,
    ψ.val (spinIndex g (n+1) (σ ∘ π)) (relative (anchored y ∘ π)) =
      g.statistics.character π * ψ.val (spinIndex g (n+1) σ) y)

def Gas.internalEnergy (g : Gas d) (v : Pt d → ℝ) (ψ : Internal g n) : ℝ :=
  g.K * (ψ.kinetic + ∑ σ, ∑ a, ∫ y, ‖∑ i, ψ.grad σ i a y‖ ^ 2) +
    ∑ σ, ∫ y, interaction v (anchored y) * ‖ψ.val σ y‖ ^ 2

/-- A normalized vector attaining the bottom of the internal quadratic form.
This is the variational characterization of a ground state eigenvector. -/
def Gas.boundCluster (g : Gas d) (v : Pt d → ℝ) (N : ℕ) : Prop :=
  ∃ n : ℕ, N = n + 1 ∧ ∃ ψ : Internal g n,
    g.internalUnit ψ ∧ g.internalEnergy v ψ = g.bottom v N ∧
    ∀ χ : Internal g n, g.internalUnit χ → g.bottom v N ≤ g.internalEnergy v χ

end QuantumVDW
