module

public import QuantumVDW.Forces
public import QuantumVDW.Scalar

/-!
# The gas and its quadratic form

Wave functions have one component for each spin configuration. Each partial
derivative is represented by an L² function satisfying integration by parts
against compactly supported smooth test functions. All boundary conditions
below are imposed on the zero extension to the full Euclidean space.
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped ENNReal ComplexConjugate ContDiff

noncomputable section

namespace QuantumVDW

inductive Statistics where
  | boson
  | fermion
  deriving DecidableEq

structure Gas (d : ℕ) where
  dim : 2 ≤ d
  spin : ℕ
  spin_pos : 0 < spin
  statistics : Statistics
  K : ℝ
  kinetic_pos : 0 < K
  T : ℝ
  temp_nonneg : 0 ≤ T
  φ : Pt d → ℝ
  r : ℝ
  short : IsShortForce φ r
  J : Pt d → ℝ
  long : IsLongForce J
  unit_mass : ∫ x, J x = 1

variable {d n m : ℕ}

def Statistics.character (s : Statistics) (π : Equiv.Perm (Fin n)) : ℂ :=
  match s with
  | .boson => 1
  | .fermion => ((Equiv.Perm.sign π : ℤ) : ℂ)

abbrev Position (d n : ℕ) := Fin n → Pt d
abbrev Spins (m n : ℕ) := Fin n → Fin m

def separated (x : Position d n) : Prop :=
  ∀ i j, i ≠ j → 1 ≤ eucl (x i - x j)

def interaction (v : Pt d → ℝ) (x : Position d n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j then v (x i - x j) else 0

def Gas.potential (g : Gas d) (α γ : ℝ) (x : Pt d) : ℝ :=
  g.φ x - α * γ ^ d * g.J (γ • x)

/-- First Sobolev space in particle coordinates with the weak derivatives recorded. -/
structure Wave (d n m : ℕ) where
  val : Fin m → Position d n → ℂ
  grad : Fin m → Fin n → Fin d → Position d n → ℂ
  square : ∀ σ, MemLp (val σ) 2 volume
  gradSquare : ∀ σ i a, MemLp (grad σ i a) 2 volume
  weak : ∀ σ i a, ∀ u : Position d n → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u →
    (∫ x, grad σ i a x * (u x : ℂ)) =
      -(∫ x, val σ x * (↑(fderiv ℝ u x (Pi.single i (Pi.single a 1))) : ℂ))

def Wave.mass (ψ : Wave d n m) : ℝ := ∑ σ, ∫ x, ‖ψ.val σ x‖ ^ 2

def Wave.overlap (ψ χ : Wave d n m) : ℂ :=
  ∑ σ, ∫ x, conj (ψ.val σ x) * χ.val σ x

def Wave.kinetic (ψ : Wave d n m) : ℝ :=
  ∑ σ, ∑ i, ∑ a, ∫ x, ‖ψ.grad σ i a x‖ ^ 2

def Wave.pair (ψ : Wave d n m) (v : Pt d → ℝ) : ℝ :=
  ∑ σ, ∫ x, interaction v x * ‖ψ.val σ x‖ ^ 2

/-- Every spin configuration has its own wave component. -/
abbrev Sector (g : Gas d) (n : ℕ) := Wave d n (g.spin ^ n)

def spinIndex (g : Gas d) (n : ℕ) : Spins g.spin n ≃ Fin (g.spin ^ n) :=
  Fintype.equivFinOfCardEq (by simp [Spins])

def Gas.normalized (g : Gas d) (D : Set (Pt d)) (ψ : Sector g n) : Prop :=
  ψ.mass = 1 ∧
  (∀ σ, ∀ᵐ x ∂volume, ψ.val σ x ≠ 0 → separated x ∧ ∀ i, x i ∈ D) ∧
  (∀ π : Equiv.Perm (Fin n), ∀ σ : Spins g.spin n, ∀ᵐ x : Position d n,
    ψ.val (spinIndex g n (σ ∘ π)) (x ∘ π) =
      g.statistics.character π * ψ.val (spinIndex g n σ) x)

def Gas.energy (g : Gas d) (v : Pt d → ℝ) (ψ : Sector g n) : ℝ :=
  g.K * ψ.kinetic + ψ.pair v

def Gas.bottom (g : Gas d) (v : Pt d → ℝ) (n : ℕ) : ℝ :=
  sInf {e | ∃ ψ : Sector g n, g.normalized univ ψ ∧ e = g.energy v ψ}

def cube (d : ℕ) (L : ℝ) : Set (Pt d) := Set.univ.pi fun _ => Ioo 0 L

/-- A finite spectral decomposition. Its eigenvectors in a fixed particle sector
are orthogonal. Distinct sectors are orthogonal by the Fock direct sum. -/
structure Mixture (g : Gas d) (L : ℝ) where
  cutoff : ℕ
  family : ∀ n : Fin (cutoff + 1), Finset (Sector g n.val)
  weight : ∀ n : Fin (cutoff + 1), Sector g n.val → ℝ
  nonneg : ∀ n, ∀ ψ ∈ family n, 0 ≤ weight n ψ
  trace : ∑ n, ∑ ψ ∈ family n, weight n ψ = 1
  vectors : ∀ n, ∀ ψ ∈ family n, g.normalized (cube d L) ψ
  orthogonal : ∀ n, ∀ ψ ∈ family n, ∀ χ ∈ family n, ψ ≠ χ → ψ.overlap χ = 0

def Mixture.payoff {g : Gas d} {L : ℝ} (mix : Mixture g L) (v : Pt d → ℝ) (μ : ℝ) : ℝ :=
  ∑ n, ∑ ψ ∈ mix.family n,
    (mix.weight n ψ * (μ * (n.val : ℝ) - g.energy v ψ) + g.T * Real.negMulLog (mix.weight n ψ))

/-- Dirichlet grand canonical variational pressure, using finite-rank trial states. -/
def Gas.boxPressure (g : Gas d) (v : Pt d → ℝ) (μ L : ℝ) : ℝ :=
  sSup (Set.range fun mix : Mixture g L => mix.payoff v μ) / L ^ d

def Gas.pressure (g : Gas d) (v : Pt d → ℝ) (μ : ℝ) : ℝ :=
  limUnder atTop (g.boxPressure v μ)

def dual (p : ℝ → ℝ) (ρ : ℝ) : EReal := ⨆ μ, ((μ * ρ - p μ : ℝ) : EReal)

def Gas.reference (g : Gas d) := dual (g.pressure g.φ)

def Gas.p (g : Gas d) (α γ : ℝ) := g.pressure (g.potential α γ)

def Gas.E (g : Gas d) (α γ : ℝ) := g.bottom (g.potential α γ)

def packingCount (d : ℕ) (L : ℝ) : ℕ :=
  sSup {n : ℕ | ∃ x : Position d n, separated x ∧ ∀ i, x i ∈ cube d L}

def closePacking (d : ℕ) : ℝ :=
  limUnder atTop fun L : ℝ => (packingCount d L : ℝ) / L ^ d

end QuantumVDW
