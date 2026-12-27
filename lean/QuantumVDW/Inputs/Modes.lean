module

public import QuantumVDW.Translate

/-!
# Mode decomposition of finite states in Fock space
## version 0.10 — 20261226. The label is an additional one-particle index. Permutations act on this index as well as on position and spin.

Each label denotes a separate copy of a region, even when the coordinate
sets overlap. The components are zero extensions. The hard core within
a mode makes the short interaction a bounded multiplication operator
on the allowed configurations for any fixed particle number.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Modes

variable {d n : ℕ} {g : Gas d} {Z : Type} [Fintype Z] [DecidableEq Z]

/-- A spectral family of fixed total particle number in a direct sum of one-particle spaces. -/
structure State (g : Gas d) (n : ℕ) (D : Z → Set (Pt d)) where
  Index : Type
  [finite : Fintype Index]
  p : Index → ℝ
  nonneg : ∀ i, 0 ≤ p i
  trace : ∑ i, p i = 1
  vec : Index → (Fin n → Z) → Sector g n
  mass : ∀ i, ∑ a, (vec i a).mass = 1
  orth : ∀ i j, i ≠ j → ∑ a, (vec i a).overlap (vec j a) = 0
  supp : ∀ i a σ, ∀ᵐ x, (vec i a).val σ x ≠ 0 →
    (∀ j, x j ∈ D (a j)) ∧
    ∀ j k, j ≠ k → a j = a k → 1 ≤ eucl (x j - x k)
  symm : ∀ i a (π : Equiv.Perm (Fin n)) (σ : Spins g.spin n), ∀ᵐ x,
    (vec i (a ∘ π)).val (spinIndex g n (σ ∘ π)) (x ∘ π) =
      g.statistics.character π * (vec i a).val (spinIndex g n σ) x

attribute [instance] State.finite

/-- The density of the interaction within one mode. -/
def pairs (v : Pt d → ℝ) (a : Fin n → Z) (z : Z) (x : Position d n) :=
  ∑ i, ∑ j, if i < j ∧ a i = z ∧ a j = z then v (x i - x j) else 0

/-- Expectation of the kinetic and short-pair forms in the indicated mode. -/
def localEnergy (g : Gas d) (a : Fin n → Z) (z : Z) (ψ : Sector g n) :=
  g.K * (∑ σ, ∑ i, if a i = z then (∑ j, ∫ x, ‖ψ.grad σ i j x‖ ^ 2) else 0) +
    ∑ σ, ∫ x, pairs g.φ a z x * ‖ψ.val σ x‖ ^ 2

def number (a : Fin n → Z) (z : Z) := (Finset.univ.filter fun i => a i = z).card

/-- The spectrum of one fixed-number block of a reduced density operator.
Weights are for the full state and need not sum to one in that block.
Empty blocks may have an empty index type. -/
structure Block (g : Gas d) (D : Set (Pt d)) (n : ℕ) where
  Index : Type
  [count : Countable Index]
  p : Index → ℝ
  pos : ∀ i, 0 < p i
  le_one : ∀ i, p i ≤ 1
  vec : Index → Sector g n
  unit : ∀ i, g.normalized D (vec i)
  orth : ∀ i j, i ≠ j → (vec i).overlap (vec j) = 0
  mass : ℝ
  energy : ℝ
  trace : HasSum p mass
  form : HasSum (fun i => p i * g.energy g.φ (vec i)) energy

attribute [instance] Block.count

variable {D : Z → Set (Pt d)}

/-- The relevant identities for a partial trace. Testing the number
law uses arbitrary functions on the finite set of particle counts. -/
structure Reductions (w : State g n D) where
  part : ∀ z : Z, ∀ k : Fin (n+1), Block g (D z) k.val
  law : ∀ z (f : ℕ → ℝ),
    ∑ k, (part z k).mass * f k.val =
      ∑ i, w.p i * ∑ a, (w.vec i a).mass * f (number a z)
  localForm : ∀ z, (∑ k, (part z k).energy) =
    ∑ i, w.p i * ∑ a, localEnergy g a z (w.vec i a)

/-- Entropy subadditivity. The inequality against every smaller real
number expresses a supremum of finite subsums on the right, including
when a marginal has infinite entropy. -/
def SubadditiveEntropy (w : State g n D) (r : Reductions w) : Prop :=
  ∀ s : ℝ, s < ∑ i, Real.negMulLog (w.p i) →
    ∃ F : ∀ z k, Finset (r.part z k).Index,
      s ≤ ∑ z, ∑ k, ∑ i ∈ F z k, Real.negMulLog ((r.part z k).p i)

end QuantumVDW.Modes
