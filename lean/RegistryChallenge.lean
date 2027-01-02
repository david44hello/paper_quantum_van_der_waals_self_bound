-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

/-!
# Standalone Palomar Registry Statements — Quantum van der Waals Phase Transition and Self-Binding

Self-contained pure-Mathlib statement module for the three compared targets:
1. `QuantumVDW.zero_temp_unconditional` — Theorems 1.1, 1.2(a)-(b), and 1.3 at `g.T = 0`
   (zero external hypotheses).
2. `QuantumVDW.zero_temp_drop` — Theorem 1.4 (`Drop`) at `g.T = 0`
   (taking only `Published.Rellich`).
3. `QuantumVDW.all_targets` — Theorems 1.1, 1.2(a)-(b), 1.3, and 1.4 for all `0 ≤ g.T`
   (taking `Published.ThermalLimit`, `Published.ThermalReference`, `Published.FockEntropy`,
   `Published.FockSSA`, and `Published.Rellich`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate ContDiff

noncomputable section

namespace QuantumVDW

/-- Points of `ℝ^d` (with the maximum norm and Lebesgue measure). -/
abbrev Pt (d : ℕ) := Fin d → ℝ

/-- The Euclidean length. -/
def eucl {d : ℕ} (x : Pt d) : ℝ := Real.sqrt (∑ i, x i ^ 2)

variable {d n m : ℕ}

/-- The short force `φ` with range `r`. The hard core is imposed by `separated` in
`Gas.normalized`, so values of `φ` at Euclidean lengths below `1` play no role. -/
structure IsShortForce (φ : Pt d → ℝ) (r : ℝ) : Prop where
  one_le : 1 ≤ r
  even : ∀ x, φ (-x) = φ x
  measurable : Measurable φ
  bounded : ∃ C, ∀ x, 1 ≤ eucl x → |φ x| ≤ C
  range : ∀ x, r ≤ eucl x → φ x = 0

/-- The long force `J`: nonnegative, even, bounded, Borel measurable, continuous a.e.,
zero outside `[-1,1]^d`, and with a positive integral. -/
structure IsLongForce (J : Pt d → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ J x
  even : ∀ x, J (-x) = J x
  measurable : Measurable J
  bounded : ∃ C, ∀ x, J x ≤ C
  continuous_ae : ∀ᵐ x, ContinuousAt J x
  support : ∀ x, x ∉ Set.univ.pi (fun _ : Fin d => Icc (-1 : ℝ) 1) → J x = 0
  integral_pos : 0 < ∫ x, J x

/-- Convexity of a function with values in `(-∞, ∞]`. -/
def ConvexFn (F : ℝ → EReal) : Prop :=
  ∀ x y s t : ℝ, 0 ≤ s → 0 ≤ t → s + t = 1 → F (s * x + t * y) ≤ (s : EReal) * F x + (t : EReal) * F y

/-- `max_ρ (μ ρ + α ρ² / 2 - a(ρ))` -/
def pv (a : ℝ → EReal) (α μ : ℝ) : ℝ :=
  sSup ((fun ρ : ℝ => μ * ρ + α / 2 * ρ ^ 2 - (a ρ).toReal) '' {ρ | a ρ < ⊤})

/-- `W(ρ) = a(ρ) - α ρ² / 2 - μ ρ + pv(μ)` -/
def Wv (a : ℝ → EReal) (α μ ρ : ℝ) : EReal :=
  a ρ + ((-(α / 2) * ρ ^ 2 - μ * ρ + pv a α μ : ℝ) : EReal)

/-- A kink with its two extreme densities. -/
structure KinkWith (a : ℝ → EReal) (α μ ρ₁ ρ₂ : ℝ) : Prop where
  kink : ¬ DifferentiableAt ℝ (pv a α) μ
  least : IsLeast {ρ | Wv a α μ ρ = 0} ρ₁
  greatest : IsGreatest {ρ | Wv a α μ ρ = 0} ρ₂

/-- A nondegenerate kink. -/
structure NondegKink (a : ℝ → EReal) (α μ ρ₁ ρ₂ : ℝ) : Prop extends KinkWith a α μ ρ₁ ρ₂ where
  quad : ∃ c > 0, ∀ ρ : ℝ, ((c * min (|ρ - ρ₁| ^ 2) (|ρ - ρ₂| ^ 2) : ℝ) : EReal) ≤ Wv a α μ ρ

/-- The infimum of all `α` for which `a - α ρ² / 2` is not convex. -/
def alphaCv (a : ℝ → EReal) : ℝ :=
  sInf {α : ℝ | ¬ ConvexFn fun ρ => a ρ + ((-(α / 2) * ρ ^ 2 : ℝ) : EReal)}

/-- Admissibility conditions on the reference free energy `a`. -/
structure Admissible (a : ℝ → EReal) (R : ℝ) : Prop where
  pos : 0 < R
  zero : a 0 = 0
  ne_bot : ∀ ρ, a ρ ≠ ⊥
  convex : ConvexFn a
  lsc : LowerSemicontinuous a
  top_left : ∀ ρ < 0, a ρ = ⊤
  top_right : ∀ ρ > R, a ρ = ⊤
  finite : ∀ ρ, 0 ≤ ρ → ρ < R → a ρ < ⊤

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

/-- Finite-rank grand-canonical trial density matrix on `cube d L`. -/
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

/-- Dirichlet grand-canonical variational pressure, using finite-rank trial states. -/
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

def anchored (y : Position d n) : Position d (n + 1) := Fin.cons 0 y

def relative (x : Position d (n + 1)) : Position d n :=
  fun i => x i.succ - x 0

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

/-- Variational characterization of an internal ground-state minimizer. -/
def Gas.boundCluster (g : Gas d) (v : Pt d → ℝ) (N : ℕ) : Prop :=
  ∃ n : ℕ, N = n + 1 ∧ ∃ ψ : Internal g n,
    g.internalUnit ψ ∧ g.internalEnergy v ψ = g.bottom v N ∧
    ∀ χ : Internal g n, g.internalUnit χ → g.bottom v N ≤ g.internalEnergy v χ

structure Jump (p : ℝ → ℝ) (μ l r : ℝ) : Prop where
  lt : l < r
  kink : ¬ DifferentiableAt ℝ p μ
  left : HasDerivWithinAt p l (Iio μ) μ
  right : HasDerivWithinAt p r (Ioi μ) μ

def AffineInterval (f : ℝ → EReal) (x y : ℝ) : Prop :=
  ∃ a b : ℝ, ∀ ρ ∈ Icc x y, f ρ = ((a + b * ρ : ℝ) : EReal)

/-- Theorem 1.1. -/
def DensityJump (g : Gas d) : Prop :=
  ∀ α > 0, ∀ μ l r, NondegKink g.reference α μ l r →
  ∀ ε > 0, ∃ γ₀ > 0, ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∃ x u v, |x - μ| ≤ ε ∧ Jump (g.p α γ) x u v ∧ |u - l| ≤ ε ∧ |v - r| ≤ ε ∧
      AffineInterval (dual (g.p α γ)) (l + ε) (r - ε)

/-- Theorem 1.2(a). -/
def TypicalStrengths (a : ℝ → EReal) (R : ℝ) : Prop :=
  (∀ᵐ α : ℝ, alphaCv a < α →
    (∃ μ, ¬ DifferentiableAt ℝ (pv a α) μ) ∧
    ∀ μ, ¬ DifferentiableAt ℝ (pv a α) μ → ∃ l r, NondegKink a α μ l r) ∧
  ∀ q ∈ Ioo 0 R, ∃ A : ℝ, ∀ α ≥ A, ∃ μ l r, KinkWith a α μ l r ∧ l < q ∧ q < r

/-- Theorem 1.2(b). -/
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

/-- Theorem 1.4. -/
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

def payoffs (g : Gas d) (v : Pt d → ℝ) (μ L : ℝ) : Set ℝ :=
  range (fun w : Mixture g L => w.payoff v μ)

def BoxRegular (g : Gas d) (v : Pt d → ℝ) : Prop :=
  (∀ μ L : ℝ, 0 < L → BddAbove (payoffs g v μ L)) ∧
  ∀ μ : ℝ, Tendsto (g.boxPressure v μ) atTop (𝓝 (g.pressure v μ))

def translated (D : Set (Pt d)) (a : Pt d) := {x | x - a ∈ D}

structure Canonical {d : ℕ} (g : Gas d) (D : Set (Pt d)) (n : ℕ) where
  Index : Type
  [finite : Fintype Index]
  wave : Index → Sector g n
  p : Index → ℝ
  unit : ∀ i, g.normalized D (wave i)
  orth : ∀ i j, i ≠ j → (wave i).overlap (wave j) = 0
  nonneg : ∀ i, 0 ≤ p i
  trace : ∑ i, p i = 1

attribute [instance] Canonical.finite

abbrev Site (d : ℕ) := Fin d → ℤ

end QuantumVDW

namespace QuantumVDW.Modes
variable {d n : ℕ} {g : Gas d} {Z : Type} [Fintype Z] [DecidableEq Z]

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

def pairs (v : Pt d → ℝ) (a : Fin n → Z) (z : Z) (x : Position d n) :=
  ∑ i, ∑ j, if i < j ∧ a i = z ∧ a j = z then v (x i - x j) else 0

def localEnergy (g : Gas d) (a : Fin n → Z) (z : Z) (ψ : Sector g n) :=
  g.K * (∑ σ, ∑ i, if a i = z then (∑ j, ∫ x, ‖ψ.grad σ i j x‖ ^ 2) else 0) +
    ∑ σ, ∫ x, pairs g.φ a z x * ‖ψ.val σ x‖ ^ 2

def number (a : Fin n → Z) (z : Z) := (Finset.univ.filter fun i => a i = z).card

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

structure Reductions (w : State g n D) where
  part : ∀ z : Z, ∀ k : Fin (n+1), Block g (D z) k.val
  law : ∀ z (f : ℕ → ℝ),
    ∑ k, (part z k).mass * f k.val =
      ∑ i, w.p i * ∑ a, (w.vec i a).mass * f (number a z)
  localForm : ∀ z, (∑ k, (part z k).energy) =
    ∑ i, w.p i * ∑ a, localEnergy g a z (w.vec i a)

def SubadditiveEntropy (w : State g n D) (r : Reductions w) : Prop :=
  ∀ s : ℝ, s < ∑ i, Real.negMulLog (w.p i) →
    ∃ F : ∀ z k, Finset (r.part z k).Index,
      s ≤ ∑ z, ∑ k, ∑ i ∈ F z k, Real.negMulLog ((r.part z k).p i)

end QuantumVDW.Modes

namespace QuantumVDW.Published

def ThermalLimit {d : ℕ} (g : Gas d) : Prop :=
  0 < g.T → ∀ (v : Pt d → ℝ) (R : ℝ), IsShortForce v R → BoxRegular g v

def ThermalReference {d : ℕ} (g : Gas d) : Prop :=
  0 < g.T → Admissible g.reference (closePacking d)

def FockEntropy {d : ℕ} (g : Gas d) : Prop :=
  0 < g.T → ∀ (Z : Type) [Fintype Z] [DecidableEq Z] (n : ℕ) (L : ℝ), 0 < L →
    ∀ (origin : Z → Pt d) (w : Modes.State g n (fun z => translated (cube d L) (origin z))),
      ∃ r : Modes.Reductions w, Modes.SubadditiveEntropy w r

def Rellich : Prop :=
  ∀ (d n m : ℕ) (ψ : ℕ → Wave d n m), (∃ C, ∀ k, (ψ k).mass + (ψ k).kinetic ≤ C) →
    ∀ L : ℝ, 0 < L → ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun p : ℕ × ℕ => ∑ σ, ∫ y in Metric.closedBall 0 L,
        ‖(ψ (φ p.1)).val σ y - (ψ (φ p.2)).val σ y‖ ^ 2) atTop (𝓝 0)

end QuantumVDW.Published

namespace QuantumVDW.Torus
abbrev Block (d ν : ℕ) := Fin d → ZMod ν
end QuantumVDW.Torus

namespace QuantumVDW.TwoPhase
def torLift {d ν : ℕ} [NeZero ν] (b : Torus.Block d ν) : Site d := fun i => ((b i).val : ℤ)
end QuantumVDW.TwoPhase

namespace QuantumVDW.GridCut
variable {I Z E : Type*} [Fintype I] [DecidableEq I] [Fintype Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Cell (d t : ℕ) := Fin d → Fin t

def amplitude (u : Z → E → ℝ) (a : I → Z) (x : I → E) := ∏ i, u (a i) (x i)

variable {u : Z → E → ℝ}

theorem smooth_amplitude (hu : ∀ z, ContDiff ℝ ∞ (u z)) (a : I → Z) :
    ContDiff ℝ ∞ (amplitude u a) :=
  contDiff_prod fun i _ => (hu (a i)).comp (by fun_prop : ContDiff ℝ ∞ fun x : I → E => x i)

theorem amplitude_sq (h : ∀ x, ∑ z, u z x ^ 2 = 1) (x : I → E) :
    ∑ a : I → Z, amplitude u a x ^ 2 = 1 :=
  (Finset.sum_congr rfl fun a _ => (Finset.prod_pow Finset.univ 2 (fun i => u (a i) (x i))).symm).trans
    ((Fintype.prod_sum fun i z => u z (x i) ^ 2).symm.trans
      (Finset.prod_eq_one fun i _ => h (x i)))

theorem amplitude_partial (hu : ∀ z, ContDiff ℝ ∞ (u z)) (a : I → Z) (x : I → E) (i : I) (v : E) :
    fderiv ℝ (amplitude u a) x (Pi.single i v) =
      ∏ j, if j = i then fderiv ℝ (u (a j)) (x j) v else u (a j) (x j) := by
  let P := ∏ j ∈ Finset.univ.erase i, u (a j) (x j)
  have he : (fun t : ℝ => amplitude u a (x + t • (Pi.single i v : I → E))) =
      fun t : ℝ => u (a i) (x i + t • v) * P := by
    funext t; unfold amplitude; rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same]; congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    simp [Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1]
  have ha := (smooth_amplitude hu a).differentiable (by simp) x
  have hb := (hu (a i)).differentiable (by simp) (x i)
  have hc : DifferentiableAt ℝ (fun t : ℝ => u (a i) (x i + t • v)) 0 :=
    ((hu (a i)).comp (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => x i + t • v)).differentiable (by simp) 0
  rw [← ha.lineDeriv_eq_fderiv, lineDeriv, he, deriv_mul_const hc]
  rw [← Finset.mul_prod_erase _ (fun j =>
      if j = i then fderiv ℝ (u (a j)) (x j) v else u (a j) (x j)) (Finset.mem_univ i)]
  rw [ite_eq_left rfl, ← hb.lineDeriv_eq_fderiv]; congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [ite_eq_right (Finset.mem_erase.mp hj).1]

lemma partial_bound (hu : ∀ z, ContDiff ℝ ∞ (u z)) (h : ∀ x, ∑ z, u z x ^ 2 = 1)
    (a : I → Z) (x : I → E) (i : I) (v : E) :
    ‖fderiv ℝ (amplitude u a) x (Pi.single i v)‖ ≤ ‖fderiv ℝ (u (a i)) (x i) v‖ := by
  rw [amplitude_partial hu, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ite_eq_left rfl, norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  rw [norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j hj => ?_
  rw [ite_eq_right (Finset.mem_erase.mp hj).1, Real.norm_eq_abs]
  have h1 := Finset.single_le_sum (f := fun z => u z (x j)^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ (a j))
  rw [h] at h1; exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

theorem amplitude_norm_le (hu : ∀ z, ContDiff ℝ ∞ (u z)) (h : ∀ x, ∑ z, u z x ^ 2 = 1)
    {C : ℝ} (hC : 0 ≤ C) (hd : ∀ z x, ‖fderiv ℝ (u z) x‖ ≤ C)
    (a : I → Z) (x : I → E) :
    ‖fderiv ℝ (amplitude u a) x‖ ≤ Fintype.card I * C := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have he : v = ∑ i, (Pi.single i (v i) : I → E) := by ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [he, map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ _i : I, C * ‖v‖ := Finset.sum_le_sum fun i _ => (partial_bound hu h a x i (v i)).trans
          (((fderiv ℝ (u (a i)) (x i)).le_opNorm (v i)).trans
            (mul_le_mul (hd _ _) (norm_le_pi_norm v i) (norm_nonneg _) hC))
    _ = _ := by simp [mul_assoc]
end QuantumVDW.GridCut

namespace QuantumVDW.Kac
variable {d t : ℕ}

def box (δ : ℝ) (k : Site d) : Set (Pt d) :=
  Set.univ.pi fun i => Ico (δ * k i) (δ * k i + δ)

def index (b : GridCut.Cell d t) : Site d := fun i => (b i).val

def unitCell (h : ℝ) (b : GridCut.Cell d t) := (box h (index b)).indicator (fun _ => (1:ℝ))
end QuantumVDW.Kac

namespace QuantumVDW.Slice
variable {d n m N : ℕ} {g : Gas d} {Z : Type*} [Fintype Z] [DecidableEq Z]

abbrev Frame (n m N : ℕ) := (Fin n ⊕ Fin m) ≃ Fin N
def left (e : Frame n m N) (i : Fin n) := e (.inl i)
def outside (s : Finset (Fin N)) := Fintype.card {i : Fin N // i ∉ s}
def frame (s : Finset (Fin N)) : Frame s.card (outside s) N :=
  (Equiv.sumCongr (s.orderIsoOfFin rfl).toEquiv
    (Fintype.equivFin {i : Fin N // i ∉ s}).symm).trans (Equiv.sumCompl fun i => i ∈ s)
def fiber (a : Fin N → Z) (z : Z) := Finset.univ.filter fun i => a i = z
def meanPotential (ψ : Sector g N) (b : Position d N → ℝ) :=
  ∑ σ, ∫ x, b x * ‖ψ.val σ x‖ ^ 2
def charge (g : Gas d) (v : Pt d → ℝ) (ψ : Sector g N) (a : Fin n → Fin N)
    (σ : Fin (g.spin ^ N)) (x : Position d N) : ℝ :=
  g.K * (∑ i : Fin n, ∑ j : Fin d, ‖ψ.grad σ (a i) j x‖ ^ 2) +
  (interaction v (x ∘ a) - g.bottom v n) * ‖ψ.val σ x‖ ^ 2
def energyOn (g : Gas d) (v : Pt d → ℝ) (ψ : Sector g N) (a : Fin n → Fin N) :=
  (∑ σ, ∫ x, charge g v ψ a σ x) + g.bottom v n * ψ.mass
end QuantumVDW.Slice

namespace QuantumVDW.Tensor
variable {d n : ℕ} {g : Gas d}
def site (f : Pt d → ℝ) (x : Position d n) := ∑ i, f (x i)
def observed (ψ : Sector g n) (f : Pt d → ℝ) := Slice.meanPotential ψ (site f)
end QuantumVDW.Tensor

namespace QuantumVDW.Kac
variable {d n N t : ℕ} {g : Gas d}
def particlesOn (ψ : Sector g N) (a : Fin n → Fin N) (h : ℝ) (b : GridCut.Cell d t) :=
  Slice.meanPotential ψ (fun x => Tensor.site (unitCell h b) (x ∘ a))
end QuantumVDW.Kac

namespace QuantumVDW.Truncate
variable {d n m : ℕ}

abbrev dir (i : Fin n) (a : Fin d) : Position d n := Pi.single i (Pi.single a 1)

lemma integrable_mul_test {f : Position d n → ℂ} (hf : MemLp f 2 volume) {k : Position d n → ℝ} (hk : Continuous k)
    (hck : HasCompactSupport k) : Integrable fun x => f x * (k x : ℂ) := by
  have h1 : MemLp (fun x => (k x : ℂ)) 2 (volume : Measure (Position d n)) :=
    (Complex.continuous_ofReal.comp hk).memLp_of_hasCompactSupport
      (hck.comp_left (g := Complex.ofReal) Complex.ofReal_zero)
  exact hf.integrable_mul h1

lemma continuous_partial {w : Position d n → ℝ} (hw : ContDiff ℝ ∞ w) (e : Position d n) :
    Continuous fun x => fderiv ℝ w x e :=
  (hw.continuous_fderiv (by simp)).clm_apply continuous_const

theorem weak_mul (ψ : Wave d n m) {w : Position d n → ℝ} (hw : ContDiff ℝ ∞ w) (σ : Fin m) (i : Fin n) (a : Fin d)
    (u : Position d n → ℝ) (hu : ContDiff ℝ ∞ u) (hcu : HasCompactSupport u) :
    (∫ x, ((w x : ℂ) * ψ.grad σ i a x + ((fderiv ℝ w x (dir i a) : ℝ) : ℂ) * ψ.val σ x) * (u x : ℂ)) =
      -(∫ x, ((w x : ℂ) * ψ.val σ x) * ((fderiv ℝ u x (dir i a) : ℝ) : ℂ)) := by
  have h1 := ψ.weak σ i a (fun x => w x * u x) (hw.mul hu) hcu.mul_left
  have I1 : Integrable fun x => ψ.grad σ i a x * ((w x * u x : ℝ) : ℂ) :=
    integrable_mul_test (ψ.gradSquare σ i a) (hw.continuous.mul hu.continuous) hcu.mul_left
  have I2 : Integrable fun x => ψ.val σ x * ((fderiv ℝ w x (dir i a) * u x : ℝ) : ℂ) :=
    integrable_mul_test (ψ.square σ) ((continuous_partial hw _).mul hu.continuous) hcu.mul_left
  have hdu : HasCompactSupport fun x => fderiv ℝ u x (dir i a) := hcu.fderiv_apply ℝ _
  have I3 : Integrable fun x => ψ.val σ x * ((w x * fderiv ℝ u x (dir i a) : ℝ) : ℂ) :=
    integrable_mul_test (ψ.square σ) (hw.continuous.mul (continuous_partial hu _)) hdu.mul_left
  have h2 : ∀ x, fderiv ℝ (fun x => w x * u x) x (dir i a) =
      w x * fderiv ℝ u x (dir i a) + fderiv ℝ w x (dir i a) * u x := fun x => by
    have h := (((hw.differentiable (by simp)).differentiableAt (x := x)).hasFDerivAt.mul
      ((hu.differentiable (by simp)).differentiableAt (x := x)).hasFDerivAt).fderiv
    change fderiv ℝ (fun x => w x * u x) x = _ at h; rw [h]; simp [mul_comm]
  have h3 : (∫ x, ψ.val σ x * ((fderiv ℝ (fun x => w x * u x) x (dir i a) : ℝ) : ℂ)) =
      (∫ x, ψ.val σ x * ((w x * fderiv ℝ u x (dir i a) : ℝ) : ℂ)) +
        ∫ x, ψ.val σ x * ((fderiv ℝ w x (dir i a) * u x : ℝ) : ℂ) := by
    rw [← integral_add I3 I2]; exact integral_congr_ae (.of_forall fun x => by simp only [h2]; push_cast; ring)
  have h4 : (∫ x, ((w x : ℂ) * ψ.grad σ i a x + ((fderiv ℝ w x (dir i a) : ℝ) : ℂ) * ψ.val σ x) * (u x : ℂ)) =
      (∫ x, ψ.grad σ i a x * ((w x * u x : ℝ) : ℂ)) +
        ∫ x, ψ.val σ x * ((fderiv ℝ w x (dir i a) * u x : ℝ) : ℂ) := by
    rw [← integral_add I1 I2]; exact integral_congr_ae (.of_forall fun x => by push_cast; ring)
  have h5 : (∫ x, ((w x : ℂ) * ψ.val σ x) * ((fderiv ℝ u x (dir i a) : ℝ) : ℂ)) =
      ∫ x, ψ.val σ x * ((w x * fderiv ℝ u x (dir i a) : ℝ) : ℂ) :=
    integral_congr_ae (.of_forall fun x => by push_cast; ring)
  rw [h4, h5, h1, h3]; ring

lemma memLp_mul {f : Position d n → ℂ} (hf : MemLp f 2 volume) {k : Position d n → ℝ} (hk : Continuous k) {C : ℝ}
    (hC : ∀ x, |k x| ≤ C) : MemLp (fun x => (k x : ℂ) * f x) 2 volume :=
  hf.of_le_mul (c := C) ((Complex.continuous_ofReal.comp hk).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (.of_forall fun x => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))

structure Multiplier (w : Position d n → ℝ) (C D : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ w
  bound : ∀ x, |w x| ≤ C
  slope : ∀ x, ‖fderiv ℝ w x‖ ≤ D

lemma Multiplier.partial_le {w : Position d n → ℝ} {C D : ℝ} (hw : Multiplier w C D) (e x : Position d n) :
    |fderiv ℝ w x e| ≤ D * ‖e‖ := by
  rw [← Real.norm_eq_abs]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hw.slope x) (norm_nonneg _))

def mulSmooth (ψ : Wave d n m) {w : Position d n → ℝ} {C D : ℝ} (hw : Multiplier w C D) : Wave d n m where
  val σ x := (w x : ℂ) * ψ.val σ x
  grad σ i a x := (w x : ℂ) * ψ.grad σ i a x + ((fderiv ℝ w x (dir i a) : ℝ) : ℂ) * ψ.val σ x
  square σ := memLp_mul (ψ.square σ) hw.smooth.continuous hw.bound
  gradSquare σ i a := (memLp_mul (ψ.gradSquare σ i a) hw.smooth.continuous hw.bound).add
    (memLp_mul (ψ.square σ) (continuous_partial hw.smooth _) (hw.partial_le _))
  weak σ i a u hu hcu := weak_mul ψ hw.smooth σ i a u hu hcu
end QuantumVDW.Truncate

namespace QuantumVDW.Localization
lemma sq_le_one {d n : ℕ} {Z : Type*} [Fintype Z] {w : Z → Position d n → ℝ}
    (hsum : ∀ x, ∑ z, w z x ^ 2 = 1) (z : Z) (x : Position d n) : w z x ^ 2 ≤ 1 := by
  rw [← hsum x]; exact Finset.single_le_sum (f := fun z => w z x ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ z)
end QuantumVDW.Localization

namespace QuantumVDW.Corridor
open Slice Truncate GridCut Kac
variable {d n t : ℕ} {g : Gas d}

def region (h : ℝ) (S : Finset (Site d)) : Set (Pt d) := ⋃ b ∈ S, Kac.box h b

open Classical in
def selected (D : Set (Pt d)) (x : Position d n) := Finset.univ.filter (fun i => x i ∈ D)

def gradPart (ψ : Sector g n) (σ : Fin (g.spin^n)) (s : Finset (Fin n)) (x : Position d n) :=
  ∑ i ∈ s, ∑ j, ‖ψ.grad σ i j x‖ ^ 2

structure Mask (d : ℕ) where
  u : Bool → Pt d → ℝ
  smooth : ∀ z, ContDiff ℝ ∞ (u z)
  squares : ∀ x, ∑ z, u z x ^ 2 = 1
  bound : ℝ
  nn : 0 ≤ bound
  grad : ∀ z y, ‖fderiv ℝ (u z) y‖ ≤ bound

namespace Mask
def strain (w : Mask d) (x : Position d n) :=
  ∑ i, ∑ j : Fin d, ∑ z, fderiv ℝ (w.u z) (x i) (Pi.single j 1) ^ 2

open Classical in
def lost (w : Mask d) (D : Set (Pt d)) (x : Position d n) :=
  (selected D x).filter fun i => w.u false (x i) ≠ 0

structure Fits (w : Mask d) (D E : Set (Pt d)) (m k : ℝ) : Prop where
  outer : MeasurableSet D
  inside : E ⊆ D
  supp : ∀ y, w.u true y ≠ 0 → y ∈ E
  flat : ∀ y, y ∉ D → fderiv ℝ (w.u true) y = 0
  loss : ∀ (N : ℕ) (x : Position d N), separated x → ((w.lost D x).card:ℝ) ≤ m
  price : ∀ (N : ℕ) (x : Position d N), separated x → w.strain x ≤ k

def weight (w : Mask d) (a : Fin n → Bool) := amplitude w.u a

lemma unity (w : Mask d) (x : Position d n) : ∑ a : Fin n → Bool, w.weight a x ^ 2 = 1 :=
  amplitude_sq w.squares x

lemma mult (w : Mask d) (a : Fin n → Bool) : Multiplier (w.weight a) 1 (n*w.bound) := by
  refine ⟨smooth_amplitude w.smooth a, fun x => ?_, fun x => ?_⟩
  · have hb := Localization.sq_le_one (fun x : Position d n => w.unity x) a x
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  · simpa only [Fintype.card_fin, weight] using
      amplitude_norm_le w.smooth w.squares w.nn w.grad a x

def piece (w : Mask d) (ψ : Sector g n) (a : Fin n → Bool) := mulSmooth ψ (w.mult a)

def amount (w : Mask d) (ψ : Sector g n) (h : ℝ) (b : Cell d t) :=
  ∑ a, Kac.particlesOn (w.piece ψ a) (left (frame (fiber a true))) h b
end Mask
end QuantumVDW.Corridor

namespace QuantumVDW.Fock
open Corridor GridCut Kac Slice Torus
variable {d ν n : ℕ}

def corrCubeKin {L : ℝ} (g : Gas d) (δ₀ : ℝ) (w : Corridor.Mask d)
    (u : Canonical g (cube d L) n) (c : Site d) : ℝ :=
  g.K * ∑ i, u.p i * ∑ a : Fin n → Bool, ∑ σ,
    ∫ y, Corridor.gradPart (w.piece (u.wave i) a) σ
      (Corridor.selected (Kac.box δ₀ c) y \ Slice.fiber a true) y

structure CorridorBlock (g : Gas d) (E : Set (Pt d)) (v : Pt d → ℝ) (h : ℝ) (ν k : ℕ) where
  Index : Type
  [count : Countable Index]
  p : Index → ℝ
  pos : ∀ i, 0 < p i
  le_one : ∀ i, p i ≤ 1
  vec : Index → Sector g k
  unit : ∀ i, g.normalized E (vec i)
  orth : ∀ i j, i ≠ j → (vec i).overlap (vec j) = 0
  mass : ℝ
  energy : ℝ
  cell : GridCut.Cell d ν → ℝ
  trace : HasSum p mass
  form : HasSum (fun i => p i * g.energy v (vec i)) energy
  cells : ∀ c, HasSum (fun i => p i * Tensor.observed (vec i) (Kac.unitCell h c)) (cell c)

attribute [instance] CorridorBlock.count

structure CorridorReduction [NeZero ν] (g : Gas d) (h δ₀ : ℝ)
    (u : Canonical g (cube d ((ν : ℝ) * h)) n)
    (S_A : ℝ) (A : Finset (Block d ν)) (E : Set (Pt d))
    (w : Corridor.Mask d) (v : Pt d → ℝ) (C_cube : ℝ) (cov : Finset (Site d)) where
  kept : ∀ k : Fin (n + 1), CorridorBlock g E v h ν k.val
  law : ∀ f : ℕ → ℝ,
    ∑ k, (kept k).mass * f k.val =
      ∑ i, u.p i * ∑ a : Fin n → Bool, (w.piece (u.wave i) a).mass * f (Slice.fiber a true).card
  localForm :
    ∑ k, (kept k).energy =
      ∑ i, u.p i * ∑ a : Fin n → Bool,
        Slice.energyOn g v (w.piece (u.wave i) a) (Slice.left (Slice.frame (Slice.fiber a true)))
  cellForm : ∀ c : GridCut.Cell d ν,
    ∑ k, (kept k).cell c = ∑ i, u.p i * w.amount (u.wave i) h c
  S_cube : Site d → ℝ
  S_cube_nonneg : ∀ c ∈ cov, 0 ≤ S_cube c
  subadd : ∀ s : ℝ, s < S_A →
    ∃ F : ∀ k, Finset (kept k).Index,
      s ≤ (∑ c ∈ cov, S_cube c) + ∑ k, ∑ r ∈ F k, Real.negMulLog ((kept k).p r)
  cube_svsT : ∀ c ∈ cov, g.T * S_cube c - corrCubeKin g δ₀ w u c ≤ C_cube
end QuantumVDW.Fock

namespace QuantumVDW.Published

def FockSSA {d : ℕ} (g : Gas d) : Prop :=
  0 < g.T → ∃ C_cube > 0,
    ∀ (h : ℝ), 1 ≤ h → ∀ (ν : ℕ) [NeZero ν] (n : ℕ)
      (u : Canonical g (cube d ((ν : ℝ) * h)) n),
      ∃ S : Finset (Torus.Block d ν) → ℝ,
        S ∅ = 0 ∧
        (∀ A, 0 ≤ S A) ∧
        S Finset.univ = ∑ i, Real.negMulLog (u.p i) ∧
        (∀ A B, S (A ∪ B) + S (A ∩ B) ≤ S A + S B) ∧
        ∀ (A : Finset (Torus.Block d ν)) (E : Set (Pt d)) (w : Corridor.Mask d) (m k : ℝ),
          w.Fits (Corridor.region h (A.image TwoPhase.torLift)) E m k →
          ∀ (δ₀ : ℝ), 1 ≤ δ₀ → δ₀ ≤ 2 →
          ∀ (cov : Finset (Site d)),
            (∀ c ∈ cov, Kac.box δ₀ c ⊆ Corridor.region h (A.image TwoPhase.torLift)) →
            ({y ∈ Corridor.region h (A.image TwoPhase.torLift) | w.u false y ≠ 0} ⊆
              ⋃ c ∈ cov, Kac.box δ₀ c) →
          ∀ (v : Pt d → ℝ) (R : ℝ), IsShortForce v R →
            Nonempty (Fock.CorridorReduction g h δ₀ u (S A) A E w v C_cube cov)

end QuantumVDW.Published

namespace QuantumVDW

variable {d : ℕ}

/-- **Theorems 1.1, 1.2(a)-(b), and 1.3 at zero temperature (`g.T = 0`)**, proved with
**zero external hypotheses** (depending only on Lean's three standard axioms). -/
theorem zero_temp_unconditional (g : Gas d) (hT : g.T = 0) :
    DensityJump g ∧ (TypicalStrengths g.reference (closePacking d) ∧ UniformRange g.reference g.p) ∧
    SelfBinding g := by sorry

/-- **Theorem 1.4 (`Drop`) at zero temperature (`g.T = 0`)**, taking only
`Published.Rellich` (local Rellich-Kondrachov compactness on bounded cubes for
bound-cluster ground-state attainment). -/
theorem zero_temp_drop (g : Gas d) (hT : g.T = 0) (rellich : Published.Rellich) :
    Drop g := by sorry

/-- **All four main theorems** (`DensityJump` = Theorem 1.1,
`TypicalStrengths ∧ UniformRange` = Theorem 1.2, `SelfBinding` = Theorem 1.3,
`Drop` = Theorem 1.4) for any `g : Gas d` (`0 ≤ g.T`), taking the five explicit hypotheses
`ThermalLimit`, `ThermalReference`, `FockEntropy`, `FockSSA` (block SSA plus Section 2.1
masked entropy subadditivity and single-cube Neumann bound when `0 < g.T`), and `Rellich`. -/
theorem all_targets (g : Gas d)
    (thermal : Published.ThermalLimit g) (ref : Published.ThermalReference g)
    (ssa : Published.FockEntropy g) (fock : Published.FockSSA g)
    (rellich : Published.Rellich) :
    DensityJump g ∧ (TypicalStrengths g.reference (closePacking d) ∧ UniformRange g.reference g.p) ∧
    SelfBinding g ∧ Drop g := by sorry

end QuantumVDW
