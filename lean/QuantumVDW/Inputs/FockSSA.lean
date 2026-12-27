module

public import QuantumVDW.Canonical
public import QuantumVDW.CorridorCells
public import QuantumVDW.StripCells
public import QuantumVDW.TorusWalls

/-!
# Positive-Temperature Section 2.1 Fock-Space Interface (`Published.FockSSA`)
## version 0.30 — 20261227.

Formulates the positive-temperature (`0 < g.T`) Section 2.1 Fock-space partial-trace
interface used by `TorusThermalSystem.lean`:
1. Strong subadditivity of block partial-trace von Neumann entropies (`eq:SSA`,
   Lieb–Ruskai 1973; Hainzl–Lewin–Solovej 2009, Proposition 14).
2. For a smooth spatial mask `w : Corridor.Mask d` on `D = region h (A.image torLift)`
   whose corridor `{y ∈ D | w.u false y ≠ 0}` is covered by finitely many disjoint cubes
   `box δ₀ c ⊆ D` of side `δ₀ ∈ [1, 2]` (`c ∈ cov`):
   - Spectral representation of the kept partial trace on `Fock(E)` (`CorridorBlock`,
     analogous to `Modes.Reductions` in `Inputs/Modes.lean`), with particle-count,
     quadratic-form, and cell-occupation expectation identities.
   - Entropy subadditivity for the second-quantized spatial-mask splitting into the kept
     marginal and the corridor cubes `c ∈ cov` (`subadd`, reflecting the second-quantized
     isometry step of Lemma 2.1 / Hainzl–Lewin–Solovej Proposition 14 & Appendix A).
   - Single-cube free-particle Neumann entropy–kinetic bound (`cube_svsT`, reflecting the
     single-cube Gibbs variational step of `eq:SvsT` in Section 2.1, Ruelle 1969).

From these primitives, Lean proves the multi-cube union bound (`eq:SvsT`), the corridor
free-energy inequality (Lemma 2.1(b)), Proposition 4.2(a) (`TorusMeasureState.lean`),
Lemma 2.2(a) (`single_block`), and Proposition 5.2 corridor gluing (`glue_pieces`).
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section

namespace QuantumVDW.Fock
open Corridor GridCut Glue Kac Slice Torus

variable {d ν n : ℕ}

/-- Kinetic energy of discarded corridor particles (`selected (box δ₀ c) y \ fiber a true`)
inside a single small cube `box δ₀ c` after applying the smooth spatial mask `w` to `u`. -/
def corrCubeKin {L : ℝ} (g : Gas d) (δ₀ : ℝ) (w : Corridor.Mask d)
    (u : Canonical g (cube d L) n) (c : Site d) : ℝ :=
  g.K * ∑ i, u.p i * ∑ a : Fin n → Bool, ∑ σ,
    ∫ y, Corridor.gradPart (w.piece (u.wave i) a) σ
      (Corridor.selected (Kac.box δ₀ c) y \ Slice.fiber a true) y

/-- Total kinetic energy of discarded corridor particles in `D`. -/
def corrKin {L : ℝ} (g : Gas d) (D : Set (Pt d)) (w : Corridor.Mask d)
    (u : Canonical g (cube d L) n) : ℝ :=
  g.K * ∑ i, u.p i * ∑ a : Fin n → Bool, ∑ σ,
    ∫ y, Corridor.gradPart (w.piece (u.wave i) a) σ (Corridor.selected D y \ Slice.fiber a true) y

/-- Spectral decomposition of the `k`-particle block of the kept partial trace on `Fock(E)`.
Exact analogue of `Modes.Block` with cell-occupation expectations recorded alongside
particle mass and the local quadratic form of a short-range potential `v`. -/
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

/-- Second-quantized partial-trace reduction of a canonical state `u` on `cube d (ν * h)`
under a smooth spatial mask `w` on `D = region h (A.image torLift)` whose corridor is
covered by disjoint cubes `box δ₀ c ⊆ D` (`c ∈ cov`, `δ₀ ∈ [1, 2]`).
Records the spectral kept marginal on `E`, per-cube corridor entropies `S_cube c`,
the second-quantized spatial-mask subadditivity inequality (`subadd`), and the
single-cube free-particle Neumann Gibbs bound (`cube_svsT`). -/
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
  /-- Subadditivity of von Neumann entropy for the second-quantized spatial-mask splitting
  into the kept marginal on `E` and the disjoint corridor cubes `c ∈ cov`
  (Lemma 2.1 / Lieb–Ruskai 1973; HLS 2009 Prop. 14 & Appendix A). -/
  subadd : ∀ s : ℝ, s < S_A →
    ∃ F : ∀ k, Finset (kept k).Index,
      s ≤ (∑ c ∈ cov, S_cube c) + ∑ k, ∑ r ∈ F k, Real.negMulLog ((kept k).p r)
  /-- Single-cube free-particle Neumann Gibbs bound on each corridor cube `box δ₀ c ⊆ D`
  of side `δ₀ ∈ [1, 2]` (Section 2.1 `eq:SvsT`, Ruelle 1969). -/
  cube_svsT : ∀ c ∈ cov, g.T * S_cube c - corrCubeKin g δ₀ w u c ≤ C_cube

end QuantumVDW.Fock

namespace QuantumVDW.Published

/-- Positive-temperature (`0 < g.T`) Section 2.1 Fock-space interface:
1. Block partial-trace strong subadditivity (`eq:SSA`, Lieb–Ruskai 1973; HLS Prop. 14).
2. Second-quantized spatial-mask partial-trace reduction (`Fock.CorridorReduction`) on
   disjoint small cubes `box δ₀ c ⊆ D` (`δ₀ ∈ [1, 2]`), bundling the masked entropy
   subadditivity (`subadd`, Lemma 2.1 / HLS Prop. 14 & App. A) and the single-cube
   free-particle Neumann Gibbs bound (`cube_svsT`, Section 2.1 `eq:SvsT`, Ruelle 1969),
   with single-cube constant `C_cube` depending only on `g`. -/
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
