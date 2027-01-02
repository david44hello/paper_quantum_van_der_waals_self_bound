module

public import QuantumVDW.RegistryDefs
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


/-- Total kinetic energy of discarded corridor particles in `D`. -/
def corrKin {L : ℝ} (g : Gas d) (D : Set (Pt d)) (w : Corridor.Mask d)
    (u : Canonical g (cube d L) n) : ℝ :=
  g.K * ∑ i, u.p i * ∑ a : Fin n → Bool, ∑ σ,
    ∫ y, Corridor.gradPart (w.piece (u.wave i) a) σ (Corridor.selected D y \ Slice.fiber a true) y


end QuantumVDW.Fock

