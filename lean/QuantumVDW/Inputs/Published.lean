module

public import QuantumVDW.Box
public import QuantumVDW.Inputs.Modes

/-!
# Published inputs

The paper cites Ruelle, *Statistical Mechanics: Rigorous Results* (1969),
for the thermodynamic theory and uses the Gibbs variational principle
in finite volume. The two propositions below specify the inputs in this
project's convention. Identifying this formulation with the published
theory requires the finite-rank variational principle in the Dirichlet
form domain, including the spin and statistics sectors. That identification
has not been formally verified.

These are propositions to be supplied to theorems that use them.
We also specify the spectral conventions for partial traces and local compactness.
-/

@[expose] public section
namespace QuantumVDW.Published

/-- The pressure limit is used at each fixed finite range. -/
def ThermalLimit {d : ℕ} (g : Gas d) : Prop :=
  0 < g.T → ∀ (v : Pt d → ℝ) (R : ℝ), IsShortForce v R → BoxRegular g v

/-- The effective domain and normalization of the thermal free energy
are needed only for the reference potential. -/
def ThermalReference {d : ℕ} (g : Gas d) : Prop :=
  0 < g.T → Admissible g.reference (closePacking d)

/-- Entropy subadditivity in Fock space, with the partial trace written in
spectral coordinates. The one-particle space is a finite direct sum of
copies of a cube, with spin. The copies may have different origins.
The law and local form identities in `Modes.Reductions` specify the
observables tested on the partial trace. The inequality is the first
part of (SSA) in Section 2, citing Lieb and Ruskai and Hainzl, Lewin
and Solovej, Proposition 14. The spectral representation and the trace
identities for the quadratic form are also inputs here. -/
def FockEntropy {d : ℕ} (g : Gas d) : Prop :=
  0 < g.T → ∀ (Z : Type) [Fintype Z] [DecidableEq Z] (n : ℕ) (L : ℝ), 0 < L →
    ∀ (origin : Z → Pt d) (w : Modes.State g n (fun z => translated (cube d L) (origin z))),
      ∃ r : Modes.Reductions w, Modes.SubadditiveEntropy w r

open MeasureTheory Filter Topology

/-- Local Rellich–Kondrachov compactness, used in the proof of the last
part of Theorem 1.4. The H¹ bound is on the whole space. On any one
bounded cube the subsequence is Cauchy in L², here written out for a
finite list of complex-valued components. The maximum norm on the two
finite products makes its closed balls cubes. -/
def Rellich : Prop :=
  ∀ (d n m : ℕ) (ψ : ℕ → Wave d n m), (∃ C, ∀ k, (ψ k).mass + (ψ k).kinetic ≤ C) →
    ∀ L : ℝ, 0 < L → ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun p : ℕ × ℕ => ∑ σ, ∫ y in Metric.closedBall 0 L,
        ‖(ψ (φ p.1)).val σ y - (ψ (φ p.2)).val σ y‖ ^ 2) atTop (𝓝 0)

end QuantumVDW.Published
