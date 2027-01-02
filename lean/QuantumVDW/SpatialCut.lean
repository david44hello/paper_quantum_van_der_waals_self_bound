module

public import QuantumVDW.WallStatistics

/-!
# Spatial conditions for a cut of the finite trial
## version 0.10 — 20261226. The conditions use only conditional probabilities, positions, occupation numbers, and the given wave. The conversion to normalized measured pieces is proved here.
-/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace QuantumVDW.Walls.Field
open Kac Slice Corridor Glue
variable {d n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    {g : Gas d} {ψ : Sector g n} {U : Set (Pt d)}
    {α γ h r c ε A η W ζ : ℝ}

structure CutData (I : Type) (d : ℕ) where
  count : ℕ
  read : (I → Fin 2) → Fin count
  keep : Fin count → Finset (Site d)
  drop : Fin count → Finset (Site d)
  wallCount : ℝ

structure Adequate (M : Field d n I) (hp : g.normalized U ψ) (R j : ℕ)
    (α γ h r c ε η A : ℝ) (Q : CutData I d) : Prop where
  visible : Reads M.loc R j Q.read
  support : ∀ z, U ⊆ region h (Q.keep z ∪ Q.drop z)
  disjoint : ∀ z, Disjoint (Q.keep z) (Q.drop z)
  size : M.areaAt hp R (j+1) ≤ Q.wallCount
  retained : (n:ℝ)/2 ≤ ∑ z, ∑ b ∈ Q.keep z, M.particles Q.read ψ h z b
  variance : (∑ z, ∑ b ∈ Q.keep z, M.deviation Q.read ψ h (r*h^d) z b) ≤
    (η*h^d)^2 * mass (M.output Q.read hp) Q.keep
  exposed : WallBound g α γ h (M.output Q.read hp) Q.keep Q.wallCount
  price : 2*A*h^d*Q.wallCount ≤ ∑ z, M.credit Q.read ψ α γ h r c ε z (Q.keep z) (Q.drop z)

theorem pieces {R j : ℕ} {M : Field d n I} (hp : g.normalized U ψ) (hg : 0 < γ)
    {Q : CutData I d} (hQ : M.Adequate hp R j α γ h r c ε η A Q)
    (hc : M.Controlled hp R j (A*h^d*Q.wallCount + ζ)) (hz : 0 < ζ) :
    ∃ (P : Piece g n) (T : Fin P.count → Finset (Site d)),
      Selected P T α γ h r c ε η A ζ ψ := by
  obtain ⟨P,hP,hcost⟩ := hc _ Q.read hQ.visible
  let Y : Piece g n := {
    count := Q.count
    wave := P.state
    unit := fun i => normalized_mono (P.unit i) (subset_univ _)
    law := P.weight
    domain := Q.keep
    wall := Q.wallCount }
  have hw := M.output_eq Q.read hp hP
  refine ⟨Y,Q.drop,⟨fun i => normalized_mono (P.unit i) (hQ.support i),hQ.disjoint⟩,?_,?_,?_,?_,?_⟩
  · change (n:ℝ)/2 ≤ retained P.state h P.weight Q.keep
    simp only [retained,sumSeed,Law.mean,Finset.mul_sum,M.particles_eq _ hP]
    exact hQ.retained
  · change Glue.Dense g r h η P.state P.weight Q.keep
    unfold Glue.Dense sumSeed
    rw [show (P.weight.mean fun z => ∑ b ∈ Q.keep z, variance (P.state z) h (r*h^d) b) =
        ∑ z, ∑ b ∈ Q.keep z, M.deviation Q.read ψ h (r*h^d) z b by
      simp only [Law.mean,Finset.mul_sum,M.deviation_eq _ hP],hw]
    exact hQ.variance
  · change WallBound g α γ h P.weight Q.keep Q.wallCount
    rw [hw]
    exact hQ.exposed
  · change 2*A*h^d*Q.wallCount - ζ ≤ P.weight.mean fun z =>
      netPayment g α γ h r c ε (P.state z) (Q.keep z) (Q.drop z)
    simp only [Law.mean,M.credit_eq _ hP]
    exact (sub_le_self _ hz.le).trans hQ.price
  · change (P.weight.mean fun z => g.energy (g.potential α γ) (P.state z)) ≤
      g.energy (g.potential α γ) ψ + A*h^d*Q.wallCount + ζ
    rw [add_assoc]
    exact hcost _ (g.finite_potential α hg)

end QuantumVDW.Walls.Field
