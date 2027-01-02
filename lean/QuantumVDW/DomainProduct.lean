module

public import QuantumVDW.DomainTrial

/-!
# Combining domain trials
## version 0.10 — 20261226. Each trial can be given by a family of subsystems with fluctuating particle count.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Kac
open GridCut
variable {d t : ℕ} {g : Gas d} {h γ α L μ : ℝ}
  {Z : Type*} {D : Z → Set (Pt d)} {p : Z → ℝ} {u : Z → Cell d t → ℝ}

lemma test_sum (s : Finset Z) (u : Z → Cell d t → ℝ) (f : Cell d t → ℝ) :
    test f (∑ z ∈ s, u z) = ∑ z ∈ s, test f (u z) := by
  simp only [test,Finset.sum_apply,Finset.mul_sum]
  exact Finset.sum_comm

lemma bonus_sum (s : Finset Z) (v : Cell d t → ℝ) (u : Z → Cell d t → ℝ) :
    bonusPair g α γ h v (∑ z ∈ s, u z) = ∑ z ∈ s, bonusPair g α γ h v (u z) := by
  have he (w : Cell d t → ℝ) : bonusPair g α γ h v w = test (price g α γ h v) w := by
    have h' := reprice g α γ h w v 0
    rw [zero_add,show test 0 w = 0 by simp [test],zero_add,bonus_comm] at h'
    exact h'.symm
  simp_rw [he]
  exact test_sum _ _ _

variable [DecidableEq Z]

def cross (g : Gas d) (α γ h : ℝ) (s : Finset Z) (u : Z → Cell d t → ℝ) :=
  ∑ i ∈ s, ∑ j ∈ s, if i ≠ j then between g α γ h (u i) (u j) else 0

lemma cross_insert (g : Gas d) (α γ h : ℝ) (s : Finset Z) (u : Z → Cell d t → ℝ)
    {z : Z} (hz : z ∉ s) :
    cross g α γ h (insert z s) u / 2 =
      cross g α γ h s u / 2 + bonusPair g α γ h (u z) (∑ i ∈ s, u i) := by
  rw [bonus_sum]
  let q := fun i j => between g α γ h (u i) (u j)
  change (∑ i ∈ insert z s, ∑ j ∈ insert z s, if i ≠ j then q i j else 0)/2 = _
  simp only [Finset.sum_insert hz,ne_eq,not_true_eq_false,ite_false,zero_add,
    Finset.sum_add_distrib]
  have hn (i) (hi : i ∈ s) : z ≠ i := by rintro rfl; contradiction
  rw [Finset.sum_congr (rfl : s = s)
    (f := fun i => if ¬z = i then q z i else 0) (g := fun i => q z i)
    (fun i hi => ite_eq_left (hn i hi)),
    Finset.sum_congr (rfl : s = s)
    (f := fun i => if ¬i = z then q i z else 0) (g := fun i => q i z)
    (fun i hi => ite_eq_left (hn i hi).symm)]
  have he : (∑ i ∈ s, bonusPair g α γ h (u z) (u i)) =
      ((∑ i ∈ s, q z i) + ∑ i ∈ s, q i z) / 2 := by
    simp only [bonusPair,← Finset.sum_div, Finset.sum_add_distrib,q]
  rw [he]
  unfold cross
  unfold q
  ring

theorem attainable_many (hα : 0 < α) (hg : 0 < γ) (hh : 1 ≤ h)
    (hD : ∀ i j, i ≠ j → Canonical.Apart (D i) (D j) g.r)
    (hw : ∀ i, Attainable g (g.potential α γ) μ h (D i) (p i) (u i)) (s : Finset Z) :
    Attainable g (g.potential α γ) μ h (⋃ i ∈ s, D i)
      ((∑ i ∈ s, p i) + cross g α γ h s u / 2) (∑ i ∈ s, u i) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa [cross] using attainable_zero (d := d) (t := t) g (g.potential α γ) μ h ∅
  | insert z s hz ih =>
    have hd : Canonical.Apart (D z) (⋃ i ∈ s,D i) g.r := by
      intro x hx y hy
      obtain ⟨i,hi,hy⟩ := mem_iUnion₂.mp hy
      exact hD z i (by rintro rfl; contradiction) x hx y hy
    have hs : (⋃ i ∈ insert z s,D i) = D z ∪ ⋃ i ∈ s,D i := by simp
    rw [hs,Finset.sum_insert hz,Finset.sum_insert hz,cross_insert g α γ h s u hz,
      ← add_assoc,add_assoc (p z) (∑ i ∈ s, p i)]
    exact attainable_product hα hg hh hd (hw z) ih

theorem domain_bound [Fintype Z] (hα : 0 < α) (hg : 0 < γ) (hh : 1 ≤ h)
    (hD : ∀ i j, i ≠ j → Canonical.Apart (D i) (D j) g.r)
    (hc : ∀ i, D i ⊆ cube d L) (hb : BddAbove (payoffs g (g.potential α γ) μ L))
    (hw : ∀ i, Attainable g (g.potential α γ) μ h (D i) (p i) (u i)) :
    (∑ i, p i) + bonus g α γ h u / 2 ≤ g.tot (g.potential α γ) μ L := by
  have ht : ∀ v : Cell d t → ℝ, test 0 v = 0 := fun v => by simp [test]
  have H := attainable_many hα hg hh hD hw Finset.univ 0 (g.tot (g.potential α γ) μ L)
    (fun n w => by
      rw [ht,add_zero]
      exact (w.mono (iUnion₂_subset fun i _ => hc i)).payoff_le hb)
  rwa [ht,add_zero] at H

end QuantumVDW.Kac
