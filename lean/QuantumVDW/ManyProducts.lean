module

public import QuantumVDW.ProductPayoff

/-!
# Products over finitely many regions with short corridors
## version 0.10 — 20261226. Each pair of distinct regions contributes half the sum of the two directed estimates.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW
open Glue

variable {d n m : ℕ} {g : Gas d} {A B : Set (Pt d)} {v : Pt d → ℝ} {R S : ℝ}
  {ι : Type*} [Fintype ι]

def Tensor.Kernel.flip (K : Tensor.Kernel d ι) : Tensor.Kernel d ι :=
  ⟨K.right, K.left, K.coeff, K.right_bm, K.left_bm⟩

lemma Tensor.Kernel.flip_value (K : Tensor.Kernel d ι) (x y : Pt d) :
    K.flip.value x y = K.value y x :=
  Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

namespace Canonical

lemma symmetric_gain (K : Tensor.Kernel d ι) (w : Canonical g A n) (u : Canonical g B m)
    (hR : 1 ≤ R) (hAB : Apart A B R) (hv : IsShortForce v S) (μ : ℝ)
    (hK : ∀ x ∈ A, ∀ y ∈ B, v (x-y) ≤ -K.value x y)
    (hK' : ∀ x ∈ B, ∀ y ∈ A, v (x-y) ≤ -K.value x y) :
    w.payoff v μ + u.payoff v μ + (gain K w u + gain K u w)/2 ≤
      (w.product u hR hAB).payoff v μ := by
  have h1 := product_payoff_gain K w u hR hAB hv μ hK
  have h2 := product_payoff_gain K.flip w u hR hAB hv μ (fun x hx y hy => by
    rw [Tensor.Kernel.flip_value,← hv.even,neg_sub]
    exact hK' y hy x hx)
  have he : gain K.flip w u = gain K u w := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Tensor.Kernel.flip,mul_comm]
  rw [he] at h2
  linarith

variable {Z : Type*} [DecidableEq Z] {D : Z → Set (Pt d)} {N : Z → ℕ}

def sumGain (K : Tensor.Kernel d ι) (w : ∀ i, Canonical g (D i) (N i)) (s : Finset Z) :=
  ∑ i ∈ s, ∑ j ∈ s, if i ≠ j then gain K (w i) (w j) else 0

lemma sumGain_insert (K : Tensor.Kernel d ι) (w : ∀ i, Canonical g (D i) (N i))
    {s : Finset Z} {z : Z} (hz : z ∉ s) :
    sumGain K w (insert z s) = sumGain K w s + (∑ j ∈ s, gain K (w z) (w j)) +
      ∑ i ∈ s, gain K (w i) (w z) := by
  unfold sumGain
  simp only [Finset.sum_insert hz,ne_eq,not_true_eq_false,ite_false,zero_add,
    Finset.sum_add_distrib]
  have h1 (i) (hi : i ∈ s) : z ≠ i := by rintro rfl; contradiction
  rw [Finset.sum_congr (rfl : s = s)
    (f := fun j => if ¬z = j then gain K (w z) (w j) else 0)
    (g := fun j => gain K (w z) (w j)) (fun j hj => ite_eq_left (h1 j hj)),
    Finset.sum_congr (rfl : s = s) (f := fun i => if ¬i = z then gain K (w i) (w z) else 0)
    (g := fun i => gain K (w i) (w z)) (fun i hi => ite_eq_left (h1 i hi).symm)]
  ring

omit [DecidableEq Z] in
lemma gain_sum (K : Tensor.Kernel d ι) (w : ∀ i, Canonical g (D i) (N i))
    {s : Finset Z} {u : Canonical g A n} (q : Canonical g B m)
    (hc : ∀ f, BM f → u.count f = ∑ i ∈ s, (w i).count f) :
    gain K u q = ∑ i ∈ s, gain K (w i) q ∧ gain K q u = ∑ i ∈ s, gain K q (w i) := by
  constructor
  · unfold gain
    rw [Finset.sum_comm (s := s)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hc _ (K.left_bm i),Finset.sum_mul,Finset.mul_sum]
  · unfold gain
    rw [Finset.sum_comm (s := s)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hc _ (K.right_bm i),Finset.mul_sum,Finset.mul_sum]

theorem many (K : Tensor.Kernel d ι) (w : ∀ i, Canonical g (D i) (N i))
    (hR : 1 ≤ R) (hD : ∀ i j, i ≠ j → Apart (D i) (D j) R) (hv : IsShortForce v S)
    (μ : ℝ) (hK : ∀ i j, i ≠ j → ∀ x ∈ D i, ∀ y ∈ D j, v (x-y) ≤ -K.value x y)
    (s : Finset Z) :
    ∃ u : Canonical g (⋃ i ∈ s, D i) (∑ i ∈ s, N i),
      (∑ i ∈ s, (w i).payoff v μ) + sumGain K w s / 2 ≤ u.payoff v μ ∧
      ∀ f, BM f → u.count f = ∑ i ∈ s, (w i).count f := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    refine ⟨pure (vacuum_unit g _),?_,?_⟩
    · simp [sumGain,pure_payoff,vacuum_energy]
    · intro f _
      simp [count,pure,Tensor.observed,Slice.meanPotential,Tensor.site]
  | insert z s hz ih =>
    obtain ⟨u,hu,hc⟩ := ih
    have hn (i) (hi : i ∈ s) : z ≠ i := by rintro rfl; contradiction
    have hd : Apart (D z) (⋃ i ∈ s,D i) R := by
      intro x hx y hy
      obtain ⟨i,hi,hy⟩ := mem_iUnion₂.mp hy
      exact hD z i (hn i hi) _ hx _ hy
    have he := symmetric_gain K (w z) u hR hd hv μ (by
      intro x hx y hy
      obtain ⟨i,hi,hy⟩ := mem_iUnion₂.mp hy
      exact hK z i (hn i hi) _ hx _ hy) (by
      intro x hx y hy
      obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
      exact hK i z (hn i hi).symm _ hx _ hy)
    have hs : (⋃ i ∈ insert z s,D i) = D z ∪ ⋃ i ∈ s,D i := by simp
    rw [hs, Finset.sum_insert hz]
    refine ⟨(w z).product u hR hd, ?_, fun f hf => ?_⟩
    · obtain ⟨h1,h2⟩ := gain_sum K w (w z) hc
      rw [h1,h2] at he
      rw [Finset.sum_insert hz,sumGain_insert K w hz]
      linarith
    · rw [product_count _ _ _ _ hf,hc f hf,Finset.sum_insert hz]

end Canonical
end QuantumVDW
