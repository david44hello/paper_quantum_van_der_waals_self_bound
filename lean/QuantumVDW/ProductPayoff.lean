module

public import QuantumVDW.ProductKernel

/-!
# Canonical payoff including interactions between distinct domains
## version 0.10 — 20261226. The entropy is additive. The interaction bound uses products of the two mean occupations.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Canonical
open Glue
variable {d n m : ℕ} {g : Gas d} {A B : Set (Pt d)} {v : Pt d → ℝ} {R S : ℝ}
  {ι : Type*} [Fintype ι]

def count (w : Canonical g A n) (f : Pt d → ℝ) := ∑ i, w.p i * Tensor.observed (w.wave i) f

def gain (K : Tensor.Kernel d ι) (w : Canonical g A n) (u : Canonical g B m) :=
  ∑ i, K.coeff i * (w.count (K.left i) * u.count (K.right i))

lemma product_count (w : Canonical g A n) (u : Canonical g B m) (hR : 1 ≤ R)
    (hAB : Apart A B R) {f : Pt d → ℝ} (hf : BM f) :
    (w.product u hR hAB).count f = w.count f + u.count f := by
  change (∑ p : w.Index × u.Index, w.p p.1 * u.p p.2 *
    Tensor.observed (Tensor.product g (w.wave p.1) (u.wave p.2)) f) = _
  rw [Fintype.sum_prod_type]
  calc _ = ∑ i, ∑ j, (w.p i * Tensor.observed (w.wave i) f * u.p j +
            w.p i * (u.p j * Tensor.observed (u.wave j) f)) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [Tensor.observed_product hR hAB (w.unit i) (u.unit j) hf]
              ring
    _ = _ := by simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,
        w.trace,u.trace,mul_one,one_mul,count]

lemma mean_gain (K : Tensor.Kernel d ι) (w : Canonical g A n) (u : Canonical g B m) :
    (∑ i, ∑ j, w.p i * u.p j * K.credit (w.wave i) (u.wave j)) = gain K w u := by
  simp only [gain,Tensor.Kernel.credit, Finset.mul_sum]
  conv_lhs =>
    enter [2,i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold count
  rw [Finset.sum_mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

theorem product_payoff_gain (K : Tensor.Kernel d ι) (w : Canonical g A n) (u : Canonical g B m)
    (hR : 1 ≤ R) (hAB : Apart A B R) (hv : IsShortForce v S) (μ : ℝ)
    (hK : ∀ x ∈ A, ∀ y ∈ B, v (x-y) ≤ -K.value x y) :
    w.payoff v μ + u.payoff v μ + gain K w u ≤ (w.product u hR hAB).payoff v μ := by
  let a := fun i => w.p i * (μ * n - g.energy v (w.wave i)) + g.T * Real.negMulLog (w.p i)
  let b := fun j => u.p j * (μ * m - g.energy v (u.wave j)) + g.T * Real.negMulLog (u.p j)
  have he : (∑ i, ∑ j, (a i * u.p j + w.p i * b j)) = w.payoff v μ + u.payoff v μ := by
    change _ = (∑ i, a i) + ∑ j, b j
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,
      w.trace,u.trace,mul_one,one_mul]
  change _ ≤ ∑ p : w.Index × u.Index,
    (w.p p.1 * u.p p.2 * (μ * ((n+m : ℕ) : ℝ) -
      g.energy v (Tensor.product g (w.wave p.1) (u.wave p.2))) +
      g.T * Real.negMulLog (w.p p.1 * u.p p.2))
  rw [Fintype.sum_prod_type,← he,← mean_gain,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := Tensor.product_energy_le K hR hAB (w.unit i) (u.unit j) hv hK
  rw [Real.negMulLog_mul,Nat.cast_add]
  unfold a b
  linarith [mul_le_mul_of_nonneg_left h (mul_nonneg (w.nonneg i) (u.nonneg j))]

end QuantumVDW.Canonical
