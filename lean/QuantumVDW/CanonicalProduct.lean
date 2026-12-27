module

public import QuantumVDW.Canonical
public import QuantumVDW.Tensor.Overlap

/-!
# Independent products in separate regions
## version 0.10 — 20261226. The particle numbers are fixed in each region and the components have product probabilities.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Canonical
variable {d n m : ℕ} {g : Gas d} {A B : Set (Pt d)} {v : Pt d → ℝ} {R : ℝ}

def Apart (A B : Set (Pt d)) (R : ℝ) := ∀ x ∈ A, ∀ y ∈ B, R ≤ eucl (x - y)

def product (w : Canonical g A n) (u : Canonical g B m) (hR : 1 ≤ R) (hAB : Apart A B R) :
    Canonical g (A ∪ B) (n+m) where
  Index := w.Index × u.Index
  wave i := Tensor.product g (w.wave i.1) (u.wave i.2)
  p i := w.p i.1 * u.p i.2
  unit i := Tensor.normalized_product hR hAB (w.unit _) (u.unit _)
  orth := by
    intro i j hn
    have hd : Disjoint A B := (Tensor.disjoint_closure hR hAB).mono subset_closure subset_closure
    rw [Tensor.overlap_product hd (w.unit _) (u.unit _) (w.unit _) (u.unit _)]
    by_cases h : i.1 = j.1
    · rw [u.orth _ _ (fun hh => hn (Prod.ext h hh)),mul_zero]
    · rw [w.orth _ _ h, zero_mul]
  nonneg i := mul_nonneg (w.nonneg _) (u.nonneg _)
  trace := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,w.trace,u.trace,mul_one]

lemma product_energy (hv : IsShortForce v R) (hAB : Apart A B R)
    {ψ : Sector g n} {χ : Sector g m} (hp : g.normalized A ψ) (hc : g.normalized B χ) :
    g.energy v (Tensor.product g ψ χ) = g.energy v ψ + g.energy v χ := by
  rw [Gas.energy,Gas.energy,Gas.energy, Tensor.kinetic_product (Tensor.disjoint_closure hv.one_le hAB) hp hc,
    Tensor.pair_product hv.one_le hv.even hv.range hAB hp hc
      (Tensor.integrable_of_bounded hv.measurable hv.bounded hp)
      (Tensor.integrable_of_bounded hv.measurable hv.bounded hc),hp.1,hc.1]
  ring

theorem product_payoff (w : Canonical g A n) (u : Canonical g B m)
    (hv : IsShortForce v R) (hAB : Apart A B R) (μ : ℝ) :
    (w.product u hv.one_le hAB).payoff v μ = w.payoff v μ + u.payoff v μ := by
  let a := fun i => w.p i * (μ * n - g.energy v (w.wave i)) + g.T * Real.negMulLog (w.p i)
  let b := fun j => u.p j * (μ * m - g.energy v (u.wave j)) + g.T * Real.negMulLog (u.p j)
  change (∑ p : w.Index × u.Index,
    (w.p p.1 * u.p p.2 * (μ * ((n+m : ℕ) : ℝ) -
      g.energy v (Tensor.product g (w.wave p.1) (u.wave p.2))) +
      g.T * Real.negMulLog (w.p p.1 * u.p p.2))) = (∑ i, a i) + ∑ j, b j
  rw [Fintype.sum_prod_type]
  calc _ = ∑ i, ∑ j, (a i * u.p j + w.p i * b j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [product_energy hv hAB (w.unit i) (u.unit j),Real.negMulLog_mul,Nat.cast_add]
            unfold a b
            ring
    _ = _ := by simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,
        w.trace,u.trace,mul_one,one_mul]

end QuantumVDW.Canonical
