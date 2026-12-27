module

public import QuantumVDW.ProductMean

/-!
# The attraction between particles in distinct regions
## version 0.10 — 20261226. A lower bound by a finite sum of products gives a lower bound on the attraction of independent copies.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Tensor
open Slice Glue
variable {d n m : ℕ} {g : Gas d} {A B : Set (Pt d)} {ψ : Sector g n} {χ : Sector g m}
  {R S : ℝ} {v : Pt d → ℝ}

lemma interaction_cross (v : Pt d → ℝ) (x : Position d (n+m)) :
    interaction v x = interaction v (x ∘ Fin.castAdd m) + interaction v (x ∘ Fin.natAdd n)
      + ∑ i : Fin n, ∑ j : Fin m, v (x (Fin.castAdd m i) - x (Fin.natAdd n j)) := by
  have h1 (i : Fin n) (j : Fin m) : Fin.castAdd m i < Fin.natAdd n j := by
    rw [Fin.lt_def]
    simp only [Fin.val_castAdd,Fin.val_natAdd]
    omega
  unfold interaction
  rw [Fin.sum_univ_add,add_right_comm,← Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_add]
    simp only [h1,ite_true]
    rfl
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.sum_univ_add]
    simp [fun i => (h1 i j).not_gt]

variable {ι : Type*} [Fintype ι]

structure Kernel (d : ℕ) (ι : Type*) where
  left : ι → Pt d → ℝ
  right : ι → Pt d → ℝ
  coeff : ι → ℝ
  left_bm : ∀ i, BM (left i)
  right_bm : ∀ i, BM (right i)

namespace Kernel

def value (K : Kernel d ι) (x y : Pt d) := ∑ i, K.coeff i * K.left i x * K.right i y

def across (K : Kernel d ι) (n m : ℕ) (x : Position d (n+m)) :=
  ∑ i, K.coeff i * outer (n := n) (m := m) (site (K.left i)) (site (K.right i)) x

def credit (K : Kernel d ι) (ψ : Sector g n) (χ : Sector g m) :=
  ∑ i, K.coeff i * (observed ψ (K.left i) * observed χ (K.right i))

lemma across_eq (K : Kernel d ι) (x : Position d (n+m)) :
    K.across n m x = ∑ i : Fin n, ∑ j : Fin m,
      K.value (x (Fin.castAdd m i)) (x (Fin.natAdd n j)) := by
  simp only [across, outer, site, Function.comp_apply, value, Finset.sum_mul_sum]
  simp only [Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma avg_across (K : Kernel d ι) (ψ : Sector g n) (χ : Sector g m) :
    finiteAvg ψ χ (K.across n m) ∧ avg ψ χ (K.across n m) = K.credit ψ χ := by
  have h i := avg_const_mul (K.coeff i)
    (finite_outer (integrable_bm ψ (site_bm (K.left_bm i)))
      (integrable_bm χ (site_bm (K.right_bm i))))
  have hs := avg_sum (fun i => (h i).1)
  refine ⟨hs.1,hs.2.trans (Finset.sum_congr rfl fun i _ => ?_)⟩
  rw [(h i).2,avg_outer]
  rfl

end Kernel

lemma finite_avg_interaction (hR : 1 ≤ R) (hAB : Canonical.Apart A B R)
    (hp : g.normalized A ψ) (hc : g.normalized B χ) (hv : IsShortForce v S) :
    finiteAvg ψ χ (interaction v) := by
  intro τ
  obtain ⟨C,hC⟩ := hv.bounded
  let M := max C 0
  have hM : 0 ≤ M := le_max_right _ _
  have hb : ∀ x, 1 ≤ eucl x → |v x| ≤ M := fun x hx => (hC x hx).trans (le_max_left _ _)
  have hi := integrable_sq (memLp_prodVal g ψ χ τ)
  refine (hi.const_mul (↑(n+m:ℕ) * (↑(n+m:ℕ) * M))).mono'
    ((measurable_interaction hv.measurable).aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
  filter_upwards [prodVal_supp hp hc τ] with x hx
  by_cases h0 : prodVal g ψ χ τ x = 0
  · simp [h0]
  · rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg ‖prodVal g ψ χ τ x‖)]
    exact mul_le_mul_of_nonneg_right
      (abs_interaction_le hb hM (separated_join hR hAB (hx h0)).1) (sq_nonneg _)

theorem product_energy_le (K : Kernel d ι) (hR : 1 ≤ R) (hAB : Canonical.Apart A B R)
    (hp : g.normalized A ψ) (hc : g.normalized B χ) (hv : IsShortForce v S)
    (hK : ∀ x ∈ A, ∀ y ∈ B, v (x-y) ≤ -K.value x y) :
    g.energy v (product g ψ χ) ≤ g.energy v ψ + g.energy v χ - K.credit ψ χ := by
  have hdis := disjoint_closure hR hAB
  have hi := finite_avg_interaction hR hAB hp hc hv
  have hm := avg_merged hp hc (f := interaction v) (h := interaction v)
    (integrable_of_bounded hv.measurable hv.bounded hp)
    (integrable_of_bounded hv.measurable hv.bounded hc)
  have hk := K.avg_across ψ χ
  have hs := avg_sub hm.1 hk.1
  let U := fun x : Position d (n+m) =>
    interaction v (x ∘ Fin.castAdd m) + interaction v (x ∘ Fin.natAdd n) - K.across n m x
  have hpair : (product g ψ χ).pair v ≤ avg ψ χ U := by
    rw [Wave.pair,weighted_product hdis hp hc (interaction v) (interaction_perm hv.even) hi]
    refine Finset.sum_le_sum fun τ _ => integral_mono_ae (hi τ) (hs.1 τ) ?_
    filter_upwards [prodVal_supp hp hc τ] with x hx
    by_cases h0 : prodVal g ψ χ τ x = 0
    · simp [h0]
    have hx' := hx h0
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    change interaction v x ≤ U x
    unfold U
    rw [interaction_cross,K.across_eq,sub_eq_add_neg,← Finset.sum_neg_distrib]
    refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun j _ => hK _ (hx'.1.2 i) _ (hx'.2.2 j)
  unfold U at hpair
  rw [hs.2,hm.2,hk.2] at hpair
  change (product g ψ χ).pair v ≤ ψ.pair v + χ.pair v - K.credit ψ χ at hpair
  rw [Gas.energy,Gas.energy,Gas.energy,kinetic_product hdis hp hc,hp.1,hc.1]
  linarith

end QuantumVDW.Tensor
