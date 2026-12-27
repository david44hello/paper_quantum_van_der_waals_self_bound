module

public import QuantumVDW.DomainProduct

/-!
# Stability of the attraction between independent pieces
## version 0.10 — 20261226. A bound on the combined occupation in each cell suffices. A missing particle is charged through one row and one column.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Kac
open GridCut
variable {d t : ℕ} {g : Gas d} {h γ α L A : ℝ} {u v a b : Cell d t → ℝ}
  {Z : Type*} [Fintype Z]

def rate (g : Gas d) (α γ h A : ℝ) := α * (total false g.J (γ*h) / h^d) * A

lemma row_budget (hα : 0 ≤ α) (hh : 0 < h) (hg : 0 < γ) (h1 : γ*h ≤ 1)
    (ha : 0 ≤ A) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, v i ≤ A) :
    between g α γ h u v ≤ rate g α γ h A * ∑ i, u i := by
  have hδ : 0 < γ*h := by positivity
  rw [between,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  calc _ ≤ ∑ j, α * (coeff false g.J (γ*h) i j / h^d) * (u i * A) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (hv j) (hu i)) (mul_nonneg hα (div_nonneg (coeff_nn g.long hδ _ _ _) (by positivity)))
    _ = α * ((∑ j, coeff false g.J (γ*h) i j) / h^d) * A * u i := by
        rw [← Finset.sum_mul,← Finset.mul_sum,← Finset.sum_div]; ring
    _ ≤ _ := by
        unfold rate
        have := hu i
        gcongr
        exact row_le g.long hδ h1 false i

lemma col_budget (hα : 0 ≤ α) (hh : 0 < h) (hg : 0 < γ) (h1 : γ*h ≤ 1)
    (ha : 0 ≤ A) (hu : ∀ i, u i ≤ A) (hv : ∀ i, 0 ≤ v i) :
    between g α γ h u v ≤ rate g α γ h A * ∑ i, v i := by
  have hδ : 0 < γ*h := by positivity
  rw [between,Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  calc _ ≤ ∑ i, α * (coeff false g.J (γ*h) i j / h^d) * (A * v j) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (hu i) (hv j)) (mul_nonneg hα (div_nonneg (coeff_nn g.long hδ _ _ _) (by positivity)))
    _ = α * ((∑ i, coeff false g.J (γ*h) i j) / h^d) * A * v j := by
        rw [← Finset.sum_mul,← Finset.mul_sum,← Finset.sum_div]; ring
    _ ≤ _ := by
        unfold rate
        have := hv j
        gcongr
        exact column_le g.long hδ h1 false j

lemma between_both (g : Gas d) (α γ h : ℝ) (u v : Z → Cell d t → ℝ) :
    (∑ i, ∑ j, between g α γ h (u i) (v j)) =
      between g α γ h (∑ i, u i) (∑ j, v j) := by
  have hr i : (∑ j, between g α γ h (u i) (v j)) = between g α γ h (u i) (∑ j, v j) := by
    unfold between
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    simp only [Finset.sum_apply,Finset.mul_sum]
  simp_rw [hr]
  unfold between
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Finset.sum_apply]
  rw [Finset.sum_mul,Finset.mul_sum]

lemma between_nn (hα : 0 ≤ α) (hh : 0 < h) (hg : 0 < γ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) :
    0 ≤ between g α γ h u v := by
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  exact mul_nonneg (mul_nonneg hα (div_nonneg (coeff_nn g.long (by positivity) _ i j)
    (by positivity))) (mul_nonneg (hu _) (hv _))

lemma between_diff (g : Gas d) (α γ h : ℝ) (u v a b : Cell d t → ℝ) :
    between g α γ h u v - between g α γ h a b =
      between g α γ h (u-a) v + between g α γ h a (v-b) := by
  simp only [between,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,Pi.sub_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem bonus_loss [DecidableEq Z] (hα : 0 ≤ α) (hh : 0 < h) (hg : 0 < γ) (h1 : γ*h ≤ 1)
    (ha : 0 ≤ A) {u v : Z → Cell d t → ℝ} (h0 : ∀ z i, 0 ≤ v z i)
    (hle : ∀ z i, v z i ≤ u z i) (hm : ∀ i, ∑ z, u z i ≤ A) :
    bonus g α γ h u / 2 ≤ bonus g α γ h v / 2 +
      rate g α γ h A * ∑ z, ∑ i, (u z i - v z i) := by
  let r := fun z => u z - v z
  have hn z i : 0 ≤ r z i := sub_nonneg.mpr (hle z i)
  have hs i : 0 ≤ (∑ z, r z) i := by
    rw [Finset.sum_apply]
    exact Finset.sum_nonneg fun z _ => hn z i
  have hu i : (∑ z, u z) i ≤ A := by rw [Finset.sum_apply]; exact hm i
  have hv i : (∑ z, v z) i ≤ A := by
    rw [Finset.sum_apply]
    exact (Finset.sum_le_sum fun z _ => hle z i).trans (hm i)
  have he : bonus g α γ h u - bonus g α γ h v ≤
      (∑ i, ∑ j, between g α γ h (r i) (u j)) + ∑ i, ∑ j, between g α γ h (v i) (r j) := by
    simp only [bonus,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    split
    · exact (between_diff g α γ h _ _ _ _).le
    · rw [sub_self]
      exact add_nonneg (between_nn hα hh hg (hn i) (fun b => (h0 j b).trans (hle j b)))
        (between_nn hα hh hg (h0 i) (hn j))
  rw [between_both,between_both] at he
  have he' := he.trans (add_le_add (row_budget hα hh hg h1 ha hs hu)
    (col_budget hα hh hg h1 ha hv hs))
  have hid : (∑ i, (∑ z, r z) i) = ∑ z, ∑ i, (u z i - v z i) := by
    simp only [Finset.sum_apply,r,Pi.sub_apply]
    exact Finset.sum_comm
  rw [hid] at he'
  linarith

end QuantumVDW.Kac
