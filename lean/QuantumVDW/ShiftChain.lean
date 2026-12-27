module

public import QuantumVDW.WeightedGap
public import QuantumVDW.GoodShifts

/-!
# Chaining the loss of overlap
## version 0.10 — 20261226. The first two sets of shifts control all translates in the same direction, with a constant for each fixed length.
-/

@[expose] public section
open Set Filter Topology
noncomputable section
namespace QuantumVDW.Kac
open GridCut

variable {d t n m : ℕ} {δ A : ℝ} {J : Pt d → ℝ} (a : Fin n → Cell d t)

lemma deficit_neg (u : Site d) : deficit a (-u) = deficit a u := by
  unfold deficit corr
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  simp only [show index c - index b = -u ↔ index b - index c = u by rw [← neg_sub,neg_inj],mul_comm (count a c)]

def chain : ℕ → ℝ
  | 0 => 1
  | i+1 => 2 * (chain i + 4)

lemma chain_pos (i : ℕ) : 0 < chain i := by
  induction i with
  | zero => exact one_pos
  | succ i ih => rw [chain]; positivity

lemma stride_bound (hJ : IsLongForce J) (hδ : 0 < δ) (h1 : δ ≤ 1) (base : Site d)
    (hA : 0 < A) (ha : ∀ i : ℕ, i ≤ 1 → ∀ b : Cell d m, A ≤ weight true J δ (tile base i b)) :
    A * (∑ _b : Cell d m, deficit a (stride d m)) ≤ 4 * gap a J δ := by
  have h (b : Cell d m) : deficit a (stride d m) ≤
      2 * (deficit a (tile base 0 b) + deficit a (tile base 1 b)) := by
    have he := deficit_add a (-(tile base 0 b)) (tile base 1 b)
    rw [deficit_neg,show tile base 1 b = tile base 0 b + stride d m from tile_step _ 0 _,
      neg_add_cancel_left] at he
    rw [show tile base 1 b = tile base 0 b + stride d m from tile_step _ 0 _]
    exact he
  have he := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun b _ => h b) hA.le
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at he
  have hh (i : ℕ) (hi : i ≤ 1) :=
    shift_bound a hJ hδ h1 _ (tile_inj base i) (ha i hi)
  linarith [hh 0 (by decide),hh 1 le_rfl]

theorem chain_bound (hJ : IsLongForce J) (hδ : 0 < δ) (h1 : δ ≤ 1) (base : Site d)
    (hA : 0 < A) (ha : ∀ i : ℕ, i ≤ 1 → ∀ b : Cell d m, A ≤ weight true J δ (tile base i b))
    (i : ℕ) :
    A * (∑ b : Cell d m, deficit a (tile base i b)) ≤ chain i * gap a J δ := by
  induction i with
  | zero =>
    rw [chain,one_mul]
    exact shift_bound a hJ hδ h1 _ (tile_inj _ _) (ha 0 (by decide))
  | succ i ih =>
    have h (b : Cell d m) : deficit a (tile base (i+1) b) ≤
        2 * (deficit a (tile base i b) + deficit a (stride d m)) := by
      rw [tile_step]
      exact deficit_add _ _ _
    have he := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun b _ => h b) hA.le
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at he
    rw [chain]
    linarith [stride_bound a hJ hδ h1 base hA ha]

theorem chain_total (hd : 0 < d) (hJ : IsLongForce J) (hδ : 0 < δ) (h1 : δ ≤ 1) (base : Site d)
    (hA : 0 < A) (ha : ∀ i : ℕ, i ≤ 1 → ∀ b : Cell d m, A ≤ weight true J δ (tile base i b))
    (L : ℕ) :
    A * ((L:ℝ) * (m:ℝ)^d * normSq a - (n:ℝ)^2) ≤
      (∑ i : Fin L, chain i.val) * gap a J δ := by
  let f := fun p : Fin L × Cell d m => tile base p.1.val p.2
  have hc := corr_sum a (Finset.univ.image f)
  rw [Finset.sum_image (tile_disjoint hd base).injOn, Fintype.sum_prod_type] at hc
  have he := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin L) _ =>
    chain_bound a hJ hδ h1 base hA ha i.val
  rw [← Finset.mul_sum,← Finset.sum_mul] at he
  have hh : Fintype.card (Cell d m) = m ^ d := by simp [Cell]
  simp only [deficit,Finset.sum_sub_distrib,Finset.sum_const, Finset.card_univ,hh,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow] at he
  dsimp only at hc
  linarith [mul_le_mul_of_nonneg_left hc hA.le]

end QuantumVDW.Kac
