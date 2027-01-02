module

public import QuantumVDW.SeamBound

/-!
# Displacement sums on an expanding board
## version 0.10 — 20261226. All rows a fixed distance from the exterior contain every displacement that contributes. The other rows have a uniform bound.
-/

@[expose] public section
open Set
noncomputable section
namespace QuantumVDW.Glue
open Kac GridCut Corridor
variable {d t m : ℕ} {F : Site d → ℝ}

def core (d t m : ℕ) := (Finset.univ : Finset (Cell d t)).image (interiorCell m)
def pad (d t m : ℕ) := (Finset.univ : Finset (Cell d (t+2*m))) \ core d t m
def row (b : Cell d t) := (Finset.univ : Finset (Cell d t)).image fun c => index c - index b

lemma in_row (b : Cell d t) (k : Site d) (hk : k ∈ radiusSet d m) :
    k ∈ row (interiorCell m b) := by
  have hb (i : Fin d) : -(m:ℤ) ≤ k i ∧ k i ≤ m := abs_le.mp (mem_radius.mp hk i)
  let c : Cell d (t+2*m) :=
    fun i => ⟨(((b i).val:ℤ) + m + k i).toNat, by have := hb i; have := (b i).isLt; omega⟩
  refine Finset.mem_image.mpr ⟨c,Finset.mem_univ _,?_⟩
  funext i
  have := hb i
  simp only [Pi.sub_apply,index,interiorCell,c,Nat.cast_add]
  omega

lemma core_interior (hm : 1 ≤ m) {b : Cell d (t+2*m)} (hb : b ∈ core d t m) :
    index b ∉ boundaryCells (board d (t+2*m)) := by
  classical
  intro h
  obtain ⟨_,c,hc,hl⟩ := Finset.mem_filter.mp h
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hb
  have hk : c - index (interiorCell m a) ∈ radiusSet d m :=
    mem_radius.mpr fun j => (hl j).trans (by exact_mod_cast hm)
  obtain ⟨b,_,he⟩ := Finset.mem_image.mp (in_row a _ hk)
  exact hc (Finset.mem_image.mpr ⟨b,Finset.mem_univ _,sub_left_inj.mp he⟩)

lemma card_pad (d t m : ℕ) : ((pad d t m).card:ℝ) = (↑t+2*(m:ℝ))^d - (t:ℝ)^d := by
  have h : core d t m ⊆ Finset.univ := Finset.subset_univ _
  rw [pad,Finset.card_sdiff_of_subset h,Nat.cast_sub (Finset.card_le_card h),core,
    Finset.card_image_of_injective _ (interior_inj m)]
  simp [Cell]

lemma outside_pad (d t : ℕ) (hm : 1 ≤ m) :
    outside d (t+2*m) ≤ ((pad d t m).card:ℝ) := by
  classical
  rw [outside_eq, ← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  norm_cast
  refine Finset.card_le_card fun b hb => ?_
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hc =>
    core_interior hm hc (Finset.mem_filter.mp hb).2⟩

lemma row_sum (F : Site d → ℝ) (b : Cell d t) :
    (∑ c : Cell d t, F (index c-index b)) = ∑ k ∈ row b, F k := by
  symm
  exact Finset.sum_image (fun _ _ _ _ h => index_injective (sub_left_inj.mp h))

lemma row_intersect (hF : ∀ k ∉ radiusSet d m, F k = 0) (b : Cell d t) :
    (∑ c : Cell d t, F (index c-index b)) = ∑ k ∈ row b ∩ radiusSet d m, F k := by
  rw [row_sum]
  symm
  exact Finset.sum_subset Finset.inter_subset_left fun k hk hn => hF k
    (fun he => hn (Finset.mem_inter.mpr ⟨hk,he⟩))

lemma row_deficit (hF : ∀ k ∉ radiusSet d m, F k = 0) (b : Cell d t) :
    (∑ k ∈ radiusSet d m, F k) - (∑ c : Cell d t, F (index c-index b)) ≤
      ∑ k ∈ radiusSet d m, |F k| := by
  rw [row_intersect hF,← Finset.sum_sdiff_eq_sub Finset.inter_subset_right]
  refine (Finset.sum_le_sum (fun k _ => le_abs_self (F k))).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => abs_nonneg _)

lemma board_deficit (hF : ∀ k ∉ radiusSet d m, F k = 0) (t : ℕ) :
    ((t:ℝ)+2*m)^d * (∑ k ∈ radiusSet d m, F k) -
      (∑ b : Cell d (t+2*m), ∑ c : Cell d (t+2*m), F (index c - index b)) ≤
      (pad d t m).card * ∑ k ∈ radiusSet d m, |F k| := by
  let I := ∑ k ∈ radiusSet d m, F k
  let Q := fun b : Cell d (t+2*m) => I - ∑ c : Cell d (t+2*m), F (index c-index b)
  have he : ∑ b ∈ pad d t m, Q b = ∑ b, Q b := by
    refine Finset.sum_subset (Finset.subset_univ _) fun b hb hn => ?_
    have hc : b ∈ core d t m := by
      by_contra hn'
      exact hn (Finset.mem_sdiff.mpr ⟨hb,hn'⟩)
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hc
    unfold Q
    rw [row_intersect hF,Finset.inter_eq_right.mpr (fun k hk => in_row a k hk),sub_self]
  have hi : ∑ _b : Cell d (t+2*m), I = ((t:ℝ)+2*m)^d * I := by simp [Cell]
  have hl := Finset.sum_le_sum (s := pad d t m) fun b _ => row_deficit hF b
  rw [Finset.sum_const,nsmul_eq_mul] at hl
  change ((t:ℝ)+2*m)^d * I - _ ≤ _
  rw [← hi, ← Finset.sum_sub_distrib, ← he]
  exact hl

end QuantumVDW.Glue
