module

public import QuantumVDW.KacBounds

/-!
# Translation differences of a finite occupation field
## version 0.10 — 20261226. Use a common finite set containing the supports of the translated fields and extend occupations by zero.
-/

@[expose] public section
open Set Filter Topology
noncomputable section
namespace QuantumVDW.Kac
open GridCut
variable {d t n : ℕ} (a : Fin n → Cell d t)

def normSq := ∑ b, count a b ^ 2

def corr (u : Site d) :=
  ∑ b, ∑ c, if index b - index c = u then count a b * count a c else 0

def deficit (u : Site d) := normSq a - corr a u

def shiftField (u k : Site d) :=
  ∑ b, if index b + u = k then count a b else 0

lemma corr_nonneg (u : Site d) : 0 ≤ corr a u := by
  refine Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => ?_
  split
  · exact mul_nonneg (count_nonneg a b) (count_nonneg a c)
  · exact le_rfl

lemma corr_zero : corr a 0 = normSq a := by
  simp [corr,normSq,sub_eq_zero,index_injective.eq_iff,sq]

lemma corr_sum (s : Finset (Site d)) : ∑ u ∈ s, corr a u ≤ (n:ℝ)^2 := by
  unfold corr
  rw [Finset.sum_comm, sq,← count_sum a, Finset.sum_mul]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [Finset.sum_ite_eq]
  split
  · exact le_rfl
  · exact mul_nonneg (count_nonneg a b) (count_nonneg a c)

def covers (d t : ℕ) (s : Finset (Site d)) (u : Site d) :=
  ∀ b : Cell d t, index b + u ∈ s

lemma inner_shift {s : Finset (Site d)} {u : Site d} (hu : covers d t s u) (v : Site d) :
    ∑ k ∈ s, shiftField a u k * shiftField a v k = corr a (v-u) := by
  unfold corr
  have heq (k : Site d) : shiftField a u k * shiftField a v k =
      ∑ b, if index b + u = k then count a b * shiftField a v k else 0 := by
    rw [shiftField,Finset.sum_mul]
    simp only [ite_mul,zero_mul]
  simp_rw [heq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_ite_eq,ite_eq_left (hu b),shiftField,Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mul_ite,mul_zero]
  have he : index c + v = index b + u ↔ index b - index c = v-u := by
    rw [sub_eq_sub_iff_add_eq_add]
    exact ⟨fun h => by rw [← h, add_comm],fun h => by rw [h, add_comm]⟩
  simp only [he]

lemma square_shift {s : Finset (Site d)} {u v : Site d}
    (hu : covers d t s u) (hv : covers d t s v) :
    ∑ k ∈ s, (shiftField a u k - shiftField a v k) ^ 2 = 2 * deficit a (v-u) := by
  simp only [sub_sq, Finset.sum_add_distrib,Finset.sum_sub_distrib,
    mul_assoc,← Finset.mul_sum,inner_shift a hu,deficit]
  simp only [sq,inner_shift a hu,inner_shift a hv,sub_self,corr_zero]
  ring

def supportAt (d t : ℕ) (u : Site d) : Finset (Site d) :=
  Finset.univ.image fun b : Cell d t => index b + u

lemma self_cover (u : Site d) : covers d t (supportAt d t u) u :=
  fun b => Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩

lemma deficit_nn (u : Site d) : 0 ≤ deficit a u := by
  let s := supportAt d t 0 ∪ supportAt d t u
  have h1 : covers d t s 0 := fun b => Finset.mem_union_left _ (self_cover 0 b)
  have h2 : covers d t s u := fun b => Finset.mem_union_right _ (self_cover u b)
  have he := square_shift a h1 h2
  rw [sub_zero] at he
  exact nonneg_of_mul_nonneg_right (he ▸ Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by norm_num)

lemma deficit_triangle (u v w : Site d) :
    deficit a (w-u) ≤ 2 * (deficit a (v-u) + deficit a (w-v)) := by
  let s := supportAt d t u ∪ (supportAt d t v ∪ supportAt d t w)
  have h1 : covers d t s u := fun b => Finset.mem_union_left _ (self_cover _ b)
  have h2 : covers d t s v := fun b =>
    Finset.mem_union_right _ (Finset.mem_union_left _ (self_cover _ b))
  have h3 : covers d t s w := fun b =>
    Finset.mem_union_right _ (Finset.mem_union_right _ (self_cover _ b))
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [← square_shift a h1 h3,mul_left_comm, mul_add,← square_shift a h1 h2,
    ← square_shift a h2 h3,← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => by
    nlinarith [sq_nonneg (shiftField a u k + shiftField a w k - 2 * shiftField a v k)]

lemma deficit_add (u v : Site d) : deficit a (u+v) ≤ 2 * (deficit a u + deficit a v) := by
  simpa using deficit_triangle a 0 u (u+v)

end QuantumVDW.Kac
