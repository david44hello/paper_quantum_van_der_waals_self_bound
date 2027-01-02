module

public import QuantumVDW.Correlation

/-!
# Cost of translating occupations
## version 0.10 — 20261226. On any family of displacements the weighted correlation deficit is paid by the full attraction deficit.
-/

@[expose] public section
open Set Filter Topology
noncomputable section
namespace QuantumVDW.Kac
open GridCut

variable {d t n : ℕ} {δ : ℝ} {J : Pt d → ℝ} (a : Fin n → Cell d t)

def gap (J : Pt d → ℝ) (δ : ℝ) :=
  total true J δ * normSq a - bilinear true J δ a

lemma weighted_corr (J : Pt d → ℝ) (δ : ℝ) (s : Finset (Site d))
    (hs : ∀ b c : Cell d t, index b - index c ∈ s) :
    (∑ k ∈ s, weight true J δ k * corr a k) = bilinear true J δ a := by
  simp only [corr, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq,hs b c,ite_true,coeff]

lemma weight_sum (hJ : IsLongForce J) (hδ : 0 < δ) (h1 : δ ≤ 1) (s : Finset (Site d)) :
    ∑ k ∈ s, weight true J δ k ≤ total true J δ := by
  rw [← Finset.sum_coe_sort]
  exact tile_le Subtype.val Subtype.val_injective hJ hδ h1 true

theorem weighted_gap (hJ : IsLongForce J) (hδ : 0 < δ) (h1 : δ ≤ 1) (s : Finset (Site d)) :
    ∑ k ∈ s, weight true J δ k * deficit a k ≤ gap a J δ := by
  let S := s ∪ Finset.univ.image (fun p : Cell d t × Cell d t => index p.1 - index p.2)
  have hs : ∀ b c : Cell d t, index b - index c ∈ S := fun b c =>
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(b,c), Finset.mem_univ _,rfl⟩)
  have sub : s ⊆ S := Finset.subset_union_left
  refine (Finset.sum_le_sum_of_subset_of_nonneg sub
    (fun k _ _ => mul_nonneg (weight_nonneg hJ hδ true k) (deficit_nn a k))).trans ?_
  change ∑ k ∈ S, weight true J δ k * deficit a k ≤ _
  simp only [deficit,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul, weighted_corr a J δ S hs]
  exact sub_le_sub (mul_le_mul_of_nonneg_right (weight_sum hJ hδ h1 S)
    (show 0 ≤ normSq a from Finset.sum_nonneg fun _ _ => sq_nonneg _)) le_rfl

lemma gap_nonneg (hJ : IsLongForce J) (hδ : 0 < δ) (h1 : δ ≤ 1) : 0 ≤ gap a J δ := by
  simpa using weighted_gap a hJ hδ h1 ∅

lemma shift_bound (hJ : IsLongForce J) (hδ : 0 < δ) (h1 : δ ≤ 1)
    {ι : Type} [Fintype ι] (f : ι → Site d) (hf : Function.Injective f)
    {A : ℝ} (ha : ∀ i, A ≤ weight true J δ (f i)) :
    A * ∑ i, deficit a (f i) ≤ gap a J δ := by
  have h := weighted_gap a hJ hδ h1 (Finset.univ.image f)
  rw [Finset.sum_image hf.injOn] at h
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ha i) (deficit_nn a _)).trans h

end QuantumVDW.Kac
