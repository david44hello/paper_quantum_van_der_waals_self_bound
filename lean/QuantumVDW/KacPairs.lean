module

public import QuantumVDW.KacRows

/-!
# Counting pairs by block
## version 0.10 — 20261226. The diagonal is included in the double sum and removed exactly from the physical interaction.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Kac
open GridCut

variable {d t n : ℕ} {h γ : ℝ} {J : Pt d → ℝ}

def scaled (J : Pt d → ℝ) (γ : ℝ) (z : Pt d) := γ ^ d * J (γ • z)

def count (a : Fin n → Cell d t) (b : Cell d t) : ℝ := (Slice.fiber a b).card

lemma count_nonneg (a : Fin n → Cell d t) (b : Cell d t) : 0 ≤ count a b := Nat.cast_nonneg _

lemma count_sum (a : Fin n → Cell d t) : ∑ b, count a b = n := by
  unfold count
  exact_mod_cast Slice.sum_counts a

lemma sum_count (a : Fin n → Cell d t) (f : Cell d t → ℝ) :
    (∑ i, f (a i)) = ∑ b, count a b * f b := by
  rw [← Finset.sum_fiberwise Finset.univ a]
  refine Finset.sum_congr rfl fun b _ => ?_
  change (∑ i ∈ Slice.fiber a b, f (a i)) = _
  rw [Finset.sum_congr (rfl : Slice.fiber a b = _) (f := fun i => f (a i)) (g := fun _ => f b)
    (fun i hi => congrArg f (Finset.mem_filter.mp hi).2)]
  simp [count]

lemma pair_sum (a : Fin n → Cell d t) (u : Cell d t → Cell d t → ℝ) :
    (∑ i, ∑ j, u (a i) (a j)) = ∑ b, ∑ c, u b c * (count a b * count a c) := by
  rw [sum_count a (fun b => ∑ j, u b (a j))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sum_count a (u b),Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by ring

lemma ordered_sum {v : Pt d → ℝ} (hv : ∀ x, v (-x) = v x) (x : Position d n) :
    (∑ i, ∑ j, v (x i - x j)) = 2 * interaction v x + n * v 0 := by
  let F (i j : Fin n) := if i < j then v (x i - x j) else 0
  have h (i j : Fin n) : v (x i - x j) =
      F i j + F j i + (if i = j then v 0 else 0) := by
    rcases lt_trichotomy i j with h|h|h
    · simp [F,h,h.ne,h.not_gt]
    · subst j
      simp [F]
    · have he : v (x j - x i) = v (x i - x j) := by rw [← neg_sub, hv]
      simp [F,h,h.ne',h.not_gt,he]
  have hs : (∑ i, ∑ j, F j i) = ∑ i, ∑ j, F i j := Finset.sum_comm
  simp only [h,Finset.sum_add_distrib,Finset.sum_ite_eq, Finset.mem_univ,ite_true,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [hs,two_mul]
  rfl

lemma ordered_scaled (hJ : IsLongForce J) (x : Position d n) :
    (∑ i, ∑ j, scaled J γ (x i - x j)) = 2 * interaction (scaled J γ) x + n * (γ ^ d * J 0) := by
  have he : ∀ z, scaled J γ (-z) = scaled J γ z := by simp [scaled, hJ.even]
  simpa [scaled] using ordered_sum he x

lemma band_of_fits (hg : 0 < γ) (hh : 1 ≤ h) {b c : Cell d t} {x y : Pt d}
    (hb : Fits h b x) (hc : Fits h c y) :
    γ • (x-y) ∈ band (γ*h) (index b - index c) := by
  intro i
  simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,index,Int.cast_sub,Int.cast_natCast]
  have he : |x i - y i - h * ((b i).val - ((c i).val:ℝ))| ≤ 2*h := by
    rw [abs_le]
    constructor <;> linarith [(hb i).1,(hb i).2,(hc i).1,(hc i).2]
  rw [mul_assoc,← mul_sub,abs_mul,abs_of_pos hg]
  exact (mul_le_mul_of_nonneg_left he hg.le).trans_eq (by ring)

lemma scaled_bounds (hJ : IsLongForce J) (hg : 0 < γ) (hh : 1 ≤ h)
    {b c : Cell d t} {x y : Pt d} (hb : Fits h b x) (hc : Fits h c y) :
    coeff false J (γ*h) b c ≤ h ^ d * scaled J γ (x-y) ∧
      h ^ d * scaled J γ (x-y) ≤ coeff true J (γ*h) b c := by
  have he := edge_compare hJ (band_of_fits hg hh hb hc)
  unfold scaled coeff weight
  rw [← mul_assoc,← mul_pow,mul_comm h γ]
  exact ⟨mul_le_mul_of_nonneg_left he.1 (by positivity),mul_le_mul_of_nonneg_left he.2 (by positivity)⟩

def bilinear (high : Bool) (J : Pt d → ℝ) (δ : ℝ) (a : Fin n → Cell d t) : ℝ :=
  ∑ b, ∑ c, coeff high J δ b c * (count a b * count a c)

theorem block_bounds (hJ : IsLongForce J) (hg : 0 < γ) (hh : 1 ≤ h)
    {a : Fin n → Cell d t} {x : Position d n} (ha : ∀ i, Fits h (a i) (x i)) :
    bilinear false J (γ*h) a ≤ h ^ d * (2 * interaction (scaled J γ) x + n * (γ ^ d * J 0)) ∧
    h ^ d * (2 * interaction (scaled J γ) x + n * (γ ^ d * J 0)) ≤ bilinear true J (γ*h) a := by
  unfold bilinear
  rw [← ordered_scaled hJ x, ← pair_sum,← pair_sum]
  simp only [Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    (scaled_bounds hJ hg hh (ha i) (ha j)).1,
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      (scaled_bounds hJ hg hh (ha i) (ha j)).2⟩

end QuantumVDW.Kac
