module

public import QuantumVDW.ManyProducts
public import QuantumVDW.KacPairs
public import QuantumVDW.Potentials

/-!
# Block estimates for an arbitrary collection of Dirichlet regions
## version 0.10 — 20261226. Distinct regions need only be separated by the short range. Within each region the original force is unchanged.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Kac
open GridCut Glue
variable {d t n m : ℕ} {g : Gas d} {A B : Set (Pt d)} {h γ α L : ℝ}

def unitCell (h : ℝ) (b : Cell d t) := (box h (index b)).indicator (fun _ => (1:ℝ))

lemma unitCell_bm (h : ℝ) (b : Cell d t) : BM (unitCell h b) :=
  (BM.const 1).indicator (measurable_box _ _)

lemma fits_box {b : Cell d t} {x : Pt d} (hx : x ∈ box h (index b)) : Fits h b x := by
  intro i
  have hi := hx i (mem_univ _)
  simp only [index,mem_Ico,Int.cast_natCast] at hi
  constructor <;> linarith [hi.1,hi.2]

def blockKernel (g : Gas d) (t : ℕ) (α γ h : ℝ) :
    Tensor.Kernel d (Cell d t × Cell d t) where
  left i := unitCell h i.1
  right i := unitCell h i.2
  coeff i := α * (coeff false g.J (γ*h) i.1 i.2 / h^d)
  left_bm _ := unitCell_bm _ _
  right_bm _ := unitCell_bm _ _

lemma unitCell_one {b : Cell d t} {x : Pt d} (hx : x ∈ box h (index b)) :
    unitCell h b x = 1 := indicator_of_mem hx _

lemma unitCell_zero (hh : 0 < h) {b c : Cell d t} {x : Pt d}
    (hx : x ∈ box h (index b)) (hne : c ≠ b) :
    unitCell h c x = 0 :=
  indicator_of_notMem (fun he =>
    hne (index_injective (((mem_box hh).mp he).symm.trans ((mem_box hh).mp hx)))) _

lemma block_value (g : Gas d) (α γ : ℝ) (hh : 0 < h) {b c : Cell d t}
    {x y : Pt d} (hx : x ∈ box h (index b)) (hy : y ∈ box h (index c)) :
    (blockKernel g t α γ h).value x y = α * (coeff false g.J (γ*h) b c / h^d) := by
  unfold Tensor.Kernel.value
  rw [Finset.sum_eq_single (b,c)]
  · simp [blockKernel,unitCell_one hx,unitCell_one hy]
  · rintro ⟨b',c'⟩ _ hn
    by_cases hb : b' = b
    · have hc : c' ≠ c := by rintro rfl; exact hn (Prod.ext hb rfl)
      simp only [blockKernel,unitCell_zero hh hy hc,mul_zero]
    · simp only [blockKernel,unitCell_zero hh hx hb,mul_zero,zero_mul]
  · simp

lemma block_force (hα : 0 < α) (hg : 0 < γ) (hh : 1 ≤ h) (t : ℕ)
    (x y : Pt d) (hxy : g.r ≤ eucl (x-y)) :
    g.potential α γ (x-y) ≤ -(blockKernel g t α γ h).value x y := by
  have hp := zero_lt_one.trans_le hh
  rw [Gas.potential,g.short.range _ hxy,zero_sub,neg_le_neg_iff,mul_assoc]
  by_cases hx : ∃ b : Cell d t, x ∈ box h (index b)
  · obtain ⟨b,hb⟩ := hx
    by_cases hy : ∃ c : Cell d t, y ∈ box h (index c)
    · obtain ⟨c,hc⟩ := hy
      rw [block_value g α γ hp hb hc]
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀' (by positivity)).mpr
        (scaled_bounds g.long hg hh (fits_box hb) (fits_box hc)).1) hα.le
    · have hz (c : Cell d t) : unitCell h c y = 0 :=
        indicator_of_notMem (fun hc => hy ⟨c,hc⟩) _
      simp only [Tensor.Kernel.value, blockKernel,hz,mul_zero,Finset.sum_const_zero]
      exact mul_nonneg hα.le (mul_nonneg (by positivity) (g.long.nonneg _))
  · have hz (b : Cell d t) : unitCell h b x = 0 :=
      indicator_of_notMem (fun hb => hx ⟨b,hb⟩) _
    simp only [Tensor.Kernel.value,blockKernel,hz,mul_zero,zero_mul,Finset.sum_const_zero]
    exact mul_nonneg hα.le (mul_nonneg (by positivity) (g.long.nonneg _))

def amount (w : Canonical g A n) (h : ℝ) (b : Cell d t) := w.count (unitCell h b)

def between (g : Gas d) (α γ h : ℝ) (u v : Cell d t → ℝ) :=
  ∑ b, ∑ c, α * (coeff false g.J (γ*h) b c / h^d) * (u b * v c)

lemma gain_eq (w : Canonical g A n) (u : Canonical g B m) (α γ h : ℝ) (t : ℕ) :
    Canonical.gain (blockKernel g t α γ h) w u =
    between (t := t) g α γ h (amount w h) (amount u h) := by
  rw [Canonical.gain,Fintype.sum_prod_type]
  rfl

variable {Z : Type*} [DecidableEq Z] [Fintype Z] {D : Z → Set (Pt d)} {N : Z → ℕ}

def bonus (g : Gas d) (α γ h : ℝ) (u : Z → Cell d t → ℝ) :=
  ∑ i, ∑ j, if i ≠ j then between g α γ h (u i) (u j) else 0

theorem many_payoff (w : ∀ i, Canonical g (D i) (N i)) (μ : ℝ) (t : ℕ)
    (hα : 0 < α) (hg : 0 < γ) (hh : 1 ≤ h)
    (hD : ∀ i j, i ≠ j → Canonical.Apart (D i) (D j) g.r)
    (hc : ∀ i, D i ⊆ cube d L) (hb : BddAbove (payoffs g (g.potential α γ) μ L)) :
    (∑ i, (w i).payoff (g.potential α γ) μ) +
      bonus (t := t) g α γ h (fun i => amount (w i) h) / 2 ≤
        g.tot (g.potential α γ) μ L := by
  obtain ⟨_,hv⟩ := g.finite_potential α hg
  obtain ⟨u,hu,-⟩ := Canonical.many (blockKernel g t α γ h) w g.short.one_le hD hv μ
    (fun i j hn x hx y hy => block_force hα hg hh t x y (hD i j hn x hx y hy)) Finset.univ
  simp only [Canonical.sumGain,gain_eq] at hu
  exact hu.trans ((u.mono (iUnion₂_subset fun i _ => hc i)).payoff_le hb)

end QuantumVDW.Kac
