module

public import QuantumVDW.DistanceMask
public import QuantumVDW.CorridorGlue

/-!
# Bounds for the cut in terms of the number of particles in the boundary strip
## version 0.10 — 20261226. Both errors in the variational estimate are paid by the same strip.
-/

@[expose] public section
open Set MeasureTheory Metric
noncomputable section
namespace QuantumVDW.Corridor
open GridCut Kac
variable {d n t : ℕ} {D : Set (Pt d)} {R B M : ℝ} {g : Gas d}

def slopeCost (d : ℕ) (B : ℝ) := d * (2 * B^2)

lemma strain_cost (hB : ProfileBound B) (hR : 0 ≤ R) (h : StripBound D R M)
    (x : Position d n) (hx : separated x) :
    (mask hB D R).strain x ≤ M * slopeCost d B := by
  let w := mask hB D R
  let s := selected (stripSet D R) x
  let f i := ∑ j : Fin d, ∑ z, (fderiv ℝ (w.u z) (x i) (Pi.single j 1))^2
  have hsum : ∑ i ∈ s, f i = ∑ i, f i := by
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    have hn : x i ∉ stripSet D R := fun hin => hi (mem_selected.mpr hin)
    exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun z _ =>
      by simp [w,mask_flat hB hR z _ hn]
  have hb i : f i ≤ slopeCost d B := by
    have hi (j : Fin d) (z : Bool) :
        (fderiv ℝ (w.u z) (x i) (Pi.single j 1))^2 ≤ B^2 := by
      rw [← sq_abs,← Real.norm_eq_abs]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
      have hn : ‖(Pi.single j 1 : Pt d)‖ ≤ 1 := by
        refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => ?_
        by_cases he : k = j
        · simp [he]
        · simp [he]
      exact ((fderiv ℝ (w.u z) (x i)).le_opNorm _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hn).trans (w.grad _ _))
    calc f i ≤ ∑ _j : Fin d, ∑ _z : Bool, B^2 := Finset.sum_le_sum fun j _ =>
          Finset.sum_le_sum fun z _ => hi j z
      _ = _ := by simp [slopeCost,two_mul,mul_add]
  change ∑ i, f i ≤ _
  rw [← hsum]
  calc _ ≤ ∑ _i ∈ s, slopeCost d B := Finset.sum_le_sum fun i _ => hb i
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (h n x hx) (by unfold slopeCost; positivity)

lemma mask_fits (hB : ProfileBound B) (hR : 0 ≤ R) (hd : MeasurableSet D) (h : StripBound D R M) :
    (mask hB D R).Fits D (deep D R) M (M*slopeCost d B) := by
  refine ⟨hd,deep_sub D hR,mask_support hB D R,fun y hy =>
    mask_flat hB hR true y (fun he => hy he.1),?_,fun _ x hx => strain_cost hB hR h x hx⟩
  intro N x hx
  refine le_trans ?_ (h N x hx)
  norm_cast
  refine Finset.card_le_card fun i hi => ?_
  obtain ⟨hi,hn⟩ := Finset.mem_filter.mp hi
  exact mem_selected.mpr ⟨mem_selected.mp hi,fun he => hn (fall_zero _ (depth_big he).le)⟩

def cost (g : Gas d) (α γ h μ C B : ℝ) := lossRate g α γ h μ C + g.K * slopeCost d B

theorem glue_strips {Z : Type*} [Fintype Z] [DecidableEq Z] {h α γ C μ L : ℝ}
    {N : Z → ℕ} {ψ : ∀ z, Sector g (N z)} {U D : Z → Set (Pt d)} {m : Z → ℝ}
    (hp : ∀ z, g.normalized (U z) (ψ z)) (hB : ProfileBound B)
    (hd : ∀ z, MeasurableSet (D z)) (hd' : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (hm : ∀ z, StripBound (D z) g.r (m z))
    (hc : ∀ i, deep (D i) g.r ⊆ cube d L) (ha : Assigned D h t)
    (hα : 0 < α) (hg : 0 < γ) (hh : 1 ≤ h) (h1 : γ*h ≤ 1)
    (hC : 0 ≤ C) (hb : RowBound (g.potential α γ) C)
    (hQ : BddAbove (payoffs g (g.potential α γ) μ L)) :
    (∑ z, sharp g (g.potential α γ) μ (ψ z) (D z)) +
      bonus (t := t) g α γ h (fun z => sharpCount (ψ z) (D z) h) / 2 ≤
      g.tot (g.potential α γ) μ L + cost g α γ h μ C B * (∑ z, m z) := by
  have hr := zero_le_one.trans g.short.one_le
  have he := glue hp (fun z => mask_fits hB hr (hd z) (hm z))
    (fun i j hn => deep_apart hr (hd' i j hn)) hc
    ha hα hg hh h1 hC hb hQ
  rw [← Finset.sum_mul] at he
  unfold cost
  linarith

end QuantumVDW.Corridor
