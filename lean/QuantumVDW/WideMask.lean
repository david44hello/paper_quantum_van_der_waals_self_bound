module

public import QuantumVDW.DistanceCost

/-!
# Slowly varying cutoffs with a fixed interior margin
## version 0.10 — 20261226. The support stays away from the boundary by the short range. Increasing the width of the transition reduces the kinetic cost per particle.
-/

@[expose] public section
open Set MeasureTheory Metric Filter Topology
open scoped ContDiff
noncomputable section
namespace QuantumVDW.Corridor
open GridCut Slice
variable {d n : ℕ} {D E : Set (Pt d)} {R B s M : ℝ}

def slow (s : ℝ) (D : Set (Pt d)) (R : ℝ) (x : Pt d) := s * depth D R x

lemma slow_smooth (s : ℝ) (D : Set (Pt d)) (R : ℝ) : ContDiff ℝ ∞ (slow s D R) :=
  contDiff_const.mul (depth_smooth D R)

lemma slow_grad (hs : 0 < s) (D : Set (Pt d)) (R : ℝ) (x : Pt d) :
    ‖fderiv ℝ (slow s D R) x‖ ≤ s := by
  have hl : LipschitzWith ⟨s,hs.le⟩ (slow s D R) := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    have he : dist (depth D R a) (depth D R b) ≤ dist a b := by
      simpa using (depth_lip D R).dist_le_mul a b
    rw [slow,slow,Real.dist_eq,← mul_sub,abs_mul,abs_of_pos hs,← Real.dist_eq]
    exact mul_le_mul_of_nonneg_left he hs.le
  exact norm_fderiv_le_of_lipschitz (x₀ := x) ℝ hl

def slowMask (hB : ProfileBound B) (hs : 0 < s) (D : Set (Pt d)) (R : ℝ) : Mask d where
  u z := profile z ∘ slow s D R
  smooth z := (profile_smooth z).comp (slow_smooth _ _ _)
  squares x := by simp [profile,rise,fall,add_comm]
  bound := B*s
  nn := mul_nonneg hB.1 hs.le
  grad := by
    intro z x
    rw [fderiv_comp x ((profile_smooth z).differentiable (by norm_num) _)
      ((slow_smooth _ _ _).differentiable (by norm_num) _)]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine mul_le_mul ?_ (slow_grad hs D R x) (norm_nonneg _) hB.1
    rw [← norm_deriv_eq_norm_fderiv,Real.norm_eq_abs]
    exact hB.2 z _

lemma slow_flat (hB : ProfileBound B) (hs : 0 < s) (D : Set (Pt d)) (R : ℝ)
    (z : Bool) (x : Pt d) (hx : slow s D R x < 0 ∨ 1 < slow s D R x) :
    fderiv ℝ ((slowMask hB hs D R).u z) x = 0 := by
  change fderiv ℝ (profile z ∘ slow s D R) x = _
  rw [fderiv_comp x ((profile_smooth z).differentiable (by norm_num) _)
    ((slow_smooth _ _ _).differentiable (by norm_num) _),profile_flat _ _ hx]
  rfl

lemma slow_big (hs : 0 < s) {x : Pt d} (hx : x ∈ deep D (R+1/s+4)) :
    1 < slow s D R x := by
  change R+1/s+4 < infDist x Dᶜ at hx
  unfold slow depth
  rw [← div_lt_iff₀' hs]
  linarith [(abs_le.mp (smoothDist_close D x)).1]

lemma mask_strain (w : Mask d) (x : Position d n) (D : Set (Pt d))
    (hf : ∀ z y, y ∉ D → fderiv ℝ (w.u z) y = 0) :
    w.strain x ≤ ((selected D x).card:ℝ) * slopeCost d w.bound := by
  let f i := ∑ j : Fin d, ∑ z, (fderiv ℝ (w.u z) (x i) (Pi.single j 1))^2
  have he : (∑ i ∈ selected D x, f i) = w.strain x := by
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    have hn : x i ∉ D := fun hin => hi (mem_selected.mpr hin)
    exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun z _ =>
      by simp [hf z _ hn]
  rw [← he]
  calc _ ≤ ∑ _i ∈ selected D x, slopeCost d w.bound := by
          refine Finset.sum_le_sum fun i _ => ?_
          calc f i ≤ ∑ _j : Fin d, ∑ _z : Bool, w.bound^2 := by
                refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun z _ => ?_
                rw [← sq_abs,← Real.norm_eq_abs]
                refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
                have hn : ‖(Pi.single j 1 : Pt d)‖ ≤ 1 := by
                  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => ?_
                  by_cases hk : k = j <;> simp [hk]
                exact ((fderiv ℝ (w.u z) (x i)).le_opNorm _).trans
                  ((mul_le_of_le_one_right (norm_nonneg _) hn).trans (w.grad _ _))
            _ = _ := by simp [slopeCost,two_mul,mul_add]
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

lemma slow_fits (hB : ProfileBound B) (hs : 0 < s) (hR : 0 ≤ R) (hd : MeasurableSet D)
    (hm : StripBound D (R+1/s) M) :
    (slowMask hB hs D R).Fits D (deep D R) M (M*slopeCost d (B*s)) := by
  have ho (y : Pt d) (hy : y ∉ D) : slow s D R y < 0 :=
    mul_neg_of_pos_of_neg hs (depth_neg hR hy)
  refine ⟨hd,deep_sub _ hR,?_,fun y hy => slow_flat hB hs D R _ y (Or.inl (ho y hy)),?_,?_⟩
  · intro y hy
    have hn : 0 < slow s D R y := lt_of_not_ge fun he => hy (rise_zero _ he)
    have h1 : 0 < depth D R y := pos_of_mul_pos_right hn hs.le
    change R < infDist y Dᶜ
    unfold depth at h1
    linarith [(abs_le.mp (smoothDist_close D y)).2]
  · intro n x hx
    refine le_trans ?_ (hm n x hx)
    norm_cast
    refine Finset.card_le_card fun i hi => ?_
    obtain ⟨hi,hn⟩ := Finset.mem_filter.mp hi
    exact mem_selected.mpr ⟨mem_selected.mp hi,fun he => hn (fall_zero _ (slow_big hs he).le)⟩
  · intro n x hx
    refine (mask_strain _ x (stripSet D (R+1/s)) ?_).trans
      (mul_le_mul_of_nonneg_right (hm n x hx) (by unfold slopeCost; positivity))
    intro z y hy
    apply slow_flat
    by_cases hi : y ∈ D
    · exact Or.inr (slow_big hs (Classical.byContradiction fun hn => hy ⟨hi,hn⟩))
    · exact Or.inl (ho _ hi)

end QuantumVDW.Corridor
