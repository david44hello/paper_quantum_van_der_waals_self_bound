module

public import QuantumVDW.CorridorMask
public import QuantumVDW.SmoothDistance
public import QuantumVDW.Window

/-!
# Smooth deletion next to arbitrary boundaries
## version 0.10 — 20261226. Use a sine and cosine evaluated at a smoothed distance. The derivative bound does not depend on the shape of the region.
-/

@[expose] public section
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff
noncomputable section
namespace QuantumVDW.Corridor
open GridCut Packing
variable {d n : ℕ} {D E : Set (Pt d)} {R B M : ℝ}

def deep (D : Set (Pt d)) (R : ℝ) := {x | R < infDist x Dᶜ}

lemma deep_sub (D : Set (Pt d)) (hR : 0 ≤ R) : deep D R ⊆ D := by
  intro x hx
  change R < infDist x Dᶜ at hx
  by_contra hn
  rw [infDist_zero_of_mem (show x ∈ Dᶜ from hn)] at hx
  exact hR.not_gt hx

lemma deep_apart (hR : 0 ≤ R) (hD : Disjoint D E) :
    Canonical.Apart (deep D R) (deep E R) R := by
  intro x hx y hy
  have hmem := deep_sub E hR hy
  have hy' : y ∈ Dᶜ := fun h => Set.disjoint_left.mp hD h hmem
  change R < infDist x Dᶜ at hx
  refine (hx.le.trans (infDist_le_dist_of_mem hy')).trans ?_
  rw [dist_eq_norm_sub]
  exact Packing.norm_le_eucl _

def stripSet (D : Set (Pt d)) (R : ℝ) := D \ deep D (R+4)

def StripBound (D : Set (Pt d)) (R M : ℝ) :=
  ∀ (N : ℕ) (x : Position d N), separated x →
    ((selected (stripSet D R) x).card : ℝ) ≤ M

def depth (D : Set (Pt d)) (R : ℝ) (x : Pt d) := smoothDist D x - (R+2)

lemma depth_smooth (D : Set (Pt d)) (R : ℝ) : ContDiff ℝ ∞ (depth D R) :=
  (smoothDist_smooth D).sub contDiff_const

lemma depth_lip (D : Set (Pt d)) (R : ℝ) : LipschitzWith 1 (depth D R) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [depth,depth,dist_sub_right]
  exact (smoothDist_lip D).dist_le_mul _ _

lemma depth_neg (hR : 0 ≤ R) {x : Pt d} (hx : x ∉ D) : depth D R x < 0 := by
  have h := (abs_le.mp (smoothDist_close D x)).2
  rw [infDist_zero_of_mem (show x ∈ Dᶜ from hx)] at h
  unfold depth
  linarith

lemma depth_big {x : Pt d} (hx : x ∈ deep D (R+4)) : 1 < depth D R x := by
  change R+4 < infDist x Dᶜ at hx
  unfold depth
  linarith [(abs_le.mp (smoothDist_close D x)).1]

def profile (z : Bool) := if z then rise else fall

lemma profile_smooth (z : Bool) : ContDiff ℝ ∞ (profile z) := by
  cases z
  · exact fall_smooth
  · exact rise_smooth

lemma profile_flat (y : ℝ) (z : Bool) (h : y < 0 ∨ 1 < y) :
    fderiv ℝ (profile z) y = 0 := by
  have he : profile z =ᶠ[𝓝 y] fun _ => profile z y := by
    rcases h with h|h
    · filter_upwards [Iio_mem_nhds h] with x hx
      cases z
      · exact (fall_one x (le_of_lt hx)).trans (fall_one y h.le).symm
      · exact (rise_zero x (le_of_lt hx)).trans (rise_zero y h.le).symm
    · filter_upwards [Ioi_mem_nhds h] with x hx
      cases z
      · exact (fall_zero x (le_of_lt hx)).trans (fall_zero y h.le).symm
      · exact (rise_one x (le_of_lt hx)).trans (rise_one y h.le).symm
  rw [he.fderiv_eq,fderiv_const_apply]

def ProfileBound (B : ℝ) := 0 ≤ B ∧ ∀ z s, |deriv (profile z) s| ≤ B

theorem profile_bound : ∃ B, ProfileBound B := by
  obtain ⟨B,hB,h1,h2⟩ := edge_derivatives
  exact ⟨B,hB,fun z => by cases z; exact h2; exact h1⟩

lemma depth_deriv (D : Set (Pt d)) (R : ℝ) (z : Bool) (x : Pt d) :
    fderiv ℝ (profile z ∘ depth D R) x =
      (fderiv ℝ (profile z) (depth D R x)).comp (fderiv ℝ (depth D R) x) :=
  fderiv_comp x ((profile_smooth z).differentiable (by norm_num) _)
    ((depth_smooth D R).differentiable (by norm_num) _)

def mask (hB : ProfileBound B) (D : Set (Pt d)) (R : ℝ) : Mask d where
  u z := profile z ∘ depth D R
  smooth z := (profile_smooth z).comp (depth_smooth D R)
  squares x := by simp [profile,rise,fall,add_comm]
  bound := B
  nn := hB.1
  grad := by
    intro z x
    rw [depth_deriv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hg : ‖fderiv ℝ (depth D R) x‖ ≤ 1 := by
      simpa using norm_fderiv_le_of_lipschitz (x₀ := x) ℝ (depth_lip D R)
    refine (mul_le_of_le_one_right (norm_nonneg _) hg).trans ?_
    rw [← norm_deriv_eq_norm_fderiv,Real.norm_eq_abs]
    exact hB.2 z _

lemma mask_support (hB : ProfileBound B) (D : Set (Pt d)) (R : ℝ) (x : Pt d)
    (hx : (mask hB D R).u true x ≠ 0) : x ∈ deep D R := by
  have hs : 0 < depth D R x := lt_of_not_ge fun hn => hx (rise_zero _ hn)
  change R < infDist x Dᶜ
  unfold depth at hs
  linarith [(abs_le.mp (smoothDist_close D x)).2]

lemma mask_flat (hB : ProfileBound B) (hR : 0 ≤ R) (z : Bool) (x : Pt d) (hx : x ∉ stripSet D R) :
    fderiv ℝ ((mask hB D R).u z) x = 0 := by
  have he : depth D R x < 0 ∨ 1 < depth D R x := by
    by_cases h : x ∈ D
    · exact Or.inr (depth_big (Classical.byContradiction fun hh => hx ⟨h,hh⟩))
    · exact Or.inl (depth_neg hR h)
  change fderiv ℝ (profile z ∘ depth D R) x = _
  rw [depth_deriv,profile_flat _ _ he]
  rfl

end QuantumVDW.Corridor
