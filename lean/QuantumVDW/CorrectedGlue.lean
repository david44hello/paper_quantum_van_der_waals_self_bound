module

public import QuantumVDW.SeedEnergy
public import QuantumVDW.RowOscillation

/-!
# Comparing glued pieces to the original pieces
## version 0.10 — 20261226. The boundary correction accounts for pairs split by the cut. Every remaining error is charged to the exposed cells, even when the retained volume is small.
-/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace QuantumVDW.Glue
open Corridor Kac GridCut Packing

variable {d m : ℕ} {Ω : Type} [Fintype Ω] {g : Gas d} {N : Ω → ℕ}
  {ψ : ∀ i, Sector g (N i)} {U : Ω → Set (Pt d)}
  {w : Law Ω} {D : Ω → Finset (Site d)} {h γ α r η W : ℝ}

def Dense (g : Gas d) (r h η : ℝ) (ψ : ∀ i, Sector g (N i)) (w : Law Ω)
    (D : Ω → Finset (Site d)) :=
  sumSeed w D (fun i => variance (ψ i) h (r*h^d)) ≤ (η*h^d)^2 * mass w D

structure WallBound (g : Gas d) (α γ h : ℝ) (w : Law Ω) (D : Ω → Finset (Site d))
    (W : ℝ) : Prop where
  boundary : edgeCount w D ≤ W
  exposed : ∀ k, 0 < highFactor g α γ h k → holes w D k ≤ W

lemma wall_nonneg (hw : WallBound g α γ h w D W) : 0 ≤ W :=
  (edgeCount_nn w D).trans hw.boundary

omit [Fintype Ω] in
lemma pop_close (hh : 1 ≤ h) (hp : ∀ i, g.normalized (U i) (ψ i)) (r : ℝ)
    (i : Ω) (b : Site d) : |population (ψ i) h b - r*h^d| ≤ cap d r * h^d := by
  have h0 := zero_lt_one.trans_le hh
  have hv := pop_range h0 (hp i) b
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg hv.1,abs_mul,abs_of_nonneg (by positivity : 0 ≤ h^d)]
  exact (add_le_add hv.2 le_rfl).trans (cells_cap hh d r)

lemma error_wall (ha : 0 < α) (hg : 0 < γ) (hh : 0 < h) (he : 0 < η)
    (hw : WallBound g α γ h w D W) (k : Site d) (r : ℝ) :
    linkError g α γ h r η k * holes w D k ≤ linkError g α γ h r η k * W := by
  obtain ⟨hl,hu⟩ := factors g ha hg hh k
  rcases (hl.trans hu).eq_or_lt with hz|hz
  · have ht := le_antisymm (hu.trans_eq hz.symm) hl
    simp [linkError,spread,← hz,ht]
  · have hs : 0 ≤ spread g α γ h k := sub_nonneg.mpr hu
    have hc := cap_pos d r
    unfold linkError
    exact mul_le_mul_of_nonneg_left (hw.exposed k hz) (by positivity)

lemma repaired_pair (hr : ∀ y, 1 ≤ eucl y → 0 ≤ g.φ y)
    (ha : 0 < α) (hg : 0 < γ) (hh : 1 ≤ h) (he : 0 < η)
    (hp : ∀ i, g.normalized (U i) (ψ i)) (hm : 0 < mass w D)
    (hz : Dense g r h η ψ w D) (hw : WallBound g α γ h w D W) (k : Site d) :
    linked w D k (fun i => two (ψ i) (g.potential α γ) h) +
      repair w D (fun i => population (ψ i) h) k (linkFactor g α γ h k) (r*h^d) ≤
      mass w D * averagePair g α γ h ψ w D k + linkError g α γ h r η k * W := by
  have h0 := zero_lt_one.trans_le hh
  have he' : 0 < η*h^d := by positivity
  have hN := mean_error hp he' (ρ := r*h^d) (h := h) (w := w) (S := D) hz
  have ht := factors g ha hg h0 k
  have hs := mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg (cellCount d h))
  have hu := link_estimate hm ht.1 hs (mul_pos (cap_pos d r) (pow_pos h0 d)).le
    he'.le (sq_nonneg (η*h^d)) (pop_close hh hp r) hN
    (fun i => var_nonneg (ψ i) h (r*h^d)) hz k
    (F := fun i => two (ψ i) (g.potential α γ) h)
    (fun i b => two_upper hr ha hg h0 (hp i) (r*h^d) b k)
  exact hu.trans (add_le_add le_rfl (error_wall ha hg h0 he hw k r))

lemma repaired_seed (hr : ∀ y, 1 ≤ eucl y → 0 ≤ g.φ y)
    (ha : 0 < α) (hg : 0 < γ) (hh : 1 ≤ h) (h1 : γ*h ≤ 1) (he : 0 < η)
    (hp : ∀ i, g.normalized (U i) (ψ i)) (hm : 0 < mass w D)
    (hz : Dense g r h η ψ w D) (hw : WallBound g α γ h w D W) (μ : ℝ)
    (ht : ∀ k ∉ radiusSet d m, ∀ n : ℕ, ∀ χ : Sector g n, ∀ b,
      two χ (g.potential α γ) h b (b+k) = 0) :
    seed g α γ h μ ψ w D + correction g α γ h r m ψ w D ≤
      glued g α γ h μ m ψ w D + smallError g α (γ*h) r η * h^d * W / 2 := by
  have hs := Finset.sum_le_sum (s := radiusSet d m) fun k _ =>
    repaired_pair hr ha hg hh he hp hm hz hw k
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul] at hs
  have hc := mul_le_mul_of_nonneg_right (error_total g ha hg hh h1 r he (radiusSet d m))
    (wall_nonneg hw)
  rw [seed_eq hg (zero_lt_one.trans_le hh) μ hp w D ht]
  unfold correction glued
  linarith

end QuantumVDW.Glue
