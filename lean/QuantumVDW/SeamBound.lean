module

public import QuantumVDW.CoverageMean

/-!
# Mean number of seams after a uniform translation
## version 0.10 — 20261226. Every difference in coverage between neighbors is counted by a boundary cell of the seed.
-/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace QuantumVDW.Glue
open Corridor Kac GridCut
variable {d t : ℕ} {Ω : Type} [Fintype Ω]

def radiusSet (d m : ℕ) : Finset (Site d) := Finset.Icc (fun _ => -(m:ℤ)) (fun _ => m)

lemma mem_radius {k : Site d} {m : ℕ} :
    k ∈ radiusSet d m ↔ ∀ j, |k j| ≤ m := by
  simp only [radiusSet,Finset.mem_Icc,Pi.le_def,abs_le,forall_and]

def edgeCount (w : Law Ω) (D : Ω → Finset (Site d)) :=
  w.mean fun i => ((boundaryCells (D i)).card:ℝ)

lemma edgeCount_nn (w : Law Ω) (D : Ω → Finset (Site d)) : 0 ≤ edgeCount w D :=
  w.nonnegative fun _ => Nat.cast_nonneg _

lemma holes_bound (w : Law Ω) (D : Ω → Finset (Site d)) {k : Site d}
    (hk : ∀ j, |k j| ≤ 1) : holes w D k ≤ edgeCount w D := by
  classical
  unfold holes miss sumSeed edgeCount
  refine w.mono fun i => ?_
  dsimp only
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  norm_cast
  refine Finset.card_le_card fun b hb => ?_
  obtain ⟨hb,hk'⟩ := Finset.mem_filter.mp hb
  refine Finset.mem_filter.mpr ⟨hb,b+k,hk',fun j => ?_⟩
  simpa only [Pi.add_apply,add_sub_cancel_left] using hk j

lemma nearby_card (b : Cell d t) : (nearby b).card ≤ (radiusSet d 1).card := by
  refine Finset.card_le_card_of_injOn (fun c => index c - index b) ?_ ?_
  · intro c hc
    change index c - index b ∈ radiusSet d 1
    rw [mem_radius]
    simpa using (Finset.mem_filter.mp hc).2
  · exact fun _ _ _ _ h => index_injective (sub_left_inj.mp h)

def seamRate (w : Law Ω) (D : Ω → Finset (Site d)) :=
  (radiusSet d 1).card * (2 * edgeCount w D / mass w D)

variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

theorem seam_bound (w : Law Ω) (D : Ω → Finset (Site d)) (hm : 0 < mass w D) (t : ℕ) :
    seam (distribution w D t) (cover D) ≤ (t:ℝ)^d * seamRate w D := by
  have h0 := edgeCount_nn w D
  have hs := (size_pos D t).ne'
  have ht : (t:ℝ)^d * seamRate w D = ∑ _ : Cell d t, seamRate w D := by simp [Cell]
  rw [ht,seam]
  refine Finset.sum_le_sum fun b _ => ?_
  calc _ ≤ ∑ _c ∈ nearby b, 2 * edgeCount w D / mass w D := by
          refine Finset.sum_le_sum fun c hc => ?_
          rw [prob_diff,prob_diff,prob_cover,← add_div,div_div_div_cancel_right₀ hs,two_mul]
          have hd : ∀ j, |(index c - index b) j| ≤ 1 := (Finset.mem_filter.mp hc).2
          have hd' : ∀ j, |(index b - index c) j| ≤ 1 := by
            intro j
            rw [← neg_sub,Pi.neg_apply,abs_neg]
            exact hd j
          exact div_le_div_of_nonneg_right (add_le_add (holes_bound w D hd) (holes_bound w D hd')) hm.le
    _ ≤ seamRate w D := by
          rw [Finset.sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast nearby_card b) (by positivity)

end QuantumVDW.Glue
