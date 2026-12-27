module

public import QuantumVDW.DistanceMask
public import QuantumVDW.GridStrip

/-!
# Boundary cells and strips in a finite union of cubes
## version 0.10 — 20261226. Use the half-open partition of Euclidean space. The distance is measured in the maximum norm.
-/

@[expose] public section
open MeasureTheory Set Metric
noncomputable section
namespace QuantumVDW.Corridor
open Kac GridCut Packing
variable {d n : ℕ} {S : Finset (Site d)} {R h : ℝ} {b c : Site d} {x y : Pt d}

def region (h : ℝ) (S : Finset (Site d)) : Set (Pt d) := ⋃ b ∈ S, box h b

lemma measurable_region (h : ℝ) (S : Finset (Site d)) : MeasurableSet (region h S) :=
  MeasurableSet.biUnion (Finset.countable_toSet _) fun _ _ => measurable_box _ _

lemma mem_region (hh : 0 < h) : x ∈ region h S ↔ idx h x ∈ S := by
  simp [region,mem_box hh]

lemma region_disjoint (hh : 0 < h) {T : Finset (Site d)} (hd : Disjoint S T) :
    Disjoint (region h S) (region h T) :=
  Set.disjoint_left.mpr fun _ hx hy =>
    Finset.disjoint_left.mp hd ((mem_region hh).mp hx) ((mem_region hh).mp hy)

lemma region_box_disjoint (hh : 0 < h) (hb : b ∉ S) :
    Disjoint (region h S) (box h b) := by
  refine Set.disjoint_left.mpr fun x hx hy => hb ?_
  rw [← (mem_box hh).mp hy]
  exact (mem_region hh).mp hx

open Classical in
def boundaryCells (S : Finset (Site d)) :=
  S.filter fun b => ∃ c ∉ S, ∀ j, |c j - b j| ≤ 1

def face (h : ℝ) (b : Site d) (j : Fin d) (high : Bool) :=
  h * b j + if high then h else 0

def slab (h r : ℝ) (b : Site d) (j : Fin d) (high : Bool) : Set (Pt d) :=
  {x | x ∈ box h b ∧ |x j - face h b j high| ≤ r}

lemma idx_neighbor (hh : 0 < h) (hx : x ∈ box h b) (hy : y ∈ box h c)
    (hd : dist x y < h) (j : Fin d) : |c j - b j| ≤ 1 := by
  obtain ⟨hx1,hx2⟩ := hx j (mem_univ _)
  obtain ⟨hy1,hy2⟩ := hy j (mem_univ _)
  have ha : |x j - y j| < h := by
    rw [dist_eq_norm_sub] at hd
    exact (norm_le_pi_norm (x-y) j).trans_lt hd
  rw [abs_le]
  constructor
  · by_contra! hn
    have he : (c j : ℝ) + 2 ≤ b j := by exact_mod_cast (by omega : c j + 2 ≤ b j)
    linarith [mul_le_mul_of_nonneg_left he hh.le,(abs_lt.mp ha).2]
  · by_contra! hn
    have he : (b j : ℝ) + 2 ≤ c j := by exact_mod_cast (by omega : b j + 2 ≤ c j)
    linarith [mul_le_mul_of_nonneg_left he hh.le,(abs_lt.mp ha).1]

lemma exit_face (hx : x ∈ box h b) (hy : y ∉ box h b) (hd : dist x y < R) :
    ∃ j high, x ∈ slab h R b j high := by
  have he : ∃ j, y j ∉ Ico (h * b j) (h * b j + h) := by
    by_contra! hn
    exact hy (fun j _ => hn j)
  obtain ⟨j,hj⟩ := he
  obtain ⟨hx1,hx2⟩ := hx j (mem_univ _)
  have ha : |x j - y j| < R := by
    rw [dist_eq_norm_sub] at hd
    exact (norm_le_pi_norm (x-y) j).trans_lt hd
  by_cases hl : y j < h * b j
  · refine ⟨j,false,hx,?_⟩
    simp only [face,Bool.false_eq_true,ite_false,add_zero]
    rw [abs_of_nonneg (sub_nonneg.mpr hx1)]
    linarith [(abs_lt.mp ha).2]
  · have hu : h * b j + h ≤ y j := le_of_not_gt fun hu => hj ⟨le_of_not_gt hl,hu⟩
    refine ⟨j,true,hx,?_⟩
    simp only [face,ite_true]
    rw [abs_of_nonpos (sub_nonpos.mpr hx2.le)]
    linarith [(abs_lt.mp ha).1]

lemma strip_covered (hh : 0 < h) (hR : R + 5 ≤ h) (hn : (region h S)ᶜ.Nonempty)
    (hx : x ∈ stripSet (region h S) R) :
    ∃ b ∈ boundaryCells S, ∃ j high, x ∈ slab h (R+5) b j high := by
  classical
  have hdist : infDist x (region h S)ᶜ ≤ R+4 := le_of_not_gt hx.2
  obtain ⟨y,hy,hy'⟩ := (infDist_lt_iff hn).mp (by linarith :
    infDist x (region h S)ᶜ < R+5)
  have hb := (mem_region hh).mp hx.1
  have hc : idx h y ∉ S := fun hc => hy ((mem_region hh).mpr hc)
  have hx' : x ∈ box h (idx h x) := (mem_box hh).mpr rfl
  have hyb : y ∉ box h (idx h x) := fun h => hc (by rw [(mem_box hh).mp h]; exact hb)
  refine ⟨_,Finset.mem_filter.mpr ⟨hb,idx h y,hc,?_⟩,exit_face hx' hyb hy'⟩
  exact idx_neighbor hh hx' ((mem_box hh).mpr rfl) (hy'.trans_le hR)

end QuantumVDW.Corridor
