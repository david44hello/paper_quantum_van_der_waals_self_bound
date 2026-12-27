module

public import QuantumVDW.Envelope
public import QuantumVDW.GridPairs

/-!
# Row and column sums of block interactions
## version 0.10 — 20261226. Deep inside a cube a row samples the full kernel. All partial rows and columns have a common upper bound.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Kac
open GridCut

variable {d k t m : ℕ} {δ : ℝ} {J : Pt d → ℝ}

def total (high : Bool) (J : Pt d → ℝ) (δ : ℝ) := ∫ x, step high J δ x

def index (b : Cell d t) : Site d := fun i => (b i).val

lemma index_injective : Function.Injective (index : Cell d t → Site d) := by
  intro b c he
  funext i
  exact Fin.ext (by exact_mod_cast (show ((b i).val:ℤ) = (c i).val from congrFun he i))

def coeff (high : Bool) (J : Pt d → ℝ) (δ : ℝ) (b c : Cell d t) :=
  weight high J δ (index b - index c)

lemma coeff_nn (hJ : IsLongForce J) (hδ : 0 < δ) (high : Bool) (b c : Cell d t) :
    0 ≤ coeff high J δ b c := weight_nonneg hJ hδ high _

lemma tile_sum {ι : Type*} [Fintype ι] (f : ι → Site d) (hf : Function.Injective f)
    (hJ : IsLongForce J) (hδ : 0 < δ) (h1 : δ ≤ 1) (high : Bool) :
    ∑ i, weight high J δ (f i) =
      ∫ x in ⋃ i, box δ (f i), step high J δ x := by
  have he : (⋃ i, box δ (f i)) = ⋃ i ∈ Finset.univ, box δ (f i) := by simp
  rw [he, integral_biUnion_finset _ (fun i _ => measurable_box δ (f i)) ?_
    (fun i _ => (step_int hJ hδ h1 high).integrableOn)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [setIntegral_congr_fun (g := fun _ => edge high J δ (f i)) (measurable_box _ _) ?_,
      setIntegral_const,vol_box hδ,smul_eq_mul]
    · rfl
    · intro x hx
      rw [step,(mem_box hδ).mp hx]
  · intro i _ j _ hij
    rw [Function.onFun,Set.disjoint_left]
    intro x hx hy
    exact hij (hf (((mem_box hδ).mp hx).symm.trans ((mem_box hδ).mp hy)))

lemma tile_le {ι : Type*} [Fintype ι] (f : ι → Site d) (hf : Function.Injective f)
    (hJ : IsLongForce J) (hδ : 0 < δ) (h1 : δ ≤ 1) (high : Bool) :
    ∑ i, weight high J δ (f i) ≤ total high J δ := by
  rw [tile_sum f hf hJ hδ h1]
  exact setIntegral_le_integral (step_int hJ hδ h1 _) (.of_forall fun x => edge_nonneg hJ hδ _ _)

lemma row_le (hJ : IsLongForce J) (hδ : 0 < δ) (h1 : δ ≤ 1) (high : Bool) (b : Cell d t) :
    ∑ c, coeff high J δ b c ≤ total high J δ :=
  tile_le (fun c : Cell d t => index b - index c)
    (fun _ _ h => index_injective (sub_right_inj.mp h)) hJ hδ h1 high

lemma column_le (hJ : IsLongForce J) (hδ : 0 < δ) (h1 : δ ≤ 1) (high : Bool) (c : Cell d t) :
    ∑ b, coeff high J δ b c ≤ total high J δ :=
  tile_le (fun b : Cell d t => index b - index c)
    (fun _ _ h => index_injective (sub_left_inj.mp h)) hJ hδ h1 high

def interiorCell (m : ℕ) (b : Cell d k) : Cell d (k + 2*m) :=
  fun i => ⟨(b i).val + m,by have := (b i).isLt; omega⟩

lemma interior_inj (m : ℕ) : Function.Injective (interiorCell (d := d) (k := k) m) := by
  intro b c he
  funext i
  exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val (congrFun he i)))

lemma interior_cover (hδ : 0 < δ) (hm : 4 / δ + 1 ≤ m) (b : Cell d k) :
    big d ⊆ ⋃ c : Cell d (k+2*m), box δ (index (interiorCell m b) - index c) := by
  intro x hx
  have hidx (i : Fin d) : -(m:ℤ) ≤ idx δ x i ∧ idx δ x i ≤ m := by
    have hb : x i ∈ Icc (-4 : ℝ) 4 := hx i (mem_univ _)
    have hl : -(4/δ) ≤ x i / δ := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right hb.1 hδ.le
    have hu := div_le_div_of_nonneg_right hb.2 hδ.le
    have hd : - (m : ℝ) ≤ (idx δ x i : ℝ) ∧ (idx δ x i : ℝ) ≤ m := by
      unfold idx
      constructor <;> linarith [Int.floor_le (x i/δ),Int.lt_floor_add_one (x i/δ)]
    exact_mod_cast hd
  let c : Cell d (k+2*m) := fun i =>
    ⟨(((b i).val:ℤ) + m - idx δ x i).toNat,by
      have := (b i).isLt
      have := hidx i
      omega⟩
  refine mem_iUnion.mpr ⟨c,(mem_box hδ).mpr ?_⟩
  funext i
  have := hidx i
  simp only [Pi.sub_apply,index,interiorCell,c,Nat.cast_add]
  omega

lemma row_eq (hJ : IsLongForce J) (hδ : 0 < δ) (h1 : δ ≤ 1)
    (hm : 4 / δ + 1 ≤ m) (high : Bool) (b : Cell d k) :
    ∑ c, coeff high J δ (interiorCell m b) c = total high J δ := by
  unfold coeff
  rw [tile_sum (fun c : Cell d (k+2*m) => index (interiorCell m b) - index c)
    (fun _ _ h => index_injective (sub_right_inj.mp h)) hJ hδ h1]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
    outside_step hJ hδ h1 high fun h => hx (interior_cover hδ hm b h)

theorem total_lower (hJ : IsLongForce J) (hδ : 0 < δ) (h1 : δ ≤ 1)
    (hm : 4 / δ + 1 ≤ m) (high : Bool) (k : ℕ) :
    (k : ℝ)^d * total high J δ ≤
      ∑ b : Cell d (k+2*m), ∑ c, coeff high J δ b c := by
  let f := fun b : Cell d (k+2*m) => ∑ c, coeff high J δ b c
  let s := (Finset.univ : Finset (Cell d k)).image (interiorCell m)
  have hi : ∑ b ∈ s, f b ≤ ∑ b, f b :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => coeff_nn hJ hδ _ _ _)
  unfold s at hi
  rw [Finset.sum_image (interior_inj m).injOn] at hi
  simpa [f,row_eq hJ hδ h1 hm,Cell] using hi

end QuantumVDW.Kac
