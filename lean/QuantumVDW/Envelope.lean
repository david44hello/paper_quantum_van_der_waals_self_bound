module

public import QuantumVDW.Grid
public import QuantumVDW.Model

/-!
# Upper and lower Riemann sums for the long force
## version 0.10 — 20261226. The extrema are taken over enlarged cells to allow a unit overlap of localized states.

The argument uses the cube construction for the classical gas. We keep two
step functions so that the upper and lower estimates apply to different
families of states without a common probability space.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace QuantumVDW.Kac

variable {d : ℕ} {δ : ℝ} {J : Pt d → ℝ} {k : Site d}

def box (δ : ℝ) (k : Site d) : Set (Pt d) :=
  Set.univ.pi fun i => Ico (δ * k i) (δ * k i + δ)

def band (δ : ℝ) (k : Site d) : Set (Pt d) :=
  {x | ∀ i, |x i - δ * k i| ≤ 2*δ}

def idx (δ : ℝ) (x : Pt d) : Site d := fun i => ⌊x i / δ⌋

lemma measurable_box (δ : ℝ) (k : Site d) : MeasurableSet (box δ k) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

lemma vol_box (hδ : 0 < δ) (k : Site d) : volume.real (box δ k) = δ ^ d := by
  rw [measureReal_def,box,volume_pi_pi]
  simp [ENNReal.toReal_ofReal hδ.le]

lemma mem_box (hδ : 0 < δ) {x : Pt d} : x ∈ box δ k ↔ idx δ x = k := by
  simp only [box, Set.mem_pi,mem_univ,forall_true_left,mem_Ico,funext_iff,idx,Int.floor_eq_iff]
  refine forall_congr' fun i => ?_
  rw [le_div_iff₀ hδ,div_lt_iff₀ hδ]
  ring_nf

lemma measurable_idx (δ : ℝ) : Measurable (idx δ : Pt d → Site d) :=
  measurable_pi_iff.mpr fun i => Int.measurable_floor.comp
    ((measurable_pi_apply (X := fun _ : Fin d => ℝ) i).div_const _)

lemma idx_near (hδ : 0 < δ) {x y : Pt d} (hy : y ∈ band δ (idx δ x)) (i : Fin d) :
    |y i - x i| ≤ 3 * δ := by
  obtain ⟨h1,h2⟩ := ((mem_box hδ).mpr (rfl : idx δ x = idx δ x)) i (mem_univ _)
  obtain ⟨h3,h4⟩ := abs_le.mp (hy i)
  rw [abs_le]
  constructor <;> linarith

def edge (high : Bool) (J : Pt d → ℝ) (δ : ℝ) (k : Site d) :=
  if high then sSup (J '' band δ k) else sInf (J '' band δ k)

def step (high : Bool) (J : Pt d → ℝ) (δ : ℝ) (x : Pt d) :=
  edge high J δ (idx δ x)

def weight (high : Bool) (J : Pt d → ℝ) (δ : ℝ) (k : Site d) :=
  δ ^ d * edge high J δ k

lemma band_nonempty (hδ : 0 < δ) (k : Site d) : (band δ k).Nonempty :=
  ⟨fun i => δ * k i,fun i => by simp [hδ.le]⟩

lemma edge_bounds (hδ : 0 < δ) (high : Bool) (k : Site d)
    {a b : ℝ} (h : ∀ y ∈ band δ k, J y ∈ Icc a b) : edge high J δ k ∈ Icc a b := by
  have hn := (band_nonempty hδ k).image J
  have hu : b ∈ upperBounds (J '' band δ k) := by rintro _ ⟨y,hy,rfl⟩; exact (h y hy).2
  have hl : a ∈ lowerBounds (J '' band δ k) := by rintro _ ⟨y,hy,rfl⟩; exact (h y hy).1
  have hx := hn.choose_spec
  cases high
  · exact ⟨le_csInf hn hl,(csInf_le ⟨a,hl⟩ hx).trans (hu hx)⟩
  · exact ⟨(hl hx).trans (le_csSup ⟨b,hu⟩ hx),csSup_le hn hu⟩

lemma edge_compare (hJ : IsLongForce J) {y : Pt d} (hy : y ∈ band δ k) :
    edge false J δ k ≤ J y ∧ J y ≤ edge true J δ k := by
  obtain ⟨B,hB⟩ := hJ.bounded
  have hm := mem_image_of_mem J hy
  exact ⟨csInf_le ⟨0,by rintro _ ⟨z,-,rfl⟩; exact hJ.nonneg _⟩ hm,
    le_csSup ⟨B,by rintro _ ⟨z,-,rfl⟩; exact hB _⟩ hm⟩

lemma edge_nonneg (hJ : IsLongForce J) (hδ : 0 < δ) (high : Bool) (k : Site d) :
    0 ≤ edge high J δ k := by
  obtain ⟨B,hB⟩ := hJ.bounded
  exact (edge_bounds hδ high k (fun y _ => ⟨hJ.nonneg y,hB y⟩)).1

lemma weight_nonneg (hJ : IsLongForce J) (hδ : 0 < δ) (high : Bool) (k : Site d) :
    0 ≤ weight high J δ k := mul_nonneg (by positivity) (edge_nonneg hJ hδ high k)

def big (d : ℕ) := Set.univ.pi fun _ : Fin d => Icc (-4 : ℝ) 4

lemma big_compact (d : ℕ) : IsCompact (big d) := isCompact_univ_pi fun _ => isCompact_Icc

lemma outside_step (hJ : IsLongForce J) (hδ : 0 < δ) (hδ' : δ ≤ 1) (high : Bool)
    {x : Pt d} (hx : x ∉ big d) : step high J δ x = 0 := by
  have he : ∀ y ∈ band δ (idx δ x), J y ∈ Icc 0 0 := by
    intro y hy
    rw [hJ.support y]
    · exact ⟨le_rfl,le_rfl⟩
    intro hb
    apply hx
    intro i _
    obtain ⟨h1,h2⟩ := hb i (mem_univ _)
    obtain ⟨h3,h4⟩ := abs_le.mp (idx_near hδ hy i)
    constructor <;> linarith
  have h := edge_bounds hδ high _ he
  exact le_antisymm h.2 h.1

lemma step_meas (high : Bool) (J : Pt d → ℝ) (δ : ℝ) : Measurable (step high J δ) :=
  (measurable_of_countable (edge high J δ)).comp (measurable_idx δ)

lemma step_bound (hJ : IsLongForce J) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    {B : ℝ} (hB : ∀ x, J x ≤ B) (high : Bool) (x : Pt d) :
    ‖step high J δ x‖ ≤ (big d).indicator (fun _ => B) x := by
  by_cases hx : x ∈ big d
  · rw [indicator_of_mem hx,Real.norm_eq_abs,step,abs_of_nonneg (edge_nonneg hJ hδ _ _)]
    exact (edge_bounds hδ high _ (fun y _ => ⟨hJ.nonneg y,hB y⟩)).2
  · simp [outside_step hJ hδ hδ' high hx,hx]

lemma int_big (d : ℕ) (B : ℝ) : Integrable ((big d).indicator fun _ => B) :=
  (integrable_indicator_iff (big_compact d).measurableSet).mpr
    (integrableOn_const (big_compact d).measure_lt_top.ne)

lemma step_int (hJ : IsLongForce J) (hδ : 0 < δ) (hδ' : δ ≤ 1) (high : Bool) :
    Integrable (step high J δ) := by
  obtain ⟨B,hB⟩ := hJ.bounded
  exact (int_big d B).mono' (step_meas _ _ _).aestronglyMeasurable
    (.of_forall (step_bound hJ hδ hδ' hB high))

theorem step_limit (hJ : IsLongForce J) (high : Bool) :
    Tendsto (fun δ : ℝ => ∫ x, step high J δ x) (𝓝[>] 0) (𝓝 (∫ x, J x)) := by
  obtain ⟨B,hB⟩ := hJ.bounded
  refine tendsto_integral_filter_of_dominated_convergence ((big d).indicator fun _ => B)
    (.of_forall fun δ => (step_meas _ _ _).aestronglyMeasurable) ?_ (int_big d B) ?_
  · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ))] with δ hδ
    exact .of_forall (step_bound hJ hδ.1 hδ.2 hB high)
  filter_upwards [hJ.continuous_ae] with x hx
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨ρ,hρ,hc⟩ := Metric.continuousAt_iff.mp hx (η / 2) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < ρ / 4 by positivity)] with δ hδ
  have hb : ∀ y ∈ band δ (idx δ x), J y ∈ Icc (J x - η / 2) (J x + η / 2) := by
    intro y hy
    have hd : dist y x < ρ := (dist_pi_lt_iff hρ).mpr fun i => by
      rw [Real.dist_eq]
      linarith [idx_near hδ.1 hy i,hδ.2]
    have he := hc hd
    rw [Real.dist_eq,abs_lt] at he
    constructor <;> linarith
  have he := edge_bounds hδ.1 high _ hb
  rw [Real.dist_eq,abs_lt,step]
  constructor <;> linarith [he.1,he.2]

end QuantumVDW.Kac
