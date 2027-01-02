module

public import QuantumVDW.FirstMean
public import QuantumVDW.Comparison

/-!
# Translation by a uniform block offset
## version 0.10 — 20261226. Use a finite set containing every offset that can let a seed cover any point of the board. All sites then have exactly the same coverage probability.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace QuantumVDW.Glue
open GridCut Kac Corridor
variable {Ω : Type} [Fintype Ω] {d t : ℕ}

def offsets (D : Ω → Finset (Site d)) (t : ℕ) :=
  insert (0 : Site d) ((board d t).biUnion fun b =>
    Finset.univ.biUnion fun i => (D i).image (fun a => b-a))

lemma mem_offsets (D : Ω → Finset (Site d)) (b : Cell d t) (i : Ω)
    {a : Site d} (ha : a ∈ D i) : index b - a ∈ offsets D t :=
  Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
    ⟨index b, Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩,
      Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨a,ha,rfl⟩⟩⟩)

def size (D : Ω → Finset (Site d)) (t : ℕ) : ℝ := (offsets D t).card

lemma size_pos (D : Ω → Finset (Site d)) (t : ℕ) : 0 < size D t := by
  unfold size
  exact_mod_cast Finset.card_pos.mpr ⟨0, Finset.mem_insert_self _ _⟩

abbrev Draw (D : Ω → Finset (Site d)) (t : ℕ) := Ω × ↥(offsets D t)

def cover (D : Ω → Finset (Site d)) (b : Cell d t) : Set (Draw D t) :=
  {p | index b - p.2.val ∈ D p.1}

def random (w : Law Ω) (D : Ω → Finset (Site d)) (t : ℕ) : PMF (Draw D t) :=
  PMF.ofFintype (fun p => ENNReal.ofReal (w.weight p.1 / size D t)) (by
    have hs := size_pos D t
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => div_nonneg (w.nonneg i.1) hs.le),
      Fintype.sum_prod_type]
    have he (i : Ω) : (∑ _ : ↥(offsets D t), w.weight i / size D t) = w.weight i := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
      exact mul_div_cancel₀ _ hs.ne'
    simp only [he,w.total,ENNReal.ofReal_one])

variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

def distribution (w : Law Ω) (D : Ω → Finset (Site d)) (t : ℕ) : Measure (Draw D t) :=
  (random w D t).toMeasure

instance prob_distribution (w : Law Ω) (D : Ω → Finset (Site d)) (t : ℕ) :
    IsProbabilityMeasure (distribution w D t) := by unfold distribution; infer_instance

lemma prob_draw (w : Law Ω) (D : Ω → Finset (Site d)) (p : Draw D t) :
    (distribution w D t).real {p} = w.weight p.1 / size D t := by
  rw [measureReal_def,distribution,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    random,PMF.ofFintype_apply,ENNReal.toReal_ofReal
      (div_nonneg (w.nonneg _) (size_pos D t).le)]

lemma draw_mean (w : Law Ω) (D : Ω → Finset (Site d)) (f : Draw D t → ℝ) :
    (∫ p, f p ∂distribution w D t) =
      w.mean (fun i => ∑ z : ↥(offsets D t), f (i,z)) / size D t := by
  rw [integral_fintype ((finiteBM f).integrable _),Fintype.sum_prod_type,Law.mean,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [smul_eq_mul,prob_draw]
  ring

lemma draw_cover (w : Law Ω) (D : Ω → Finset (Site d)) (b : Cell d t)
    (f : Draw D t → ℝ) (G : Ω → Site d → ℝ)
    (hf : ∀ p ∈ cover D b, f p = G p.1 (index b - p.2.val)) :
    (∫ p in cover D b, f p ∂distribution w D t) =
      w.mean (fun i => ∑ z ∈ D i, G i z) / size D t := by
  classical
  rw [← integral_indicator (Set.toFinite _).measurableSet,draw_mean]
  congr 2
  funext i
  simp only [indicator_apply,← Finset.sum_filter]
  refine Finset.sum_bij (fun z _ => index b - z.val)
    (fun z hz => (Finset.mem_filter.mp hz).2) (fun z _ y _ h => Subtype.ext (sub_right_inj.mp h)) ?_
    (fun z hz => hf (i,z) (Finset.mem_filter.mp hz).2)
  intro a ha
  let z : ↥(offsets D t) := ⟨index b-a,mem_offsets D b i ha⟩
  have he : index b - z.val = a := sub_sub_cancel _ _
  refine ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,he⟩
  change index b - z.val ∈ D i
  rwa [he]

def mass (w : Law Ω) (D : Ω → Finset (Site d)) := w.mean fun i => ((D i).card:ℝ)

lemma prob_cover (w : Law Ω) (D : Ω → Finset (Site d)) (b : Cell d t) :
    (distribution w D t).real (cover D b) = mass w D / size D t := by
  have he := draw_cover w D b (fun _ => 1) (fun _ _ => 1) (fun _ _ => rfl)
  simpa [setIntegral_const,mass] using he

end QuantumVDW.Glue
