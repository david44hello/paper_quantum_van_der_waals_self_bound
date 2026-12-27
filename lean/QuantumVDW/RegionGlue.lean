module

public import QuantumVDW.DistanceCost
public import QuantumVDW.StripPacking

/-!
# Gluing disjoint finite domains
## version 0.20 — 20261226. Uniform estimates for bounded strengths and chemical potentials. The error depends on boundary cells alone. The constant is uniform in the mesh, size of the box, states, and inverse range.
-/

@[expose] public section
open Set MeasureTheory Metric
noncomputable section
namespace QuantumVDW.Corridor
open GridCut Kac Packing
variable {d t : ℕ} {g : Gas d} {h R α γ : ℝ} {S : Finset (Site d)}

def board (d t : ℕ) := (Finset.univ : Finset (Cell d t)).image index

lemma board_bounds (hh : 0 < h) (hS : S ⊆ board d t) {x : Pt d} (hx : x ∈ region h S)
    (i : Fin d) : x i ∈ Ico 0 (t*h) := by
  obtain ⟨b,hb,hx⟩ := mem_iUnion₂.mp hx
  obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp (hS hb)
  have hi := hx i (mem_univ _)
  simp only [index,Int.cast_natCast,mem_Ico] at hi
  have he : ((c i).val : ℝ)+1 ≤ t := by exact_mod_cast (c i).isLt
  exact ⟨(by positivity : 0 ≤ h*(c i).val).trans hi.1,
    hi.2.trans_le (by linarith [mul_le_mul_of_nonneg_left he hh.le])⟩

lemma board_ne (hd : 2 ≤ d) (hh : 0 < h) (hS : S ⊆ board d t) :
    (region h S)ᶜ.Nonempty := by
  refine ⟨fun _ => -1,fun hc => ?_⟩
  have he : (0:ℝ) ≤ -1 := (board_bounds hh hS hc ⟨0,by omega⟩).1
  linarith

lemma board_inside (hr : 0 ≤ R) (hh : 0 < h) (hS : S ⊆ board d t) :
    deep (region h S) R ⊆ cube d (t*h) := by
  intro x hx i _
  obtain ⟨h0,h1⟩ := board_bounds hh hS (deep_sub _ hr hx) i
  refine ⟨?_,h1⟩
  have hpos : 0 < infDist x (region h S)ᶜ := hr.trans_lt hx
  by_contra! hn
  let r := infDist x (region h S)ᶜ / 2
  have hp : 0 < r := half_pos hpos
  let y := fun j => x j - r
  have hy : y ∈ (region h S)ᶜ := fun hy => by
    have hyi : 0 ≤ x i - r := (board_bounds hh hS hy i).1
    linarith
  have hd : dist x y ≤ r := by
    rw [dist_eq_norm_sub]
    refine (pi_norm_le_iff_of_nonneg hp.le).mpr fun j => ?_
    simp [y,abs_of_pos hp]
  exact (half_lt_self hpos).not_ge ((infDist_le_dist_of_mem hy).trans hd)

lemma total_lower_le (g : Gas d) {δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1) :
    total false g.J δ ≤ 1 := by
  have hi : Integrable g.J := by
    by_contra h
    exact one_ne_zero (g.unit_mass.symm.trans (integral_undef h))
  rw [← g.unit_mass]
  refine integral_mono (step_int g.long hδ h1 false) hi fun x => (edge_compare g.long ?_).1
  intro i
  obtain ⟨ha,hb⟩ := ((mem_box hδ).mpr (rfl : idx δ x = idx δ x)) i (mem_univ _)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma rate_bound (g : Gas d) (hα : 0 < α) (hg : 0 < γ) (hh : 1 ≤ h) (h1 : γ*h ≤ 1) :
    rate g α γ h (cellCount d h) ≤ α * ((d:ℝ)+3)^d := by
  have hp := zero_lt_one.trans_le hh
  have hc : cellCount d h ≤ ((d:ℝ)+3)^d * h^d := by
    rw [cellCount,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hl := total_lower_le g (mul_pos hg hp) h1
  calc _ ≤ α * (1 / h^d) * cellCount d h := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hl (by positivity)) hα.le)
          (cellCount_nonneg hp.le)
    _ ≤ α * (1 / h^d) * (((d:ℝ)+3)^d * h^d) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by field_simp

theorem region_glue (g : Gas d) {M : ℝ} (hM : 0 < M) :
    ∃ C > 0, ∀ α μ : ℝ, 0 < α → α ≤ M → |μ| ≤ M → ∀ γ h : ℝ, 0 < γ → g.r+5 ≤ h → γ*h ≤ 1 →
      ∀ (t : ℕ) (Z : Type) [Fintype Z] [DecidableEq Z] (N : Z → ℕ)
        (ψ : ∀ z, Sector g (N z)) (U : Z → Set (Pt d)) (S : Z → Finset (Site d)),
      (∀ z, g.normalized (U z) (ψ z)) → (∀ i j, i ≠ j → Disjoint (S i) (S j)) →
      (∀ z, S z ⊆ board d t) → BddAbove (payoffs g (g.potential α γ) μ (t*h)) →
      (∑ z, sharp g (g.potential α γ) μ (ψ z) (region h (S z))) +
        bonus (t := t) g α γ h (fun z => sharpCount (ψ z) (region h (S z)) h) / 2 ≤
        g.tot (g.potential α γ) μ (t*h) +
          C * h^(d-1) * ∑ z, ((boundaryCells (S z)).card:ℝ) := by
  obtain ⟨B,hB⟩ := profile_bound
  obtain ⟨A,hA,ha⟩ := uniform_rows g
  let C := A * (1 + M)
  have hc : 0 ≤ C := by unfold C; positivity
  have hr := zero_le_one.trans g.short.one_le
  have hK := g.kinetic_pos
  have hb : 0 ≤ cellPrice d g.r := by unfold cellPrice facePrice; positivity
  let W := M + C + M * ((d:ℝ)+3)^d + g.K * slopeCost d B
  have hw : 0 ≤ W := by unfold W slopeCost; positivity
  refine ⟨1 + W * cellPrice d g.r, by positivity, ?_⟩
  intro α μ hα hu hμ γ h hg hh h1 t Z _ _ N ψ U S hp hd hs hQ
  have h2 : 1 ≤ h := by linarith
  have h0 := zero_lt_one.trans_le h2
  have hg1 : γ ≤ 1 := (le_mul_of_one_le_right hg.le h2).trans h1
  have has : Assigned (fun z => region h (S z)) h t := by
    intro b i j hn
    by_cases hi : index b ∈ S i
    · exact Or.inr (region_box_disjoint h0 (Finset.disjoint_left.mp (hd i j hn) hi))
    · exact Or.inl (region_box_disjoint h0 hi)
  have hm z := strip_packing hr hh (board_ne g.dim h0 (hs z))
  have hrow : RowBound (g.potential α γ) C := by
    intro n x hx i s hi
    refine (ha α γ hg hg1 n x hx i s hi).trans ?_
    unfold C
    rw [abs_of_pos hα]
    gcongr
  have he := glue_strips hp hB (fun z => measurable_region h (S z))
    (fun i j hn => region_disjoint h0 (hd i j hn)) hm (fun z => board_inside hr h0 (hs z))
    has hα hg h2 h1 hc hrow hQ
  refine he.trans (add_le_add le_rfl ?_)
  have hr' : cost g α γ h μ C B ≤ W := by
    unfold W cost lossRate
    linarith [rate_bound g hα hg h2 h1,
      mul_le_mul_of_nonneg_right hu (show 0 ≤ ((d:ℝ)+3)^d by positivity)]
  rw [← Finset.sum_mul]
  have hn : 0 ≤ ∑ z, ((boundaryCells (S z)).card:ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  refine (mul_le_mul_of_nonneg_right hr' (by positivity)).trans ?_
  linarith [mul_nonneg (show 0 ≤ h^(d-1) by positivity) hn]

end QuantumVDW.Corridor
