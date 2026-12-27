module

public import QuantumVDW.CubeCut
public import QuantumVDW.RandomBox
public import QuantumVDW.GridEnergy

/-! # Cutting a bulk trial vector into cells

This proof uses neither a periodic ground state nor translation averaging.
Packing in strips controls both errors for every separated configuration.
-/

@[expose] public section
open MeasureTheory Filter Set Topology
noncomputable section

namespace QuantumVDW.GridCut
open Slice Truncate QuantumVDW.Localization Packing

variable {d n t : ℕ} {g : Gas d} {α γ h : ℝ} {ψ : Sector g n}

def capacity (d : ℕ) := (2*(d:ℝ)+4)^d

theorem occupancy {a : Fin n → Cell d t} {x : Position d n}
    (hx : separated x) (hh : 1 ≤ h) (fit : ∀ i, Fits h (a i) (x i)) (z : Cell d t) :
    ((fiber a z).card : ℝ) ≤ capacity d * h^d := by
  have hpos : 0 < h := one_pos.trans_le hh
  let v := fun k => (z k).val * h
  have h1 := card_le_cellCount hx (fiber a z) v (s := h+1) (by positivity)
  refine (h1 ?_).trans ?_
  · intro i hi j
    have he : a i = z := (Finset.mem_filter.mp hi).2
    simpa only [v, he, add_assoc] using fit i j
  · rw [capacity, ← mul_pow, cellCount]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)]) _

theorem measured_count {a : Fin n → Cell d t} (hh : 1 ≤ h)
    (hψ : g.normalized (cube d (t*h)) ψ)
    {C : ℝ} (hw : Multiplier (mask h a) 1 C) (hn : (mulSmooth ψ hw).mass ≠ 0)
    (z : Cell d t) : ((fiber a z).card : ℝ) ≤ capacity d * h^d := by
  by_contra hbad
  apply hn
  refine Finset.sum_eq_zero fun σ _ => integral_eq_zero_of_ae ?_
  filter_upwards [hψ.2.1 σ] with x hx
  by_cases h0 : (mulSmooth ψ hw).val σ x = 0
  · simp [h0]
  change (mask h a x : ℂ) * ψ.val σ x ≠ 0 at h0
  obtain ⟨hsep,hc⟩ := hx (right_ne_zero_of_mul h0)
  have hne : mask h a x ≠ 0 := by simpa using left_ne_zero_of_mul h0
  exact (hbad (occupancy hsep hh (mask_fits hc hne) z)).elim

/-- The cost of a grid cut has a constant independent of γ, h and the number of boxes.
The window length is one and each side h is at least the range of the attraction. -/
theorem cube_cut (g : Gas d) (hα : 0 < α) (hφ : ∀ y, 1 ≤ eucl y → 0 ≤ g.φ y) :
    CubeCut g α := by
  obtain ⟨A,hA⟩ := g.long.bounded
  have hA0 := (g.long.nonneg 0).trans (hA 0)
  obtain ⟨B,hB,hder⟩ := exists_window_bound
  let D := (g.K * (d * (3 * B^2)) + α * kacBound d A) * (d * stripBound d)
  have hD : 0 ≤ D := by
    have hk := g.kinetic_pos
    have hs := stripBound_pos d
    have hK : 0 ≤ kacBound d A := by unfold kacBound; positivity
    unfold D
    positivity
  refine ⟨capacity d, by unfold capacity; positivity, D+1, by positivity, ?_⟩
  intro γ hg hg1 h hh t ht n ψ hψ
  have h1 := ((one_le_inv₀ hg).mpr hg1).trans hh
  have hh0 := one_pos.trans_le h1
  have ht0 : 0 < t := ht
  let hw : ∀ a : Fin n → Cell d t, Multiplier (mask h a) 1 (n * (d * B)) :=
    mask_multiplier ht h1 hB (hder t h)
  let w : Law (Fin n → Cell d t) :=
    { weight := fun a => (mulSmooth ψ (hw a)).mass
      nonneg := fun _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
      total := (sum_mass hw (mask_sq ht h1) ψ).trans hψ.1 }
  have hcard : Fintype.card (Cell d t) = t^d := by simp [Cell]
  have hcardpos : 0 < (Fintype.card (Cell d t) : ℝ) := by rw [hcard]; positivity
  obtain ⟨m,p,N,hN,hm⟩ := random_box w (fun a z => (fiber a z).card)
    (show 0 ≤ capacity d * h^d by unfold capacity; positivity) hcardpos
    (fun a ha => measured_count h1 hψ (hw a) ha)
  refine ⟨m,p,N,hN,?_,?_⟩
  · have he := hm (fun k : ℕ => (k:ℝ))
    simp only [← Nat.cast_sum, sum_counts, ← Finset.mul_sum, w.total, mul_one, hcard, Nat.cast_pow] at he
    exact he
  · rw [hm, hcard, Nat.cast_pow]
    have hlow := grid_energy hψ hφ hA hα hg hg1 ht hh hB (hder t h) hw
    change (∑ a, sumBottom g (g.potential α γ) a * (mulSmooth ψ (hw a)).mass) / (t:ℝ)^d ≤ _
    refine (div_le_div_of_nonneg_right hlow (by positivity : 0 ≤ (t:ℝ)^d)).trans ?_
    rw [add_div]
    refine add_le_add le_rfl ?_
    calc
      _ = D * (h^(d-1)/γ) := by
        unfold D sizeCost
        field_simp
      _ ≤ (D+1) * (h^(d-1)/γ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end QuantumVDW.GridCut
