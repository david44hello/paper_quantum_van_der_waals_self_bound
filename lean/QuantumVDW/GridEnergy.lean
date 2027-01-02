module

public import QuantumVDW.GridAmplitude
public import QuantumVDW.Potentials

/-! # Kinetic and interaction costs of the smooth grid cut -/

@[expose] public section
open MeasureTheory Filter Topology Set
noncomputable section

namespace QuantumVDW.GridCut
open Slice Truncate QuantumVDW.Localization Packing

variable {d n t : ℕ} {g : Gas d} {h γ α A B : ℝ} {ψ : Sector g n}

def sizeCost (d t : ℕ) (h γ : ℝ) := d * stripBound d * t^d * (h^(d-1) / γ)

lemma mean_const (ψ : Sector g n) (c : ℝ) :
    meanPotential ψ (fun _ => c) = c * ψ.mass := by
  simp only [meanPotential, Wave.mass, integral_const_mul, Finset.mul_sum]

lemma grid_kinetic (hψ : g.normalized (cube d (t*h)) ψ)
    (ht : 1 ≤ t) (hg : 0 < γ) (hg1 : γ ≤ 1) (hh : γ⁻¹ ≤ h)
    (hB : 0 ≤ B) (hb : ∀ i : Fin t, ∀ x, |deriv (window h i) x| ≤ B) :
    cost (mask h : (Fin n → Cell d t) → Position d n → ℝ) ψ ≤
      sizeCost d t h γ * (d * (3 * B^2)) := by
  let w := (mask h : (Fin n → Cell d t) → Position d n → ℝ)
  have h1 := ((one_le_inv₀ hg).mpr hg1).trans hh
  have hw : ∀ a, Multiplier (w a) 1 (n * (d * B)) := mask_multiplier ht h1 hB hb
  let c := sizeCost d t h γ * (d * (3 * B^2))
  have aux (σ : Fin (g.spin ^ n)) : (∑ i, ∑ j,
      ∫ x, (∑ a, fderiv ℝ (w a) x (dir i j)^2) * ‖ψ.val σ x‖ ^ 2)
      ≤ c * ∫ x, ‖ψ.val σ x‖ ^ 2 := by
    let F := fun i j (x : Position d n) => (∑ a, fderiv ℝ (w a) x (dir i j)^2) * ‖ψ.val σ x‖ ^ 2
    have hi (i j) : Integrable (F i j) := integrable_cost hw ψ σ _
    change (∑ i, ∑ j, ∫ x, F i j x) ≤ _
    have he (i : Fin n) : ∑ j, ∫ x, F i j x = ∫ x, ∑ j, F i j x :=
      (integral_finsetSum _ (fun j _ => hi i j)).symm
    simp_rw [he]
    rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j),
      ← integral_const_mul]
    refine integral_mono_ae (integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => hi i j) ((integrable_norm_sq ψ σ).const_mul c) ?_
    filter_upwards [hψ.2.1 σ] with x hx
    simp only [F, ← Finset.sum_mul]
    by_cases he : ψ.val σ x = 0
    · simp [he]
    · exact mul_le_mul_of_nonneg_right (mask_cost_bound ht hg hg1 hh hb (hx he).1 (hx he).2)
        (sq_nonneg _)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun σ _ => aux σ)
  rw [← Finset.mul_sum, show (∑ σ, ∫ x, ‖ψ.val σ x‖ ^ 2) = 1 from hψ.1, mul_one] at hsum
  exact hsum

lemma piece_energy (hψ : g.normalized (cube d (t*h)) ψ)
    (hφ : ∀ y, 1 ≤ eucl y → 0 ≤ g.φ y) (hA : ∀ y, g.J y ≤ A)
    (hα : 0 < α) (hg : 0 < γ) (hg1 : γ ≤ 1) (ht : 1 ≤ t) (hh : γ⁻¹ ≤ h)
    {a : Fin n → Cell d t} {C : ℝ} (hw : Multiplier (mask h a) 1 C) :
    sumBottom g (g.potential α γ) a * (mulSmooth ψ hw).mass ≤
      g.energy (g.potential α γ) (mulSmooth ψ hw) +
      sizeCost d t h γ * (α * kacBound d A) * (mulSmooth ψ hw).mass := by
  obtain ⟨R,hv⟩ := g.finite_potential α hg
  let c := sizeCost d t h γ * (α * kacBound d A)
  have hb : finitePotential (mulSmooth ψ hw) (fun _ => c) :=
    fun σ => (integrable_norm_sq _ σ).const_mul c
  rw [← mean_const _ (sizeCost d t h γ * (α * kacBound d A))]
  refine split_energy hv (grouped_mask hψ hw) hb ?_
  intro σ
  filter_upwards [hψ.2.1 σ] with x hx hne
  have hχ : mask h a x ≠ 0 := by simpa using left_ne_zero_of_mul hne
  obtain ⟨hsep,hc⟩ := hx (right_ne_zero_of_mul hne)
  exact cut_pair_bound hsep hφ hA hα hg hg1 ht hh hc (mask_fits hc hχ)

theorem grid_energy (hψ : g.normalized (cube d (t*h)) ψ)
    (hφ : ∀ y, 1 ≤ eucl y → 0 ≤ g.φ y) (hA : ∀ y, g.J y ≤ A)
    (hα : 0 < α) (hg : 0 < γ) (hg1 : γ ≤ 1) (ht : 1 ≤ t) (hh : γ⁻¹ ≤ h)
    (hB : 0 ≤ B) (hb : ∀ i : Fin t, ∀ x, |deriv (window h i) x| ≤ B)
    (hw : ∀ a : Fin n → Cell d t, Multiplier (mask h a) 1 (n * (d * B))) :
    (∑ a, sumBottom g (g.potential α γ) a * (mulSmooth ψ (hw a)).mass) ≤
      g.energy (g.potential α γ) ψ +
        (g.K * (d * (3 * B^2)) + α * kacBound d A) * sizeCost d t h γ := by
  have h1 := ((one_le_inv₀ hg).mpr hg1).trans hh
  have hsum := mask_sq (d := d) (n := n) ht h1
  have hi := Finset.sum_le_sum (s := Finset.univ) (fun a _ =>
    piece_energy hψ hφ hA hα hg hg1 ht hh (hw a))
  obtain ⟨_,_,hv⟩ := finiteRange_potential g α hg
  obtain ⟨_,hm⟩ := g.finite_potential α hg
  have hint := pairIntegrable_of_finiteRange hv hm.measurable ψ
    (fun σ => (hψ.2.1 σ).mono fun _ hx h => (hx h).1)
  rw [Finset.sum_add_distrib, sum_energy g _ hw hsum ψ hint,
    ← Finset.mul_sum, sum_mass hw hsum ψ, hψ.1] at hi
  linarith [mul_le_mul_of_nonneg_left (grid_kinetic hψ ht hg hg1 hh hB hb) g.kinetic_pos.le]

end QuantumVDW.GridCut
