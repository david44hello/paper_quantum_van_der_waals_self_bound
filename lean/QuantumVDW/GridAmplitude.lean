module

public import QuantumVDW.ProductRule
public import QuantumVDW.WindowCost
public import QuantumVDW.GridPairs

/-! # Spatial partition indexed by all assignments of particles to cells -/

@[expose] public section

open Set Filter MeasureTheory Topology
open scoped ContDiff
noncomputable section

namespace QuantumVDW.GridCut
open Truncate Slice

variable {d n t : ℕ} {h γ B : ℝ} {g : Gas d}

abbrev boxWeight (h : ℝ) (z : Cell d t) (x : Pt d) := amplitude (window h) z x

abbrev mask (h : ℝ) (a : Fin n → Cell d t) (x : Position d n) := amplitude (boxWeight h) a x

lemma boxWeight_sq (ht : 1 ≤ t) (hh : 1 ≤ h) (x : Pt d) :
    ∑ z : Cell d t, boxWeight h z x ^ 2 = 1 :=
  amplitude_sq (window_sum ht hh) x

lemma mask_sq (ht : 1 ≤ t) (hh : 1 ≤ h) (x : Position d n) :
    ∑ a : Fin n → Cell d t, mask h a x ^ 2 = 1 :=
  amplitude_sq (boxWeight_sq ht hh) x

lemma boxWeight_smooth (h : ℝ) (z : Cell d t) : ContDiff ℝ ∞ (boxWeight h z) :=
  smooth_amplitude (window_smooth h) z

lemma mask_smooth (h : ℝ) (a : Fin n → Cell d t) : ContDiff ℝ ∞ (mask h a) :=
  smooth_amplitude (boxWeight_smooth h) a

lemma mask_multiplier (ht : 1 ≤ t) (hh : 1 ≤ h) (hB : 0 ≤ B)
    (hb : ∀ i : Fin t, ∀ x, |deriv (window h i) x| ≤ B)
    (a : Fin n → Cell d t) : Multiplier (mask h a) 1 (n * (d * B)) := by
  refine ⟨mask_smooth h a,fun x => ?_,fun x => ?_⟩
  · have hle := Finset.single_le_sum (f := fun z => mask h z x ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
    rw [mask_sq ht hh] at hle
    exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  · have h1 : ∀ i : Fin t, ∀ x, ‖fderiv ℝ (window h i) x‖ ≤ B := by
      intro i x
      rw [← norm_deriv_eq_norm_fderiv,Real.norm_eq_abs]
      exact hb i x
    have h2 : ∀ z : Cell d t, ∀ y : Pt d, ‖fderiv ℝ (boxWeight h z) y‖ ≤ d*B := by
      intro z y
      simpa only [Fintype.card_fin,boxWeight] using
        amplitude_norm_le (window_smooth h) (window_sum ht hh) hB h1 z y
    simpa only [Fintype.card_fin,mask] using
      amplitude_norm_le (boxWeight_smooth h) (boxWeight_sq ht hh) (by positivity : 0 ≤ (d:ℝ)*B) h2 a x

theorem mask_fits {x : Position d n} (hc : ∀ i, x i ∈ cube d (t*h))
    {a : Fin n → Cell d t} (hn : mask h a x ≠ 0) : ∀ i, Fits h (a i) (x i) := by
  intro i j
  unfold mask amplitude at hn
  have h1 : boxWeight h (a i) (x i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp hn i (Finset.mem_univ _)
  unfold boxWeight amplitude at h1
  exact window_fits (a i j) (hc i j (mem_univ _))
    (Finset.prod_ne_zero_iff.mp h1 j (Finset.mem_univ _))

lemma mask_perm (a : Fin n → Cell d t) (x : Position d n) (π : Equiv.Perm (Fin n))
    (he : a ∘ π = a) : mask h a (x ∘ π) = mask h a x := by
  unfold mask amplitude
  calc
    _ = ∏ i, boxWeight h (a (π i)) (x (π i)) :=
      Finset.prod_congr rfl fun i _ => by rw [← show a (π i) = a i from congrFun he i]; rfl
    _ = _ := Equiv.prod_comp π (fun i => boxWeight h (a i) (x i))

theorem grouped_mask {D : Set (Pt d)} {ψ : Sector g n} (hψ : g.normalized D ψ)
    {a : Fin n → Cell d t} {C : ℝ} (hw : Multiplier (mask h a) 1 C) :
    grouped g (mulSmooth ψ hw) a := by
  constructor
  · intro σ
    filter_upwards [hψ.2.1 σ] with x hx hne
    exact (hx (right_ne_zero_of_mul hne)).1
  · intro π he σ
    filter_upwards [hψ.2.2 π σ] with x hx
    simp only [mulSmooth, mask_perm a x π he, hx]
    ring

theorem mask_derivatives (ht : 1 ≤ t) (hh : 1 ≤ h) (x : Position d n)
    (i : Fin n) (j : Fin d) :
    ∑ a : Fin n → Cell d t, (fderiv ℝ (mask h a) x (dir i j))^2 =
      ∑ k : Fin t, deriv (window h k) (x i j) ^ 2 := by
  exact (sum_sq_partial (boxWeight_smooth h) (boxWeight_sq ht hh) x i (Pi.single j 1)).trans
    (sum_sq_partial (window_smooth h) (window_sum ht hh) (x i) j 1)

theorem mask_cost_bound (ht : 1 ≤ t) (hg : 0 < γ) (hg1 : γ ≤ 1) (hh : γ⁻¹ ≤ h)
    (hb : ∀ i : Fin t, ∀ x, |deriv (window h i) x| ≤ B)
    {x : Position d n} (hx : separated x) (hc : ∀ i, x i ∈ cube d (t*h)) :
    ∑ i, ∑ j, ∑ a : Fin n → Cell d t, (fderiv ℝ (mask h a) x (dir i j))^2 ≤
      d * stripBound d * t^d * (h^(d-1) / γ) * (d * (3 * B^2)) := by
  have h1 := ((one_le_inv₀ hg).mpr hg1).trans hh
  have aux (i : Fin n) : (∑ j, ∑ a : Fin n → Cell d t, (fderiv ℝ (mask h a) x (dir i j))^2)
      ≤ if i ∈ boundary t h γ x then d * (3 * B^2) else 0 := by
    simp_rw [mask_derivatives ht h1]
    split_ifs with hi
    · simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => window_cost_bound hb h1 (x i j))
    · apply le_of_eq
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
      by_cases he : deriv (window h k) (x i j) = 0
      · simp [he]
      obtain ⟨k',-,hlo,hup⟩ := active_window he
      have : 1 ≤ 2/γ := (le_div_iff₀ hg).mpr (by linarith)
      exact (hi (mem_boundary j k' (by rw [abs_of_nonneg hlo]; exact hup.trans this))).elim
  refine (Finset.sum_le_sum (fun i _ => aux i)).trans ?_
  rw [Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_boundary hx ht hc hg hg1 hh) (by positivity)

end QuantumVDW.GridCut
