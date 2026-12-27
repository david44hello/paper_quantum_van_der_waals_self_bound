module

public import QuantumVDW.GridEnergy

/-!
# Dilated windows for a per-particle localization estimate
## version 0.10 — 20261226. Assignments with a transition strip of width s cost at most a constant times N divided by s squared.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
namespace QuantumVDW.Wide
open GridCut Truncate Packing QuantumVDW.Localization

variable {d n t : ℕ} {g : Gas d} {s h B : ℝ}

def cut (s h : ℝ) (a : Fin n → Cell d t) (x : Position d n) := mask h a (s⁻¹ • x)

lemma squares (s : ℝ) (ht : 1 ≤ t) (hh : 1 ≤ h) (x : Position d n) :
    ∑ a : Fin n → Cell d t, cut s h a x ^ 2 = 1 := mask_sq ht hh _

lemma multiplier (hs : 0 < s) (ht : 1 ≤ t) (hh : 1 ≤ h) (hB : 0 ≤ B)
    (hb : ∀ i : Fin t, ∀ x, |deriv (window h i) x| ≤ B) (a : Fin n → Cell d t) :
    Multiplier (cut (d := d) s h a) 1 (s⁻¹ * (n * (d * B))) := by
  have hm := mask_multiplier ht hh hB hb a
  refine ⟨hm.smooth.comp (contDiff_const_smul s⁻¹),fun x => hm.bound _, fun x => ?_⟩
  have he : fderiv ℝ (cut s h a) x = s⁻¹ • fderiv ℝ (mask h a) (s⁻¹ • x) :=
    fderiv_comp_smul s⁻¹
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs)]
  exact mul_le_mul_of_nonneg_left (hm.slope _) (inv_pos.mpr hs).le

lemma grouped {D : Set (Pt d)} {ψ : Sector g n} (hp : g.normalized D ψ)
    {a : Fin n → Cell d t} {C : ℝ} (hw : Multiplier (cut s h a) 1 C) :
    Slice.grouped g (mulSmooth ψ hw) a := by
  refine ⟨fun σ => ?_,fun π he σ => ?_⟩
  · filter_upwards [hp.2.1 σ] with x hx h
    exact (hx (right_ne_zero_of_mul h)).1
  · filter_upwards [hp.2.2 π σ] with x hx
    have heq : cut s h a (x ∘ π) = cut s h a x := mask_perm a (s⁻¹ • x) π he
    simp only [mulSmooth,heq,hx]
    ring

lemma positions (hs : 0 < s) {x : Position d n} (hc : ∀ i, x i ∈ cube d (t*(s*h)))
    {a : Fin n → Cell d t} (he : cut s h a x ≠ 0) :
    ∀ i, Fits h (a i) ((s⁻¹ • x) i) := by
  refine mask_fits (fun i j _ => ?_) he
  obtain ⟨h1,h2⟩ := hc i j (mem_univ _)
  simp only [Pi.smul_apply,smul_eq_mul,mem_Ioo,inv_mul_eq_div]
  exact ⟨div_pos h1 hs, (div_lt_iff₀ hs).mpr (by linarith)⟩

lemma slope_square (ht : 1 ≤ t) (hh : 1 ≤ h)
    (hb : ∀ i : Fin t, ∀ x, |deriv (window h i) x| ≤ B)
    (s : ℝ) (x : Position d n) (i : Fin n) (j : Fin d) :
    ∑ a : Fin n → Cell d t, fderiv ℝ (cut s h a) x (dir i j) ^ 2 ≤ (s⁻¹)^2 * (3 * B^2) := by
  have he (a : Fin n → Cell d t) : fderiv ℝ (cut s h a) x =
      s⁻¹ • fderiv ℝ (mask h a) (s⁻¹ • x) := fderiv_comp_smul s⁻¹
  have hv (a : Fin n → Cell d t) : fderiv ℝ (cut s h a) x (dir i j) =
      s⁻¹ * fderiv ℝ (mask h a) (s⁻¹ • x) (dir i j) := by rw [he]; rfl
  simp only [hv,mul_pow,← Finset.mul_sum]
  rw [mask_derivatives ht hh]
  exact mul_le_mul_of_nonneg_left (window_cost_bound hb hh _) (sq_nonneg _)

theorem cost_per_particle (ht : 1 ≤ t) (hh : 1 ≤ h)
    (hb : ∀ i : Fin t, ∀ x, |deriv (window h i) x| ≤ B) (s : ℝ)
    {D : Set (Pt d)} {ψ : Sector g n} (hp : g.normalized D ψ)
    {C : ℝ} (hw : ∀ a : Fin n → Cell d t, Multiplier (cut s h a) 1 C) :
    cost (cut s h : (Fin n → Cell d t) → Position d n → ℝ) ψ ≤
      (d * (3 * B ^ 2) / s^2) * n := by
  let A := (s⁻¹)^2 * (3 * B^2)
  have h1 (σ) (i : Fin n) (j : Fin d) :
      (∫ x, (∑ a : Fin n → Cell d t, fderiv ℝ (cut s h a) x (dir i j)^2) *
        ‖ψ.val σ x‖^2) ≤ A * ∫ x, ‖ψ.val σ x‖^2 := by
    rw [← integral_const_mul]
    exact integral_mono (integrable_cost hw ψ σ _) ((integrable_norm_sq ψ σ).const_mul A)
      fun x => mul_le_mul_of_nonneg_right (slope_square ht hh hb s x i j) (sq_nonneg _)
  unfold cost
  refine (Finset.sum_le_sum (fun σ _ => Finset.sum_le_sum (fun i _ =>
    Finset.sum_le_sum fun j _ => h1 σ i j))).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.mul_sum,show (∑ σ, ∫ x, ‖ψ.val σ x‖^2) = 1 from hp.1]
  unfold A
  rw [inv_pow,div_eq_mul_inv]
  exact le_of_eq (by ring)

end QuantumVDW.Wide
