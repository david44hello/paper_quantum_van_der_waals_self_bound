module

public import Mathlib
public import QuantumVDW.Tensor.Copies

/-!
# Concrete waves
## version 0.10 — 20261226

A smooth function with compact support gives a normalized wave of one particle. So the product
theorems are applied here to waves that exist.
-/

@[expose] public section

open MeasureTheory Set Function Filter
open scoped ContDiff Topology ENNReal

noncomputable section

namespace QuantumVDW.Tensor

variable {d : ℕ}

/-- The usual derivative of a smooth function is its weak derivative. -/
theorem isWeak_smooth {N : ℕ} {F : Position d N → ℝ} (hF : ContDiff ℝ ∞ F) (w : Position d N)
    (hFc : HasCompactSupport F) :
    IsWeak (fun x => (F x : ℂ)) (fun x => ((fderiv ℝ F x w : ℝ) : ℂ)) w := by
  intro u hu hc
  have h1 : ∫ x, F x * fderiv ℝ u x w = -∫ x, fderiv ℝ F x w * u x := by
    refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_
      (fun x _ => hF.differentiable (by simp) x) (fun x _ => hu.differentiable (by simp) x)
    · exact ((continuous_dir hF w).mul hu.continuous).integrable_of_hasCompactSupport hc.mul_left
    · exact (hF.continuous.mul (continuous_dir hu w)).integrable_of_hasCompactSupport hFc.mul_right
    · exact (hF.continuous.mul hu.continuous).integrable_of_hasCompactSupport hFc.mul_right
  have h2 : (∫ x, ((fderiv ℝ F x w : ℝ) : ℂ) * (u x : ℂ)) =
      ((∫ x, fderiv ℝ F x w * u x : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp
  have h3 : (∫ x, (F x : ℂ) * ((fderiv ℝ u x w : ℝ) : ℂ)) =
      ((∫ x, F x * fderiv ℝ u x w : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp
  rw [h2, h3, h1]
  simp

/-- A smooth function of the position of one particle, the same for each spin. -/
def smoothWave (g : Gas d) (F : Position d 1 → ℝ) (hF : ContDiff ℝ ∞ F)
    (hFc : HasCompactSupport F) (c : ℝ) : Sector g 1 where
  val _ x := (c : ℂ) * (F x : ℂ)
  grad _ i a x := (c : ℂ) * ((fderiv ℝ F x (Pi.single i (Pi.single a 1)) : ℝ) : ℂ)
  square _ := ((hF.continuous.memLp_of_hasCompactSupport hFc).ofReal).const_mul _
  gradSquare _ _ _ := (((continuous_dir hF _).memLp_of_hasCompactSupport
    (compact_dir hFc _)).ofReal).const_mul _
  weak _ _ _ := (isWeak_smooth hF _ hFc).const_mul _

/-- Each nonempty open region carries a normalized wave of one particle. -/
theorem exists_one (g : Gas d) {D : Set (Pt d)} (hD : IsOpen D) (hne : D.Nonempty) :
    ∃ ψ : Sector g 1, g.normalized D ψ := by
  obtain ⟨y, hy⟩ := hne
  let D₁ : Set (Position d 1) := {x | x 0 ∈ D}
  have hD₁ : IsOpen D₁ := hD.preimage (continuous_apply (0 : Fin 1))
  obtain ⟨F, hs, hFc, hF, -, h1⟩ := exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (s := D₁)
    (x := fun _ => y) (hD₁.mem_nhds hy)
  let I : ℝ := ∫ x, F x ^ 2
  have hI : 0 < I := by
    refine (hF.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := fun _ => y)
      ?_ (fun x => sq_nonneg _) (by simp [h1])
    exact hFc.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have hm : (0 : ℝ) < (g.spin ^ 1 : ℕ) := by exact_mod_cast pow_pos g.spin_pos 1
  let c : ℝ := (Real.sqrt ((g.spin ^ 1 : ℕ) * I))⁻¹
  have hc : (g.spin ^ 1 : ℕ) * (c ^ 2 * I) = 1 := by
    have h2 := mul_pos hm hI
    have h3 : c ^ 2 = ((g.spin ^ 1 : ℕ) * I)⁻¹ := by
      simp only [c, inv_pow, Real.sq_sqrt h2.le]
    rw [h3, mul_left_comm]
    exact inv_mul_cancel₀ h2.ne'
  refine ⟨smoothWave g F hF hFc c, ?_, ?_, ?_⟩
  · simp only [Wave.mass, smoothWave, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      integral_const_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact hc
  · intro σ
    refine .of_forall fun x hx => ⟨fun i j hij => absurd (Subsingleton.elim i j) hij, fun i => ?_⟩
    have h2 : F x ≠ 0 := by
      intro h
      apply hx
      simp [smoothWave, h]
    have h3 : x 0 ∈ D := hs (subset_tsupport F h2)
    rwa [Subsingleton.elim i 0]
  · intro p σ
    have hp : p = 1 := Subsingleton.elim _ _
    subst hp
    refine .of_forall fun x => ?_
    rw [character_one, one_mul]
    rfl

/-- Two particles in two separated open regions, each with its own wave. -/
theorem two_particles (g : Gas d) {v : Pt d → ℝ} {R : ℝ} (hv : IsShortForce v R)
    {A B : Set (Pt d)} (hA : IsOpen A) (hB : IsOpen B) (hA' : A.Nonempty) (hB' : B.Nonempty)
    (hAB : ∀ x ∈ A, ∀ y ∈ B, R ≤ eucl (x - y)) :
    ∃ (ψ χ : Sector g 1) (ζ : Sector g 2), g.normalized A ψ ∧ g.normalized B χ ∧
      g.normalized (A ∪ B) ζ ∧ g.energy v ζ = g.energy v ψ + g.energy v χ := by
  obtain ⟨ψ, hψ⟩ := exists_one g hA hA'
  obtain ⟨χ, hχ⟩ := exists_one g hB hB'
  obtain ⟨ζ, h1, h2⟩ := exists_product hv hAB hψ hχ
  exact ⟨ψ, χ, ζ, hψ, hχ, h1, h2⟩

/-- Test with numbers: hard spheres in three dimensions with two spin values and the attractive
square well of strength `1` and range `1 / γ = 4`, bosons or fermions. Eight copies of a wave of
one particle in the unit cube give a wave of eight particles in the cube with side `2 (1 + 16)`,
and its energy is eight times the energy of one particle. -/
theorem eight_particles (s : Statistics) (T : ℝ) (hT : 0 ≤ T) :
    ∃ (ψ : Sector (hardSpheres s T hT) 1) (ζ : Sector (hardSpheres s T hT) 8),
      (hardSpheres s T hT).normalized (cube 3 1) ψ ∧
      (hardSpheres s T hT).normalized (cube 3 34) ζ ∧
      (hardSpheres s T hT).energy ((hardSpheres s T hT).potential 1 (1 / 4)) ζ =
        8 * (hardSpheres s T hT).energy ((hardSpheres s T hT).potential 1 (1 / 4)) ψ := by
  have hopen : IsOpen (cube 3 1) := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  obtain ⟨ψ, hψ⟩ := exists_one (hardSpheres s T hT) hopen
    ⟨fun _ => 1 / 2, fun _ _ => by norm_num⟩
  have hv := isShortForce_potential (hardSpheres s T hT) 1 (γ := 1 / 4) (by norm_num)
  have hR : max (hardSpheres s T hT).r (((3 : ℕ) + 1 : ℝ) / (1 / 4)) = 16 := by
    have : (hardSpheres s T hT).r = 1 := rfl
    rw [this]
    norm_num
  rw [hR] at hv
  obtain ⟨ζ, h1, h2⟩ := exists_cube_copies hv hψ 2
  refine ⟨ψ, ζ, hψ, ?_, ?_⟩
  · have h3 : ((2 : ℕ) : ℝ) * (1 + 16) = 34 := by norm_num
    rwa [h3] at h1
  · rw [h2]
    norm_num

end QuantumVDW.Tensor
