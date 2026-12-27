module

public import QuantumVDW.Results

/-! # The linear lower bound for clusters below a fixed fraction of the range volume -/

@[expose] public section

open MeasureTheory Filter Set Topology
noncomputable section

namespace QuantumVDW

variable {d n : ℕ} {g : Gas d} {α γ A : ℝ}

/-- Direct pair counting gives a bound useful when the number of particles
is small compared to the volume of the interaction range. -/
lemma interaction_small_lower (hφ : ∀ x, 1 ≤ eucl x → 0 ≤ g.φ x)
    (hA : ∀ x, g.J x ≤ A) (hα : 0 < α) (hγ : 0 < γ)
    {x : Position d n} (hx : separated x) :
    -(α * γ^d * A) * (n : ℝ)^2 ≤ interaction (g.potential α γ) x := by
  have hA0 := (g.long.nonneg 0).trans (hA 0)
  calc
    _ = ∑ _i : Fin n, ∑ _j : Fin n, -(α * γ^d * A) := by simp; ring
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      split_ifs with h
      · rw [Gas.potential]
        have hle := mul_le_mul_of_nonneg_left (hA (γ • (x i - x j))) (show 0 ≤ α * γ^d by positivity)
        linarith [hφ (x i - x j) (hx i j h.ne)]
      · exact neg_nonpos.mpr (by positivity)

lemma trial_small_lower (hφ : ∀ x, 1 ≤ eucl x → 0 ≤ g.φ x)
    (hA : ∀ x, g.J x ≤ A) (hα : 0 < α) (hγ : 0 < γ) {ψ : Sector g n}
    (hψ : g.normalized univ ψ) :
    -(α * γ^d * A) * (n : ℝ)^2 ≤ g.energy (g.potential α γ) ψ := by
  obtain ⟨_,hv⟩ := g.finite_potential α hγ
  let b := -(α * γ^d * A) * (n : ℝ)^2
  have hkin := mul_nonneg g.kinetic_pos.le (Packing.kinetic_nonneg ψ)
  calc
    _ = b * ψ.mass := by rw [hψ.1, mul_one]
    _ ≤ ψ.pair (g.potential α γ) := by
      rw [Wave.mass, Finset.mul_sum]
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [← integral_const_mul]
      refine integral_mono_ae ((Packing.integrable_norm_sq ψ σ).const_mul _)
        (Tensor.integrable_of_bounded hv.measurable hv.bounded hψ σ) ?_
      filter_upwards [hψ.2.1 σ] with x hx
      by_cases h0 : ψ.val σ x = 0
      · simp [h0]
      · exact mul_le_mul_of_nonneg_right
          (interaction_small_lower hφ hA hα hγ (hx h0).1) (sq_nonneg _)
    _ ≤ _ := by rw [Gas.energy]; linarith

theorem small_energy (hφ : ∀ x, 1 ≤ eucl x → 0 ≤ g.φ x)
    (hA : ∀ x, g.J x ≤ A) (hα : 0 < α) (hγ : 0 < γ) (n : ℕ) :
    -(α * γ^d * A) * (n : ℝ)^2 ≤ g.E α γ n := by
  obtain ⟨ψ,hψ⟩ := line_trial (strict_trials g) n
  refine le_csInf ⟨_,ψ,hψ,rfl⟩ ?_
  rintro _ ⟨χ,hχ,rfl⟩
  exact trial_small_lower hφ hA hα hγ hχ

/-- When z is near the strictly negative reference value, every cluster
with n γ^d sufficiently small misses a fixed positive energy per particle. -/
theorem small_cluster_surface {μ r : ℝ} (h : SelfBoundData g α μ r) :
    ∃ c : ℝ, 0 < c ∧ ∃ b : ℝ, 0 < b ∧ ∀ γ : ℝ, 0 < γ → ∀ z : ℝ, |z-μ| ≤ -μ/2 →
      ∀ n : ℕ, γ^d * n ≤ b →
        c * n ≤ g.E α γ n - z * n ∧ c * surfaceScale d γ n ≤ g.E α γ n - z * n := by
  obtain ⟨A,hA⟩ := g.long.bounded
  have hA0 := (g.long.nonneg 0).trans (hA 0)
  have hα := h.strength
  have hμ := h.negative
  have hc : 0 < -μ/4 := by linarith
  have hB : 0 < α * (A+1) := by positivity
  refine ⟨-μ/4,hc,(-μ/4)/(α*(A+1)),div_pos hc hB,?_⟩
  intro γ hγ z hz n hn
  have hlow := small_energy h.repulsive (A := A+1) (fun x => (hA x).trans (by linarith)) hα hγ n
  rw [le_div_iff₀ hB] at hn
  have h1 := mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have h2 := mul_le_mul_of_nonneg_right (abs_le.mp hz).2 (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have h3 : -μ/4 * n ≤ g.E α γ n - z * n := by linarith
  exact ⟨h3, (mul_le_mul_of_nonneg_left (min_le_left _ _) hc.le).trans h3⟩

end QuantumVDW
