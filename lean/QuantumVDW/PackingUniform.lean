module

public import QuantumVDW.PackingStability
public import QuantumVDW.Examples

/-!
# Stability uniformly in the range of the attraction, and mixtures in a cube
version 0.10

The constant of the stability bound for `φ - α γ^d J(γ ·)` does not depend on `γ ∈ (0, 1]`. The mean particle number and the
mean energy of a mixture in the cube are bounded by the packing number. So the ground state pressure of the cubes lies
between `0` and a constant that does not depend on the cube.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace QuantumVDW.Packing

variable {d n : ℕ}

/-! ## The scaled attraction -/

lemma interaction_sub_mul (u w : Pt d → ℝ) (c : ℝ) (x : Position d n) :
    interaction (fun y => u y - c * w y) x = interaction u x - c * interaction w x := by
  simp only [interaction, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

/-- `γ^d J(γ ·)` has the bound `γ^d A` and the range `d / γ + 1`. -/
lemma finiteRange_kac {J : Pt d → ℝ} (hJ : IsLongForce J) {A : ℝ} (hA : ∀ x, J x ≤ A) {γ : ℝ} (hγ : 0 < γ) :
    FiniteRange (fun x => γ ^ d * J (γ • x)) (γ ^ d * A) (d / γ + 1) := by
  refine ⟨fun x _ => ?_, fun x hx => ?_⟩
  · rw [abs_of_nonneg (mul_nonneg (by positivity) (hJ.nonneg _))]
    exact mul_le_mul_of_nonneg_left (hA _) (by positivity)
  · have h2 : J (γ • x) = 0 := by
      refine hJ.support _ fun hmem => ?_
      have h3 : ‖x‖ ≤ 1 / γ := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
        have hk := hmem k (mem_univ k)
        simp only [Pi.smul_apply, smul_eq_mul, mem_Icc] at hk
        rw [Real.norm_eq_abs, le_div_iff₀ hγ, mul_comm, ← abs_of_pos hγ, ← abs_mul]
        exact abs_le.2 hk
      have h4 : eucl x ≤ d / γ := by
        refine (eucl_le x).trans ?_
        rw [div_eq_mul_one_div]
        gcongr
      linarith
    simp only [h2, mul_zero]

/-- The constant for the attraction, for all `γ ∈ (0, 1]`. -/
noncomputable def kacBound (d : ℕ) (A : ℝ) : ℝ := (2 * ((d:ℝ) + 1) ^ 2 + 2) ^ d * A

lemma siteBound_kac_le {A : ℝ} (hA : 0 ≤ A) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    siteBound d (γ ^ d * A) (d / γ + 1) ≤ kacBound d A := by
  have h1 : (0:ℝ) ≤ d / γ + 1 := by positivity
  rw [siteBound, max_eq_left h1, max_eq_left (by positivity : (0:ℝ) ≤ γ ^ d * A), cellCount, kacBound, ← mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ d) hA
  have h2 : (((d:ℝ) + 1) * (2 * (d / γ + 1)) + 2) * γ = 2 * ((d:ℝ) + 1) * (d + γ) + 2 * γ := by
    field_simp
  rw [h2]
  have h3 : (0:ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith

/-- The scaled attraction of a separated configuration is at most a constant times the particle number, and the constant
does not depend on `γ ∈ (0, 1]`. -/
theorem kac_interaction_le {J : Pt d → ℝ} (hJ : IsLongForce J) {A : ℝ} (hA : ∀ x, J x ≤ A) {γ : ℝ} (hγ : 0 < γ)
    (hγ1 : γ ≤ 1) {x : Position d n} (hx : separated x) :
    |interaction (fun y => γ ^ d * J (γ • y)) x| ≤ kacBound d A * n :=
  (abs_interaction_le (finiteRange_kac hJ hA hγ) hx).trans
    (mul_le_mul_of_nonneg_right (siteBound_kac_le ((hJ.nonneg 0).trans (hA 0)) hγ hγ1) (Nat.cast_nonneg n))

/-- One constant for all `α`, all `γ ∈ (0, 1]` and all particle numbers. -/
theorem uniform_interaction_bound (g : Gas d) : ∃ C, 0 ≤ C ∧ ∀ α γ : ℝ, 0 < γ → γ ≤ 1 →
    ∀ (n : ℕ) (x : Position d n), separated x → |interaction (g.potential α γ) x| ≤ C * (1 + |α|) * n := by
  obtain ⟨B, hB⟩ := finiteRange_short g
  obtain ⟨A, hA⟩ := g.long.bounded
  have hA0 : 0 ≤ A := (g.long.nonneg 0).trans (hA 0)
  have hS := siteBound_nonneg d B g.r
  have hK : 0 ≤ kacBound d A := by rw [kacBound]; positivity
  refine ⟨siteBound d B g.r + kacBound d A, by positivity, fun α γ hγ hγ1 n x hx => ?_⟩
  have e : g.potential α γ = fun y => g.φ y - α * (γ ^ d * g.J (γ • y)) := by
    ext y; rw [Gas.potential, mul_assoc]
  rw [e, interaction_sub_mul]
  have h1 := abs_interaction_le hB hx
  have h2 := kac_interaction_le g.long hA hγ hγ1 hx
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hα := abs_nonneg α
  calc |interaction g.φ x - α * interaction (fun y => γ ^ d * g.J (γ • y)) x|
      ≤ |interaction g.φ x| + |α| * |interaction (fun y => γ ^ d * g.J (γ • y)) x| := by
        rw [← abs_mul]; exact abs_sub _ _
    _ ≤ siteBound d B g.r * n + |α| * (kacBound d A * n) := by gcongr
    _ ≤ (siteBound d B g.r + kacBound d A) * (1 + |α|) * n := by
        have h3 := mul_nonneg (mul_nonneg hS hα) hn
        have h4 := mul_nonneg hK hn
        nlinarith

/-- Stability of the gas with a constant that does not depend on `γ ∈ (0, 1]`. -/
theorem uniform_stability (g : Gas d) : ∃ C, 0 ≤ C ∧ ∀ α γ : ℝ, 0 < γ → γ ≤ 1 →
    ∀ (n : ℕ) (D : Set (Pt d)) (ψ : Sector g n), g.normalized D ψ →
      |ψ.pair (g.potential α γ)| ≤ C * (1 + |α|) * n ∧
      -(C * (1 + |α|)) * n ≤ g.energy (g.potential α γ) ψ := by
  obtain ⟨C, hC, h⟩ := uniform_interaction_bound g
  refine ⟨C, hC, fun α γ hγ hγ1 n D ψ hψ => ?_⟩
  have h1 := abs_pair_le_of_interaction (h α γ hγ hγ1 n) ψ fun σ => by
    filter_upwards [hψ.2.1 σ] with x hx h0 using (hx h0).1
  rw [hψ.1, mul_one] at h1
  refine ⟨h1, ?_⟩
  have h2 := (abs_le.1 h1).1
  have h3 := mul_nonneg g.kinetic_pos.le (kinetic_nonneg ψ)
  rw [Gas.energy]; linarith

/-! ## Mixtures in a cube -/

section Mixtures

variable {g : Gas d} {L : ℝ}

/-- A bound for every state of the mixture is a bound for the mean. -/
lemma mixture_mean_le (mix : Mixture g L) (F : ∀ k : Fin (mix.cutoff + 1), Sector g k.val → ℝ) {M : ℝ}
    (hF : ∀ k, ∀ ψ ∈ mix.family k, F k ψ ≤ M) : ∑ k, ∑ ψ ∈ mix.family k, mix.weight k ψ * F k ψ ≤ M := by
  calc ∑ k, ∑ ψ ∈ mix.family k, mix.weight k ψ * F k ψ ≤ ∑ k, ∑ ψ ∈ mix.family k, mix.weight k ψ * M :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun ψ hψ =>
          mul_le_mul_of_nonneg_left (hF k ψ hψ) (mix.nonneg k ψ hψ)
    _ = (∑ k, ∑ ψ ∈ mix.family k, mix.weight k ψ) * M := by simp only [Finset.sum_mul]
    _ = M := by rw [mix.trace, one_mul]

/-- The mean particle number is at most the packing number. -/
theorem mixture_number_le (mix : Mixture g L) :
    ∑ k, ∑ ψ ∈ mix.family k, mix.weight k ψ * (k.val : ℝ) ≤ packingCount d L :=
  mixture_mean_le mix (fun k _ => (k.val : ℝ)) fun k ψ hψ => by
    exact_mod_cast particles_le_packingCount (mix.vectors k ψ hψ)

/-- The payoff without the entropy is at most a constant times the packing number. The entropy is left as it is. -/
theorem payoff_le {v : Pt d → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ (n : ℕ) (ψ : Sector g n), g.normalized (cube d L) ψ → -C * n ≤ g.energy v ψ) (mix : Mixture g L) (μ : ℝ) :
    mix.payoff v μ ≤ (|μ| + C) * packingCount d L +
      g.T * ∑ k, ∑ ψ ∈ mix.family k, Real.negMulLog (mix.weight k ψ) := by
  rw [Mixture.payoff]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  refine add_le_add ?_ le_rfl
  refine mixture_mean_le mix (fun k ψ => μ * (k.val : ℝ) - g.energy v ψ) fun k ψ hψ => ?_
  have h1 := hv k.val ψ (mix.vectors k ψ hψ)
  have h2 : (k.val : ℝ) ≤ packingCount d L := by exact_mod_cast particles_le_packingCount (mix.vectors k ψ hψ)
  have h3 : (0:ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg _
  calc μ * (k.val : ℝ) - g.energy v ψ ≤ (|μ| + C) * (k.val : ℝ) := by nlinarith [le_abs_self μ]
    _ ≤ (|μ| + C) * packingCount d L := by gcongr

/-- The states of the vacuum mixture: the vacuum in the sector of no particles, nothing in the others. -/
noncomputable def vacuumFamily (g : Gas d) : ∀ k : ℕ, Finset (Sector g k)
  | 0 => {vacuum g}
  | _ + 1 => ∅

/-- The vacuum as a mixture. -/
noncomputable def vacuumMixture (g : Gas d) (L : ℝ) : Mixture g L where
  cutoff := 0
  family := fun k => vacuumFamily g k.val
  weight := fun _ _ => 1
  nonneg := fun _ _ _ => zero_le_one
  trace := by simp [vacuumFamily]
  vectors := by
    rintro ⟨k, hk⟩ ψ hψ
    obtain rfl : k = 0 := by omega
    obtain rfl : ψ = vacuum g := by simpa [vacuumFamily] using hψ
    exact vacuum_unit g _
  orthogonal := by
    rintro ⟨k, hk⟩ ψ hψ χ hχ hne
    obtain rfl : k = 0 := by omega
    obtain rfl : ψ = vacuum g := by simpa [vacuumFamily] using hψ
    obtain rfl : χ = vacuum g := by simpa [vacuumFamily] using hχ
    exact absurd rfl hne

lemma vacuumMixture_payoff (g : Gas d) (L : ℝ) (v : Pt d → ℝ) (μ : ℝ) : (vacuumMixture g L).payoff v μ = 0 := by
  rw [Mixture.payoff]
  refine Finset.sum_eq_zero ?_
  rintro ⟨k, hk⟩ -
  obtain rfl : k = 0 := by have : k < 0 + 1 := hk; omega
  refine Finset.sum_eq_zero fun ψ hψ => ?_
  obtain rfl : ψ = vacuum g := by simpa [vacuumMixture, vacuumFamily] using hψ
  simp [vacuumMixture, vacuum_energy]

/-- In the ground state the payoffs of all mixtures in one cube have a common bound. -/
theorem ground_payoff_le (hT : g.T = 0) {v : Pt d → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ (n : ℕ) (ψ : Sector g n), g.normalized (cube d L) ψ → -C * n ≤ g.energy v ψ) (mix : Mixture g L) (μ : ℝ) :
    mix.payoff v μ ≤ (|μ| + C) * packingCount d L := by
  simpa [hT] using payoff_le hC hv mix μ

/-- The ground state pressure of the cubes lies between `0` and a constant that does not depend on `L ≥ 1`. -/
theorem ground_boxPressure_bounds (hT : g.T = 0) {v : Pt d → ℝ} {C : ℝ} (hC : 0 ≤ C) (hL : 1 ≤ L)
    (hv : ∀ (n : ℕ) (ψ : Sector g n), g.normalized (cube d L) ψ → -C * n ≤ g.energy v ψ) (μ : ℝ) :
    0 ≤ g.boxPressure v μ L ∧ g.boxPressure v μ L ≤ (|μ| + C) * ((d:ℝ) + 3) ^ d := by
  have hL0 : 0 < L := by linarith
  have hb : ∀ y ∈ Set.range fun mix : Mixture g L => mix.payoff v μ, y ≤ (|μ| + C) * packingCount d L := by
    rintro _ ⟨mix, rfl⟩; exact ground_payoff_le hT hC hv mix μ
  have hz : (0:ℝ) ∈ Set.range fun mix : Mixture g L => mix.payoff v μ :=
    ⟨vacuumMixture g L, vacuumMixture_payoff g L v μ⟩
  rw [Gas.boxPressure]
  refine ⟨div_nonneg (le_csSup ⟨_, hb⟩ hz) (by positivity), ?_⟩
  rw [div_le_iff₀ (by positivity), mul_assoc]
  exact (csSup_le ⟨0, hz⟩ hb).trans (mul_le_mul_of_nonneg_left (packingCount_le hL) (by positivity))

/-- The same for the full potential, with one constant for all `α`, `μ`, all `γ ∈ (0, 1]` and all cubes with `L ≥ 1`. -/
theorem uniform_ground_boxPressure_bounds (g : Gas d) (hT : g.T = 0) : ∃ C, 0 ≤ C ∧ ∀ α γ μ L : ℝ, 0 < γ → γ ≤ 1 → 1 ≤ L →
    0 ≤ g.boxPressure (g.potential α γ) μ L ∧ g.boxPressure (g.potential α γ) μ L ≤ C * (1 + |α| + |μ|) := by
  obtain ⟨C, hC, h⟩ := uniform_stability g
  refine ⟨(1 + C) * ((d:ℝ) + 3) ^ d, by positivity, fun α γ μ L hγ hγ1 hL => ?_⟩
  have h1 := ground_boxPressure_bounds (g := g) hT (by positivity : 0 ≤ C * (1 + |α|)) hL
    (fun n ψ hψ => (h α γ hγ hγ1 n _ ψ hψ).2) μ
  refine ⟨h1.1, h1.2.trans ?_⟩
  have h2 : |μ| + C * (1 + |α|) ≤ (1 + C) * (1 + |α| + |μ|) := by
    have := mul_nonneg hC (abs_nonneg μ)
    nlinarith [abs_nonneg α, abs_nonneg μ]
  calc (|μ| + C * (1 + |α|)) * ((d:ℝ) + 3) ^ d ≤ ((1 + C) * (1 + |α| + |μ|)) * ((d:ℝ) + 3) ^ d :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = (1 + C) * ((d:ℝ) + 3) ^ d * (1 + |α| + |μ|) := by ring

end Mixtures

end QuantumVDW.Packing
