module

public import Mathlib
public import QuantumVDW.Sphere

/-!
# The finite open cover of the sphere by the divisions into two groups

version 0.10 -- 20261226. Section 7.8 of the paper.
-/

@[expose] public section

open Finset Filter Topology

namespace QuantumVDW.Sphere

variable {d N : ℕ}

lemma continuous_radius : Continuous (radius : Position d N → ℝ) := by
  unfold radius
  exact Real.continuous_sqrt.comp
    (continuous_finsetSum _ fun i _ => (continuous_eucl.comp (continuous_apply i)).pow 2)

lemma continuous_eucl_sub (i j : Fin N) :
    Continuous fun x : Position d N => eucl (x i - x j) :=
  continuous_eucl.comp ((continuous_apply i).sub (continuous_apply j))

lemma eucl_smul (t : ℝ) (y : Pt d) : eucl (t • y) = |t| * eucl y := by
  rw [eucl_eq_norm, eucl_eq_norm, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

lemma radius_smul {t : ℝ} (ht : 0 ≤ t) (x : Position d N) : radius (t • x) = t * radius x := by
  unfold radius
  simp only [Pi.smul_apply, eucl_smul, mul_pow, sq_abs]
  rw [← mul_sum, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]

lemma eucl_le_radius (x : Position d N) (i : Fin N) : eucl (x i) ≤ radius x :=
  Real.le_sqrt_of_sq_le
    (single_le_sum (f := fun i => eucl (x i) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i))

lemma norm_le_radius (x : Position d N) : ‖x‖ ≤ radius x :=
  (pi_norm_le_iff_of_nonneg (radius_nonneg x)).2 fun i =>
    (norm_le_eucl (x i)).trans (eucl_le_radius x i)

lemma radius_pos {x : Position d N} (hx : x ≠ 0) : 0 < radius x :=
  (norm_pos_iff.2 hx).trans_le (norm_le_radius x)

lemma radius_comp_perm (x : Position d N) (π : Equiv.Perm (Fin N)) :
    radius (x ∘ π) = radius x := by
  unfold radius
  congr 1
  exact Equiv.sum_comp π fun i => eucl (x i) ^ 2

/-- The unit sphere of the space of configurations with center of mass zero. -/
def unitSphere (d N : ℕ) : Set (Position d N) :=
  {x | ∑ i, x i = 0 ∧ ∑ i, eucl (x i) ^ 2 = 1}

/-- The set `U_A` of the paper: the group `A` is farther than `N⁻²` from the other particles. -/
def divided (d : ℕ) (A : Finset (Fin N)) : Set (Position d N) :=
  {x | ∀ i ∈ A, ∀ j ∉ A, (N : ℝ)⁻¹ ^ 2 < eucl (x i - x j)}

/-- The cone over `U_A`. -/
def cone (d : ℕ) (A : Finset (Fin N)) : Set (Position d N) :=
  {x | ∀ i ∈ A, ∀ j ∉ A, radius x * (N : ℝ)⁻¹ ^ 2 < eucl (x i - x j)}

/-- The divisions into two groups that are not empty, given by the first group. -/
def divisions (N : ℕ) : Finset (Finset (Fin N)) :=
  univ.filter fun A => A.Nonempty ∧ A ≠ univ

lemma mem_divisions {A : Finset (Fin N)} : A ∈ divisions N ↔ A.Nonempty ∧ A ≠ univ := by
  simp [divisions]

theorem isOpen_divided (A : Finset (Fin N)) : IsOpen (divided d A) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  change ∀ᶠ y in 𝓝 x, ∀ i ∈ A, ∀ j ∉ A, (N : ℝ)⁻¹ ^ 2 < eucl (y i - y j)
  refine eventually_all.2 fun i => eventually_imp_distrib_left.2 fun hi =>
    eventually_all.2 fun j => eventually_imp_distrib_left.2 fun hj => ?_
  exact (isOpen_lt continuous_const (continuous_eucl_sub i j)).mem_nhds (hx i hi j hj)

theorem isOpen_cone (A : Finset (Fin N)) : IsOpen (cone d A) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  change ∀ᶠ y in 𝓝 x, ∀ i ∈ A, ∀ j ∉ A, radius y * (N : ℝ)⁻¹ ^ 2 < eucl (y i - y j)
  refine eventually_all.2 fun i => eventually_imp_distrib_left.2 fun hi =>
    eventually_all.2 fun j => eventually_imp_distrib_left.2 fun hj => ?_
  exact (isOpen_lt (continuous_radius.mul continuous_const) (continuous_eucl_sub i j)).mem_nhds
    (hx i hi j hj)

theorem isCompact_unitSphere : IsCompact (unitSphere d N) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have h1 : Continuous fun x : Position d N => ∑ i, x i :=
      continuous_finsetSum _ fun i _ => continuous_apply i
    have h2 : Continuous fun x : Position d N => ∑ i, eucl (x i) ^ 2 :=
      continuous_finsetSum _ fun i _ => (continuous_eucl.comp (continuous_apply i)).pow 2
    exact (isClosed_eq h1 continuous_const).inter (isClosed_eq h2 continuous_const)
  · refine (Metric.isBounded_closedBall (x := (0 : Position d N)) (r := 1)).subset fun x hx => ?_
    rw [mem_closedBall_zero_iff]
    refine (norm_le_radius x).trans ?_
    rw [radius, hx.2, Real.sqrt_one]

/-- The finitely many open sets `U_A` cover the unit sphere. -/
theorem unitSphere_subset_iUnion (hN : 2 ≤ N) :
    unitSphere d N ⊆ ⋃ A ∈ divisions N, divided d A := by
  intro x hx
  obtain ⟨A, h1, h2, h3⟩ := exists_division hN hx.1 hx.2
  exact Set.mem_biUnion (mem_divisions.2 ⟨h1, h2⟩) h3

/-- The open cones cover all configurations with center of mass zero except the origin. -/
theorem exists_mem_cone {x : Position d N} (hsum : ∑ i, x i = 0) (hx : x ≠ 0) :
    ∃ A ∈ divisions N, x ∈ cone d A := by
  obtain ⟨A, h1, h2, h3⟩ := exists_division_scaled hsum (radius_pos hx)
  exact ⟨A, mem_divisions.2 ⟨h1, h2⟩, h3⟩

theorem mem_cone_iff_of_mem_unitSphere {x : Position d N} (hx : x ∈ unitSphere d N)
    (A : Finset (Fin N)) : x ∈ cone d A ↔ x ∈ divided d A := by
  have hr : radius x = 1 := by rw [radius, hx.2, Real.sqrt_one]
  simp [cone, divided, hr]

theorem smul_mem_cone_iff {t : ℝ} (ht : 0 < t) {x : Position d N} {A : Finset (Fin N)} :
    t • x ∈ cone d A ↔ x ∈ cone d A := by
  refine forall_congr' fun i => imp_congr_right fun _ => forall_congr' fun j =>
    imp_congr_right fun _ => ?_
  rw [radius_smul ht.le, Pi.smul_apply, Pi.smul_apply, ← smul_sub, eucl_smul, abs_of_pos ht,
    mul_assoc, mul_lt_mul_iff_right₀ ht]

theorem cone_compl (A : Finset (Fin N)) : cone d Aᶜ = cone d A := by
  ext x
  constructor
  · intro h i hi j hj
    rw [eucl_sub_comm]
    exact h j (by simpa using hj) i (by simpa using hi)
  · intro h i hi j hj
    rw [eucl_sub_comm]
    exact h j (by simpa using hj) i (by simpa using hi)

/-- The cones are permuted by the permutations of the particles. -/
theorem comp_perm_mem_cone_iff (x : Position d N) (π : Equiv.Perm (Fin N)) (A : Finset (Fin N)) :
    x ∘ π ∈ cone d A ↔ x ∈ cone d (A.map π.toEmbedding) := by
  constructor
  · intro h i hi j hj
    have h1 := h (π.symm i) (by simpa [mem_map_equiv] using hi) (π.symm j)
      (by simpa [mem_map_equiv] using hj)
    simpa [radius_comp_perm] using h1
  · intro h i hi j hj
    have h1 := h (π i) (by simpa [mem_map_equiv] using hi) (π j)
      (by simpa [mem_map_equiv] using hj)
    simpa [radius_comp_perm] using h1

/-- Outside of a large ball the two groups of a cone are farther apart than the range `R`. -/
theorem range_lt_of_mem_cone {x : Position d N} {A : Finset (Fin N)} (hx : x ∈ cone d A) {R : ℝ}
    (hR : R * (N : ℝ) ^ 2 ≤ radius x) {i j : Fin N} (hi : i ∈ A) (hj : j ∉ A) :
    R < eucl (x i - x j) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast i.pos
  refine lt_of_le_of_lt ?_ (hx i hi j hj)
  calc R = R * (N : ℝ) ^ 2 * (N : ℝ)⁻¹ ^ 2 := by field_simp
    _ ≤ radius x * (N : ℝ)⁻¹ ^ 2 := mul_le_mul_of_nonneg_right hR (by positivity)

/-- For a force of range `R` there is no interaction between the two groups on the cone outside
of the ball of radius `R N²`. -/
theorem interaction_eq_of_mem_cone {v : Pt d → ℝ} {R : ℝ} (hv : ∀ y, R ≤ eucl y → v y = 0)
    {x : Position d N} {A : Finset (Fin N)} (hx : x ∈ cone d A)
    (hR : R * (N : ℝ) ^ 2 ≤ radius x) :
    interaction v x = ∑ i, ∑ j, if i < j ∧ (i ∈ A ↔ j ∈ A) then v (x i - x j) else 0 := by
  unfold interaction
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
    · simp [hij, hi, hj]
    · simp [hij, hi, hj, hv _ (range_lt_of_mem_cone hx hR hi hj).le]
    · have h1 := range_lt_of_mem_cone hx hR hj hi
      rw [eucl_sub_comm] at h1
      simp [hij, hi, hj, hv _ h1.le]
    · simp [hij, hi, hj]
  · simp [hij]

/-! ### Concrete tests -/

/-- Two particles on a line at `±1/2`: the scaled bound applies to them. -/
example : ∃ A : Finset (Fin 2), A.Nonempty ∧ A ≠ univ ∧ ∀ i ∈ A, ∀ j ∉ A,
    radius (d := 1) ![![1 / 2], ![-1 / 2]] * ((2 : ℕ) : ℝ)⁻¹ ^ 2 <
      eucl ((![![1 / 2], ![-1 / 2]] : Position 1 2) i - (![![1 / 2], ![-1 / 2]] : Position 1 2) j) := by
  refine exists_division_scaled ?_ (radius_pos fun h => ?_)
  · ext a; simp [Fin.sum_univ_two]; norm_num
  · have := congrFun (congrFun h 0) 0
    simp at this

/-- For one particle the unit sphere is empty, so `2 ≤ N` is no real restriction. -/
example : unitSphere d 1 = ∅ := by
  ext x
  simp only [unitSphere, Fin.sum_univ_one, Set.mem_empty_iff_false, iff_false]
  rintro ⟨h1, h2⟩
  simp [h1, eucl] at h2

end QuantumVDW.Sphere
