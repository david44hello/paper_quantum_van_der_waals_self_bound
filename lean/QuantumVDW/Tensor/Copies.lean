module

public import Mathlib
public import QuantumVDW.Examples
public import QuantumVDW.Tensor

/-!
# Gradient supports, translated copies, families of regions, cubes
## version 0.10 — 20261226
-/

@[expose] public section

open MeasureTheory Set Function Filter
open scoped ContDiff Topology ENNReal

noncomputable section

namespace QuantumVDW.Tensor

variable {d n m : ℕ} {g : Gas d} {A B D D' : Set (Pt d)} {ψ : Sector g n} {χ : Sector g m}
  {v : Pt d → ℝ} {R : ℝ}

/-! ### The forces of the paper satisfy the assumption of `exists_product` -/

theorem isShortForce_potential (g : Gas d) (α : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    IsShortForce (g.potential α γ) (max g.r ((d + 1) / γ)) where
  one_le := g.short.one_le.trans (le_max_left _ _)
  even x := by rw [Gas.potential, Gas.potential, g.short.even, smul_neg, g.long.even]
  measurable := g.short.measurable.sub
    ((g.long.measurable.comp (measurable_const_smul γ)).const_mul (α * γ ^ d))
  bounded := by
    obtain ⟨C1, h1⟩ := g.short.bounded
    obtain ⟨C2, h2⟩ := g.long.bounded
    refine ⟨C1 + |α * γ ^ d| * C2, fun x hx => (abs_sub _ _).trans (add_le_add (h1 x hx) ?_)⟩
    rw [abs_mul, abs_of_nonneg (g.long.nonneg _)]
    exact mul_le_mul_of_nonneg_left (h2 _) (abs_nonneg _)
  range x hx := by
    have h1 := g.short.range x ((le_max_left _ _).trans hx)
    have h2 : g.J (γ • x) = 0 := by
      refine g.long.support _ fun hbox => ?_
      have h3 : ‖x‖ ≤ 1 / γ := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
        have h4 := hbox i (Set.mem_univ i)
        simp only [Pi.smul_apply, smul_eq_mul, Set.mem_Icc] at h4
        rw [Real.norm_eq_abs, le_div_iff₀ hγ, mul_comm]
        calc γ * |x i| = |γ * x i| := by rw [abs_mul, abs_of_pos hγ]
          _ ≤ 1 := abs_le.2 h4
      have h5 : (d + 1) / γ ≤ d / γ :=
        calc (d + 1) / γ ≤ eucl x := (le_max_right _ _).trans hx
          _ ≤ d * ‖x‖ := eucl_le x
          _ ≤ d * (1 / γ) := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg d)
          _ = d / γ := by ring
      rw [div_le_div_iff_of_pos_right hγ] at h5
      linarith
    rw [Gas.potential, h1, h2, mul_zero, sub_zero]

/-- The disjoint product for the potential of the paper. -/
theorem exists_product_potential (α : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (hAB : ∀ x ∈ A, ∀ y ∈ B, max g.r ((d + 1) / γ) ≤ eucl (x - y))
    (hψ : g.normalized A ψ) (hχ : g.normalized B χ) :
    ∃ ζ : Sector g (n + m), g.normalized (A ∪ B) ζ ∧
      g.energy (g.potential α γ) ζ =
        g.energy (g.potential α γ) ψ + g.energy (g.potential α γ) χ :=
  exists_product (isShortForce_potential g α hγ) hAB hψ hχ

/-! ### Supports of gradients -/

theorem normalized_mono (h : D ⊆ D') (hψ : g.normalized D ψ) : g.normalized D' ψ :=
  ⟨hψ.1, fun σ => (hψ.2.1 σ).mono fun _ hx hne => ⟨(hx hne).1, fun i => h ((hx hne).2 i)⟩, hψ.2.2⟩

/-- The gradient of each normalized wave vanishes outside of the closure of its region. -/
theorem grad_supp_closure (hψ : g.normalized D ψ) (σ : Fin (g.spin ^ n)) (i : Fin n) (a : Fin d) :
    ∀ᵐ x, ψ.grad σ i a x ≠ 0 → ∀ j, x j ∈ closure D := by
  let C : Set (Position d n) := {x | ∀ j, x j ∈ closure D}
  have hC : IsClosed C := by
    simp only [C, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_closure.preimage (continuous_apply _)
  have h0 : ∀ᵐ x : Position d n, x ∈ Cᶜ → ψ.val σ x = 0 := by
    filter_upwards [hψ.2.1 σ] with x hx hxC
    by_contra hne
    exact hxC fun j => subset_closure ((hx hne).2 j)
  have hw : IsWeak (ψ.val σ) (ψ.grad σ i a) (Pi.single i (Pi.single a 1)) := ψ.weak σ i a
  filter_upwards [hw.zero_on (locInt (ψ.gradSquare σ i a)) hC.isOpen_compl h0] with x hx hne
  by_contra hxC
  exact hne (hx hxC)

/-- If the boundary of the region has measure zero, then the gradient vanishes outside of the
region itself. So the support condition for gradients need not be assumed. -/
theorem grad_supp (hD : volume (frontier D) = 0) (hψ : g.normalized D ψ) (σ : Fin (g.spin ^ n))
    (i : Fin n) (a : Fin d) : ∀ᵐ x, ψ.grad σ i a x ≠ 0 → ∀ j, x j ∈ D := by
  have h1 : ∀ᵐ x : Position d n, ∀ j, x j ∉ frontier D := by
    refine ae_all_iff.2 fun j => ?_
    have h2 : ∀ᵐ y : Pt d, y ∉ frontier D := measure_eq_zero_iff_ae_notMem.1 hD
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure (Pt d))) j).ae h2
  filter_upwards [grad_supp_closure hψ σ i a, h1] with x hx1 hx2 hne j
  by_contra hj
  exact hx2 j ⟨hx1 hne j, fun hi => hj (interior_subset hi)⟩

/-- The full form with gradient supports of the output. -/
theorem exists_product_grad (hv : IsShortForce v R)
    (hA : volume (frontier A) = 0) (hB : volume (frontier B) = 0)
    (hAB : ∀ x ∈ A, ∀ y ∈ B, R ≤ eucl (x - y))
    (hψ : g.normalized A ψ) (hχ : g.normalized B χ) :
    ∃ ζ : Sector g (n + m), g.normalized (A ∪ B) ζ ∧
      g.energy v ζ = g.energy v ψ + g.energy v χ ∧ volume (frontier (A ∪ B)) = 0 ∧
      ∀ σ i a, ∀ᵐ x, ζ.grad σ i a x ≠ 0 → ∀ j, x j ∈ A ∪ B := by
  obtain ⟨ζ, h1, h2⟩ := exists_product hv hAB hψ hχ
  have h3 : volume (frontier (A ∪ B)) = 0 := by
    refine measure_mono_null (frontier_union_subset A B) (measure_union_null ?_ ?_)
    · exact measure_mono_null Set.inter_subset_left hA
    · exact measure_mono_null Set.inter_subset_right hB
  exact ⟨ζ, h1, h2, h3, grad_supp h3 h1⟩

/-! ### Translated copies -/

theorem weak_translate {N : ℕ} {f f' : Position d N → ℂ} {w : Position d N} (h : IsWeak f f' w)
    (c : Position d N) : IsWeak (fun x => f (x - c)) (fun x => f' (x - c)) w := by
  intro u hu hc
  let u' : Position d N → ℝ := fun y => u (y + c)
  have hu' : ContDiff ℝ ∞ u' := hu.comp (contDiff_id.add contDiff_const)
  have hc' : HasCompactSupport u' := hc.comp_homeomorph (Homeomorph.addRight c)
  have h1 := h u' hu' hc'
  rw [← integral_sub_right_eq_self (fun x => f' x * (u' x : ℂ)) c,
    ← integral_sub_right_eq_self (fun x => f x * ((fderiv ℝ u' x w : ℝ) : ℂ)) c] at h1
  simpa only [u', fderiv_comp_add_right, sub_add_cancel] using h1

/-- A wave moved by the vector `y`. -/
def translate (ψ : Sector g n) (y : Pt d) : Sector g n where
  val σ x := ψ.val σ (x - fun _ => y)
  grad σ i a x := ψ.grad σ i a (x - fun _ => y)
  square σ := (ψ.square σ).comp_measurePreserving (measurePreserving_sub_right volume _)
  gradSquare σ i a := (ψ.gradSquare σ i a).comp_measurePreserving
    (measurePreserving_sub_right volume _)
  weak σ i a := weak_translate (ψ.weak σ i a) _

theorem mass_translate (ψ : Sector g n) (y : Pt d) : (translate ψ y).mass = ψ.mass :=
  Finset.sum_congr rfl fun σ _ => integral_sub_right_eq_self (fun x => ‖ψ.val σ x‖ ^ 2) _

theorem kinetic_translate (ψ : Sector g n) (y : Pt d) : (translate ψ y).kinetic = ψ.kinetic :=
  Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
    integral_sub_right_eq_self (fun x => ‖ψ.grad σ i a x‖ ^ 2) _

theorem pair_translate (v : Pt d → ℝ) (ψ : Sector g n) (y : Pt d) :
    (translate ψ y).pair v = ψ.pair v := by
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← integral_sub_right_eq_self (fun x => interaction v x * ‖ψ.val σ x‖ ^ 2) (fun _ => y)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [translate, interaction, Pi.sub_apply, sub_sub_sub_cancel_right]

theorem energy_translate (v : Pt d → ℝ) (ψ : Sector g n) (y : Pt d) :
    g.energy v (translate ψ y) = g.energy v ψ := by
  rw [Gas.energy, Gas.energy, kinetic_translate, pair_translate]

theorem normalized_translate (hψ : g.normalized D ψ) (y : Pt d) :
    g.normalized ((fun x => x - y) ⁻¹' D) (translate ψ y) := by
  have hmp : MeasurePreserving (fun x : Position d n => x - fun _ => y) volume volume :=
    measurePreserving_sub_right volume _
  refine ⟨(mass_translate ψ y).trans hψ.1, fun σ => ?_, fun p σ => ?_⟩
  · filter_upwards [hmp.quasiMeasurePreserving.ae (hψ.2.1 σ)] with x hx hne
    obtain ⟨h1, h2⟩ := hx hne
    refine ⟨fun i j hij => ?_, h2⟩
    simpa only [Pi.sub_apply, sub_sub_sub_cancel_right] using h1 i j hij
  · filter_upwards [hmp.quasiMeasurePreserving.ae (hψ.2.2 p σ)] with x hx
    exact hx

/-! ### Finite families -/

/-- Waves in finitely many regions with mutual distances of at least the range. -/
theorem exists_family (hv : IsShortForce v R) : ∀ (k : ℕ) (c : Fin k → ℕ) (Q : Fin k → Set (Pt d))
    (_ : ∀ i j, i ≠ j → ∀ x ∈ Q i, ∀ y ∈ Q j, R ≤ eucl (x - y))
    (η : ∀ i, Sector g (c i)) (_ : ∀ i, g.normalized (Q i) (η i)) (N : ℕ) (_ : N = ∑ i, c i),
    ∃ ζ : Sector g N, g.normalized (⋃ i, Q i) ζ ∧ g.energy v ζ = ∑ i, g.energy v (η i) := by
  intro k
  induction k with
  | zero =>
    intro c Q _ η _ N hN
    rw [Fin.sum_univ_zero] at hN
    subst hN
    exact ⟨vacuum g, vacuum_unit g _, by rw [vacuum_energy, Fin.sum_univ_zero]⟩
  | succ k ih =>
    intro c Q hQ η hη N hN
    obtain ⟨ζ, h1, h2⟩ := ih (fun i => c i.castSucc) (fun i => Q i.castSucc)
      (fun i j hij => hQ _ _ fun h => hij (Fin.castSucc_injective k h)) (fun i => η i.castSucc)
      (fun i => hη _) _ rfl
    rw [Fin.sum_univ_castSucc] at hN
    subst hN
    have hsep : ∀ x ∈ ⋃ i : Fin k, Q i.castSucc, ∀ y ∈ Q (Fin.last k), R ≤ eucl (x - y) := by
      intro x hx y hy
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
      exact hQ _ _ (Fin.castSucc_lt_last i).ne x hi y hy
    obtain ⟨ξ, h3, h4⟩ := exists_product hv hsep h1 (hη (Fin.last k))
    refine ⟨ξ, normalized_mono ?_ h3, by rw [h4, h2, Fin.sum_univ_castSucc]⟩
    exact Set.union_subset (Set.iUnion_subset fun i => Set.subset_iUnion Q _) (Set.subset_iUnion Q _)

/-- `k ^ d` copies of a wave in the cube with side `L`, with corridors of width `R`, in the cube
with side `k (L + R)`. -/
theorem exists_cube_copies (hv : IsShortForce v R) {L : ℝ} (hψ : g.normalized (cube d L) ψ)
    (k : ℕ) : ∃ ζ : Sector g (k ^ d * n), g.normalized (cube d (k * (L + R))) ζ ∧
      g.energy v ζ = (k : ℝ) ^ d * g.energy v ψ := by
  have hR : 0 < R := one_pos.trans_le hv.one_le
  let e : Fin (k ^ d) ≃ (Fin d → Fin k) := finFunctionFinEquiv.symm
  let y : Fin (k ^ d) → Pt d := fun q a => (L + R) * ((e q a : ℕ) : ℝ)
  have hsep : ∀ q q', q ≠ q' → ∀ x ∈ (fun x => x - y q) ⁻¹' cube d L,
      ∀ x' ∈ (fun x => x - y q') ⁻¹' cube d L, R ≤ eucl (x - x') := by
    intro q q' hq x hx x' hx'
    obtain ⟨a, ha⟩ : ∃ a, e q a ≠ e q' a := by
      by_contra h
      push Not at h
      exact hq (e.injective (funext h))
    have h1 := hx a (Set.mem_univ a)
    have h2 := hx' a (Set.mem_univ a)
    simp only [Pi.sub_apply, Set.mem_Ioo, y] at h1 h2
    have hL : 0 < L := h1.1.trans h1.2
    have key : R ≤ |x a - x' a| := by
      rcases lt_or_gt_of_ne (fun h => ha (Fin.ext h) : (e q a : ℕ) ≠ (e q' a : ℕ)) with h | h
      · have h3 : ((e q a : ℕ) : ℝ) + 1 ≤ ((e q' a : ℕ) : ℝ) := by exact_mod_cast h
        have h4 := mul_le_mul_of_nonneg_left h3 (add_pos hL hR).le
        rw [abs_sub_comm]
        exact le_trans (by linarith) (le_abs_self _)
      · have h3 : ((e q' a : ℕ) : ℝ) + 1 ≤ ((e q a : ℕ) : ℝ) := by exact_mod_cast h
        have h4 := mul_le_mul_of_nonneg_left h3 (add_pos hL hR).le
        exact le_trans (by linarith) (le_abs_self _)
    calc R ≤ |x a - x' a| := key
      _ = ‖(x - x') a‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖x - x'‖ := norm_le_pi_norm _ a
      _ ≤ eucl (x - x') := norm_le_eucl _
  obtain ⟨ζ, h1, h2⟩ := exists_family hv (k ^ d) (fun _ => n) _ hsep (fun q => translate ψ (y q))
    (fun q => normalized_translate hψ (y q)) (k ^ d * n) (by simp)
  refine ⟨ζ, normalized_mono ?_ h1, ?_⟩
  · refine Set.iUnion_subset fun q x hx a _ => ?_
    have h3 := hx a (Set.mem_univ a)
    simp only [Pi.sub_apply, Set.mem_Ioo, y] at h3
    have hL : 0 < L := h3.1.trans h3.2
    have h4 : ((e q a : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast (e q a).isLt
    have h5 := mul_le_mul_of_nonneg_left h4 (add_pos hL hR).le
    have h6 : 0 ≤ (L + R) * ((e q a : ℕ) : ℝ) := by positivity
    exact ⟨by linarith, by linarith⟩
  · rw [h2]
    simp [energy_translate]

/-! ### Subadditivity of the lowest energy in regions -/

/-- The lowest energy of `n` particles in the region `D`, with zero boundary values. -/
def bottomIn (g : Gas d) (v : Pt d → ℝ) (D : Set (Pt d)) (n : ℕ) : ℝ :=
  sInf {e | ∃ ψ : Sector g n, g.normalized D ψ ∧ e = g.energy v ψ}

theorem bottomIn_univ (g : Gas d) (v : Pt d → ℝ) (n : ℕ) : bottomIn g v univ n = g.bottom v n := rfl

/-- The energy is bounded from below, for each number of particles. -/
theorem exists_lower_bound (g : Gas d) (hv : IsShortForce v R) (n : ℕ) :
    ∃ c : ℝ, ∀ (D : Set (Pt d)) (ψ : Sector g n), g.normalized D ψ → c ≤ g.energy v ψ := by
  obtain ⟨C, hC⟩ := hv.bounded
  have hC' : ∀ x, 1 ≤ eucl x → |v x| ≤ max C 0 := fun x hx => (hC x hx).trans (le_max_left _ _)
  let M : ℝ := n * (n * max C 0)
  refine ⟨-M, fun D ψ hψ => ?_⟩
  have h1 : 0 ≤ ψ.kinetic := Finset.sum_nonneg fun σ _ => Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun a _ => integral_nonneg fun x => sq_nonneg _
  have h2 : -M * ψ.mass ≤ ψ.pair v := by
    rw [Wave.mass, Wave.pair, Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ => ?_
    rw [← integral_const_mul]
    refine integral_mono_ae ((integrable_sq (ψ.square σ)).const_mul _)
      (integrable_of_bounded hv.measurable hv.bounded hψ σ) ?_
    filter_upwards [hψ.2.1 σ] with x hx
    by_cases h0 : ψ.val σ x = 0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_right
        (abs_le.1 (abs_interaction_le hC' (le_max_right _ _) (hx h0).1)).1 (sq_nonneg _)
  rw [hψ.1, mul_one] at h2
  exact h2.trans (le_add_of_nonneg_left (mul_nonneg g.kinetic_pos.le h1))

theorem bottomIn_add_le (hv : IsShortForce v R)
    (hAB : ∀ x ∈ A, ∀ y ∈ B, R ≤ eucl (x - y))
    (hA : ∃ ψ : Sector g n, g.normalized A ψ) (hB : ∃ χ : Sector g m, g.normalized B χ) :
    bottomIn g v (A ∪ B) (n + m) ≤ bottomIn g v A n + bottomIn g v B m := by
  obtain ⟨ψ₀, hψ₀⟩ := hA
  obtain ⟨χ₀, hχ₀⟩ := hB
  obtain ⟨c, hc⟩ := exists_lower_bound g hv (n + m)
  have h1 : ∀ (ψ : Sector g n) (χ : Sector g m), g.normalized A ψ → g.normalized B χ →
      bottomIn g v (A ∪ B) (n + m) ≤ g.energy v ψ + g.energy v χ := by
    intro ψ χ hψ hχ
    obtain ⟨ζ, h2, h3⟩ := exists_product hv hAB hψ hχ
    refine csInf_le ⟨c, ?_⟩ ⟨ζ, h2, h3.symm⟩
    rintro _ ⟨ξ, hξ, rfl⟩
    exact hc _ ξ hξ
  rw [← sub_le_iff_le_add]
  refine le_csInf ⟨_, ψ₀, hψ₀, rfl⟩ ?_
  rintro _ ⟨ψ, hψ, rfl⟩
  rw [sub_le_comm]
  refine le_csInf ⟨_, χ₀, hχ₀, rfl⟩ ?_
  rintro _ ⟨χ, hχ, rfl⟩
  rw [sub_le_iff_le_add, add_comm (g.energy v χ)]
  exact h1 ψ χ hψ hχ

end QuantumVDW.Tensor
