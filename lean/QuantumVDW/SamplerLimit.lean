module

public import QuantumVDW.SampleBudget

/-!
# A small kinetic budget for a weighted density field
## version 0.10 — 20261226. Bounded absolute row and column sums for the weights on densities suffice. The admissible width is uniform over all finite index sets and particle numbers.
-/

@[expose] public section
open Filter Topology
noncomputable section
namespace QuantumVDW.Walls
open Kac Packing Corridor

variable {d n : ℕ} {B h A κ : ℝ} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

def weights (d : ℕ) (h : ℝ) (a : I → J → ℝ) (i : I) (j : J) := a i j / h^d

omit [Fintype I] [DecidableEq I] in
lemma smooth_accuracy (hB : ProfileBound B) (hd : 2 ≤ d) (hh : 5 ≤ h)
    (s : J → Site d) (a : I → J → ℝ) (u : I → ℝ) (i : I) (ha : ∑ j, |a i j| ≤ A)
    {x : Position d n} (hx : separated x) :
    |readout hB h s (weights d h a) u x i -
      ((∑ j, a i j * (number h (s j) x / h^d)) + u i)| ≤ A * (cellPrice d 0 / h) := by
  have hp : 0 < h := by linarith
  rw [readout,add_sub_add_right_eq_sub,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha (by unfold cellPrice facePrice; positivity))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  have he := mul_le_mul_of_nonneg_left (sample_accuracy hB hd hh (s j) hx) (abs_nonneg (a i j))
  rw [← abs_mul,mul_sub] at he
  simpa only [weights,div_mul_eq_mul_div,mul_div_assoc] using he

theorem sampler_budget_small (hd : 2 ≤ d) (hB : ProfileBound B) (ha : 0 ≤ A) (hk : 0 < κ) :
    ∃ H ≥ 1, ∀ h : ℝ, H ≤ h → ∀ (n : ℕ) (I J : Type) [Fintype I] [DecidableEq I] [Fintype J]
      (s : J → Site d), Function.Injective s → ∀ (a : I → J → ℝ) (u : I → ℝ),
      (∀ j, ∑ i, |a i j| ≤ A) → (∀ i, ∑ j, |a i j| ≤ A) →
      ∃ R ≥ 0, ∃ C ≥ 0, R*C ≤ κ*h^d ∧ ∀ x : Position d n, separated x →
        budget (readout hB h s (weights d h a) u) R C x := by
  let M := A * (2*B) * (A * (Glue.capacity d * (d * (2*B))))
  obtain ⟨H,hH⟩ := exists_nat_gt (M/κ)
  refine ⟨max 1 H,le_max_left _ _,?_⟩
  intro h hh n I J _ _ _ s hi a u hc hr
  obtain ⟨h1,h2⟩ := max_le_iff.mp hh
  have h0 := zero_lt_one.trans_le h1
  have hb := hB.1
  have hv : 1 ≤ h^d := one_le_pow₀ h1
  have hd' : 1 ≤ d := by omega
  have hco := cellCount_nonneg (d := d) h0.le
  let Q := A / h^d
  have hq : 0 ≤ Q := by unfold Q; positivity
  refine ⟨Q * (2*B),by positivity,Q * (cellCount d h * (d * (2*B))),by positivity,?_,?_⟩
  · have ht : M ≤ κ * h^d := (div_le_iff₀' hk).mp
      ((hH.le.trans h2).trans (by simpa using pow_le_pow_right₀ h1 hd'))
    have he : cellCount d h ≤ Glue.capacity d * h^d := by
      simpa [Glue.capacity,Glue.cap] using Glue.cells_cap h1 d 0
    have h3 : Q ≤ A := div_le_self ha hv
    refine le_trans ?_ ht
    unfold M
    have h4 : Q * (cellCount d h * (d * (2*B))) ≤ A * (Glue.capacity d * (d * (2*B))) := by
      calc _ ≤ Q * ((Glue.capacity d * h^d) * (d * (2*B))) := by gcongr
        _ = _ := by unfold Q; field_simp
    exact mul_le_mul (by gcongr) h4 (by positivity) (by positivity)
  · have hc' j : ∑ i, |weights d h a i j| ≤ Q := by
      simp only [weights,abs_div,abs_of_pos (pow_pos h0 d),← Finset.sum_div]
      exact div_le_div_of_nonneg_right (hc j) (by positivity)
    have hr' i : ∑ j, |weights d h a i j| ≤ Q := by
      simp only [weights,abs_div,abs_of_pos (pow_pos h0 d),← Finset.sum_div]
      exact div_le_div_of_nonneg_right (hr i) (by positivity)
    exact fun _ hx => sample_budget hB h0 hi _ u hq hc' hr' hx

end QuantumVDW.Walls
