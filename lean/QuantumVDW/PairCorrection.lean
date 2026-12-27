module

public import Mathlib

/-!
# Boundary correction for a pair of cells
## version 0.10 — 20261226. Only an upper bound for the same-copy attraction is needed. The error is proportional to the probability of covering just one cell.
-/

@[expose] public section
namespace QuantumVDW.Glue

lemma pair_correction {D s A a x y N ρ E B η : ℝ} (hd : 0 < D) (hs : 0 ≤ s)
    (ha : 0 ≤ a) (he : 0 ≤ E) (hb : 0 ≤ B) (hη : 0 ≤ η)
    (hA : A ≤ a * (ρ * (2*N-x-y) - ρ^2 * (D-s)) + E * D)
    (hx : |x - ρ*s| ≤ B*s) (hy : |y - ρ*s| ≤ B*s) (hN : |N - ρ*D| ≤ η*D) :
    A + a * (ρ * (x+y) - ρ^2 * s) ≤
      D * ((A + a * x * (N/D) + y * (a*N/D)) / (D+s)) + (E + 2*a*B*η) * s := by
  have h z (hz : |z - ρ*s| ≤ B*s) : -((z - ρ*s)*(N - ρ*D)) ≤ B*s*(η*D) := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul hz hN (abs_nonneg _) (by positivity)
  have h1 := mul_le_mul_of_nonneg_left (h x hx) ha
  have h2 := mul_le_mul_of_nonneg_left (h y hy) ha
  have h3 := mul_le_mul_of_nonneg_left hA hs
  have h4 : 0 ≤ (E + 2*a*B*η) * s * s := by positivity
  rw [← sub_le_iff_le_add,← mul_div_assoc,le_div_iff₀ (by positivity)]
  rw [mul_add D, mul_add D, mul_left_comm D (a*x), mul_left_comm D y,
    mul_div_cancel₀ _ hd.ne', mul_div_cancel₀ _ hd.ne']
  linarith

end QuantumVDW.Glue
