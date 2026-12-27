module

public import QuantumVDW.LinkedSums
public import QuantumVDW.PairCorrection
public import QuantumVDW.OffsetEnergy

/-!
# Charging the error for one displacement to the exposed boundary
## version 0.10 — 20261226. Replace the product of occupations by its tangent expression at the dense density. The remainder is controlled by the mean square deviation.
-/

@[expose] public section
open Set
noncomputable section
namespace QuantumVDW.Glue
variable {d : ℕ} {Ω : Type} [Fintype Ω] {w : Law Ω} {D : Ω → Finset (Site d)}
  {u z : Ω → Site d → ℝ} {F : Ω → Site d → Site d → ℝ}
  {a b ρ V B η : ℝ}

lemma miss_bound (h : ∀ i p, |u i p - ρ| ≤ B) (w : Law Ω) (D : Ω → Finset (Site d))
    (k : Site d) :
    |miss w D k u - ρ*holes w D k| ≤ B*holes w D k := by
  unfold holes miss sumSeed
  rw [← Law.mul,← Law.sub,← Law.mul]
  refine (w.abs_mean _).trans (w.mono fun i => ?_)
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  by_cases hp : p+k ∈ D i
  · simp [hp]
  · simpa [hp] using h i p

lemma linked_bound (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : ∀ i p, 0 ≤ z i p)
    (hV : sumSeed w D z ≤ V * mass w D)
    (k : Site d) (hF : ∀ i p, F i p (p+k) ≤
      a * (ρ * (u i p + u i (p+k)) - ρ^2) + a/2 * (z i p + z i (p+k)) + b) :
    linked w D k F ≤
      a * (ρ * (2*sumSeed w D u - miss w D k u - miss w D (-k) u) -
        ρ^2 * (mass w D - holes w D k)) + (a*V + b) * mass w D := by
  rw [linked_eq]
  have h1 := (slots w D k z hz).trans hV
  have h2 : (w.mean fun i => ∑ p ∈ common (D i) k, z i (p+k)) ≤ V * mass w D := by
    simp_rw [reverse]
    exact (slots w D (-k) z hz).trans hV
  have he : (w.mean fun i => ∑ p ∈ common (D i) k, F i p (p+k)) ≤
      w.mean fun i => ∑ p ∈ common (D i) k,
        (a * (ρ * (u i p + u i (p+k)) - ρ^2) + a/2 * (z i p + z i (p+k)) + b) :=
    w.mono fun i => Finset.sum_le_sum fun p _ => hF i p
  refine he.trans ?_
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,mul_comm _ b]
  rw [Law.add,Law.add,Law.mul,Law.mul,Law.add,Law.mul,common_card,lin_slots]
  linarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) ha,
    mul_nonneg hb (holes_nonneg w D k)]

def repair (w : Law Ω) (D : Ω → Finset (Site d)) (u : Ω → Site d → ℝ)
    (k : Site d) (a ρ : ℝ) :=
  a * (ρ * (miss w D k u + miss w D (-k) u) - ρ^2 * holes w D k)

theorem link_estimate (hD : 0 < mass w D) (ha : 0 ≤ a) (hb : 0 ≤ b) (hB : 0 ≤ B)
    (hη : 0 ≤ η) (hv : 0 ≤ V) (hu : ∀ i p, |u i p - ρ| ≤ B)
    (hN : |sumSeed w D u - ρ * mass w D| ≤ η * mass w D)
    (hz : ∀ i p, 0 ≤ z i p) (hV : sumSeed w D z ≤ V * mass w D)
    (k : Site d) (hF : ∀ i p, F i p (p+k) ≤
      a * (ρ * (u i p + u i (p+k)) - ρ^2) + a/2 * (z i p + z i (p+k)) + b) :
    linked w D k F + repair w D u k a ρ ≤
      mass w D * meanPair w D k F a u + (a*V + b + 2*a*B*η)*holes w D k := by
  have hx := miss_bound hu w D k
  have hy := miss_bound hu w D (-k)
  rw [holes_neg] at hy
  exact pair_correction hD (holes_nonneg w D k) ha (by positivity) hB hη
    (linked_bound ha hb hz hV k hF) hx hy hN

end QuantumVDW.Glue
