module

public import QuantumVDW.TorusBoundary
public import QuantumVDW.Surface
public import QuantumVDW.Comparison

/-!
# The mean boundary on a large torus
## version 0.10 — 20261226. A bound on the mean size of A suffices because the size of its dense subset G has a pointwise bound.
-/

@[expose] public section
noncomputable section
namespace QuantumVDW.Torus

variable {d ν : ℕ} [NeZero ν] {M q C : ℝ}

def power (d : ℕ) : ℝ := ((d:ℝ)-1)/d

def price (d : ℕ) (q C : ℝ) := (q/2) / C ^ ((d:ℝ)⁻¹)

lemma with_exception (hd : 2 ≤ d) (hM : 0 < M) (hq : 0 < q) (hC : 0 < C)
    (hν : C*M ≤ (q/(2*C))*ν)
    (A G Γ : Finset (Block d ν)) (hG : G ⊆ A) (hc : G.card ≤ C*M)
    (hb : ∀ x ∈ A, ∀ i, along x i 1 ∉ A → along x i 1 ∈ Γ) :
    (G.card : ℝ) ≤ (C*M) ^ ((d:ℝ)⁻¹) * Γ.card + q/(2*C) * A.card := by
  rcases lt_or_ge A.card ν with h|h
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    have hga : (G.card:ℝ) ≤ A.card := by exact_mod_cast Finset.card_le_card hG
    have he := (Real.rpow_le_rpow (Nat.cast_nonneg _) hga (Surface.exponent_pos hd).le).trans
      (exterior_lower hd A Γ h hb)
    have hr := Real.rpow_le_rpow (Nat.cast_nonneg _) hc (by positivity : 0 ≤ (d:ℝ)⁻¹)
    calc (G.card : ℝ) = (G.card:ℝ) ^ ((d:ℝ)⁻¹) * (G.card:ℝ) ^ (((d:ℝ)-1)/d) := by
          rw [mul_comm,Surface.rpow_mul_root hd (Nat.cast_nonneg _)]
      _ ≤ _ := mul_le_mul hr he (by positivity) (by positivity)
  · exact le_add_of_nonneg_of_le (by positivity)
      (hc.trans (hν.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by positivity))))

/-- G counts genuinely dense blocks, A may include holes, and Γ
contains all first exterior neighbors. The exceptional event that a
line wraps around the torus is paid for by the mean bound on A. -/
theorem mean_exterior {Ω : Type*} [Fintype Ω] (hd : 2 ≤ d)
    (hM : 0 < M) (hq : 0 < q) (hC : 0 < C) (hν : C*M ≤ (q/(2*C))*ν)
    (w : Law Ω) (A G Γ : Ω → Finset (Block d ν))
    (hG : ∀ i, G i ⊆ A i) (hc : ∀ i, (G i).card ≤ C*M)
    (hb : ∀ i, ∀ x ∈ A i, ∀ j, along x j 1 ∉ A i → along x j 1 ∈ Γ i)
    (ha : (w.mean fun i => ((A i).card:ℝ)) ≤ C*M)
    (hg : q*M ≤ w.mean fun i => ((G i).card:ℝ)) :
    price d q C * M ^ power d ≤ w.mean fun i => ((Γ i).card:ℝ) := by
  have he := hg.trans (w.mono fun i => with_exception hd hM hq hC hν (A i) (G i) (Γ i)
    (hG i) (hc i) (hb i))
  rw [Law.add, Law.mul,Law.mul] at he
  have ht := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ q/(2*C))
  rw [show q/(2*C) * (C*M) = q/2 * M by field_simp] at ht
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (C*M)^((d:ℝ)⁻¹))
  have hid : (C*M)^((d:ℝ)⁻¹) * (price d q C * M ^ power d) = q/2 * M := by
    rw [Real.mul_rpow hC.le hM.le,price,power]
    calc _ = q/2 * (M ^ (((d:ℝ)-1)/d) * M ^ ((d:ℝ)⁻¹)) := by field_simp
      _ = _ := by rw [Surface.rpow_mul_root hd hM.le]
  rw [hid]
  linarith

lemma price_pos (d : ℕ) (hq : 0 < q) (hC : 0 < C) : 0 < price d q C := by
  unfold price
  positivity

lemma scale_power (hd : 2 ≤ d) {l x : ℝ} (hl : 0 < l) (hx : 0 < x) :
    l^d * (x / l^d) ^ power d = l * x ^ power d := by
  have hpow : (l^d) ^ power d = l^(d-1) := by
    rw [← Real.rpow_natCast_mul hl.le, power, show (d:ℝ) * (((d:ℝ)-1)/d) = ↑(d-1 : ℕ) by
      have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
      rw [Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one]
      field_simp,Real.rpow_natCast]
  rw [Real.div_rpow hx.le (by positivity),hpow, show l^d = l^(d-1)*l by
    rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ d)]]
  field_simp

end QuantumVDW.Torus
