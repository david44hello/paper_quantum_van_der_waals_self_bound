module

public import QuantumVDW.ConvexPressure

/-! # Slopes of the pressure near a nondegenerate kink

Part of Proposition 6.2 of the quantum paper. A convex function that is close to the van der Waals
pressure near a nondegenerate kink at `μ` has slopes near `l` at `μ - t` and near `r` at `μ + t`,
uniformly in the strength `β` near `α`. This includes `β = α`.
-/

@[expose] public section
open Set

namespace QuantumVDW.Endpoints

variable {a : ℝ → EReal} {R α β μ l r c : ℝ}

/-- Both densities of a kink are maximizers. -/
lemma mx_of_kink (had : Admissible a R) (hk : KinkWith a α μ l r) : Mx a α μ l ∧ Mx a α μ r :=
  let hg := (had.kinkWith_iff.1 hk).1
  ⟨hg.1.1, hg.2.1⟩

/-- Completing the square. -/
lemma mul_le_sq_add (hc : 0 < c) (u d : ℝ) : u * d ≤ c * d ^ 2 + u ^ 2 / (4 * c) := by
  have h : c * d ^ 2 + u ^ 2 / (4 * c) - u * d = (u - 2 * c * d) ^ 2 / (4 * c) := by
    field_simp
    ring
  have h' : 0 ≤ (u - 2 * c * d) ^ 2 / (4 * c) := by positivity
  linarith

/-- A maximizer at `μ` supports the pressure there. -/
lemma pv_shift_ge (had : Admissible a R) {ρ : ℝ} (hM : Mx a α μ ρ) (u : ℝ) :
    pv a α μ + u * ρ ≤ pv a α (μ + u) := by
  have h := had.le_pv α (μ + u) hM.1
  rw [had.pv_eq hM]
  linarith

/-- The upper estimate, before the sign of `u` is used. -/
lemma pv_shift_le (had : Admissible a R) (hc : 0 < c)
    (hq : ∀ ρ : ℝ, ((c * min (|ρ - l| ^ 2) (|ρ - r| ^ 2) : ℝ) : EReal) ≤ Wv a α μ ρ) (u : ℝ) :
    pv a α (μ + u) ≤ pv a α μ + max (u * l) (u * r) + u ^ 2 / (4 * c) := by
  obtain ⟨σ, hM⟩ := had.exists_mx α (μ + u)
  have h := hq σ
  rw [had.Wv_coe α μ hM.1, EReal.coe_le_coe_iff, sq_abs, sq_abs] at h
  rw [had.pv_eq hM]
  rcases min_choice ((σ - l) ^ 2) ((σ - r) ^ 2) with e | e <;> rw [e] at h
  · linarith [mul_le_sq_add hc u (σ - l), le_max_left (u * l) (u * r)]
  · linarith [mul_le_sq_add hc u (σ - r), le_max_right (u * l) (u * r)]

/-- To the right of the kink the pressure is `u * r`, up to `u ^ 2 / (4 * c)`. -/
lemma pv_right (had : Admissible a R) (hk : KinkWith a α μ l r) (hc : 0 < c)
    (hq : ∀ ρ : ℝ, ((c * min (|ρ - l| ^ 2) (|ρ - r| ^ 2) : ℝ) : EReal) ≤ Wv a α μ ρ)
    {u : ℝ} (hu : 0 ≤ u) :
    pv a α μ + u * r ≤ pv a α (μ + u) ∧
      pv a α (μ + u) ≤ pv a α μ + u * r + u ^ 2 / (4 * c) := by
  have hlr : l ≤ r := (had.kinkWith_iff.1 hk).2.le
  refine ⟨pv_shift_ge had (mx_of_kink had hk).2 u, ?_⟩
  have h := pv_shift_le had hc hq u
  rwa [max_eq_right (mul_le_mul_of_nonneg_left hlr hu)] at h

/-- To the left of the kink the pressure is `u * l`, up to `u ^ 2 / (4 * c)`. -/
lemma pv_left (had : Admissible a R) (hk : KinkWith a α μ l r) (hc : 0 < c)
    (hq : ∀ ρ : ℝ, ((c * min (|ρ - l| ^ 2) (|ρ - r| ^ 2) : ℝ) : EReal) ≤ Wv a α μ ρ)
    {u : ℝ} (hu : u ≤ 0) :
    pv a α μ + u * l ≤ pv a α (μ + u) ∧
      pv a α (μ + u) ≤ pv a α μ + u * l + u ^ 2 / (4 * c) := by
  have hlr : l ≤ r := (had.kinkWith_iff.1 hk).2.le
  refine ⟨pv_shift_ge had (mx_of_kink had hk).1 u, ?_⟩
  have h := pv_shift_le had hc hq u
  rwa [max_eq_left (mul_le_mul_of_nonpos_left hlr hu)] at h

lemma pv_strength_le (had : Admissible a R) (α β x : ℝ) :
    pv a β x ≤ pv a α x + |β - α| * R ^ 2 / 2 := by
  obtain ⟨σ, hM⟩ := had.exists_mx β x
  have h := had.le_pv α x hM.1
  have hσ := had.mem_Icc hM.1
  have h1 : (β - α) * σ ^ 2 ≤ |β - α| * R ^ 2 :=
    mul_le_mul (le_abs_self _) (pow_le_pow_left₀ hσ.1 hσ.2 2) (sq_nonneg σ) (abs_nonneg _)
  rw [had.pv_eq hM]
  linarith

/-- The pressure is Lipschitz in the strength, uniformly in the chemical potential. -/
lemma abs_pv_strength (had : Admissible a R) (α β x : ℝ) :
    |pv a β x - pv a α x| ≤ |β - α| * R ^ 2 / 2 := by
  rw [abs_sub_le_iff]
  have h1 := pv_strength_le had α β x
  have h2 := pv_strength_le had β α x
  rw [abs_sub_comm α β] at h2
  constructor <;> linarith

/-- The van der Waals pressure is convex. -/
lemma convexOn_pv (had : Admissible a R) (α : ℝ) : ConvexOn ℝ univ (pv a α) := by
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst => ?_⟩
  simp only [smul_eq_mul]
  obtain ⟨σ, hM⟩ := had.exists_mx α (s * x + t * y)
  rw [had.pv_eq hM]
  have h1 := mul_le_mul_of_nonneg_left (had.le_pv α x hM.1) hs
  have h2 := mul_le_mul_of_nonneg_left (had.le_pv α y hM.1) ht
  obtain rfl : t = 1 - s := by linarith
  linarith

/-- The two slopes at `y` lie between a secant to the left and a secant to the right. -/
lemma slopes_between {p : ℝ → ℝ} (hp : ConvexOn ℝ univ p) {x y z A B : ℝ} (hxy : x < y)
    (hyz : y < z) (hA : A * (y - x) ≤ p y - p x) (hB : p z - p y ≤ B * (z - y)) :
    A ≤ leftSlope p y ∧ rightSlope p y ≤ B := by
  constructor
  · refine le_trans ?_ (Pressure.sl hp hxy)
    rwa [slope_def_field, le_div_iff₀ (sub_pos.2 hxy)]
  · refine (Pressure.rs hp hyz).trans ?_
    rwa [slope_def_field, div_le_iff₀ (sub_pos.2 hyz)]

/-- The statement about the slopes at `μ ± t` in the proof of Proposition 6.2. -/
theorem endpoint_slopes (had : Admissible a R) (hk : NondegKink a α μ l r) :
    ∀ ε > 0, ∃ t₀ > 0, ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ∃ s > 0, ∃ δ > 0, ∀ β : ℝ, |β - α| ≤ s → ∀ p : ℝ → ℝ, ConvexOn ℝ Set.univ p →
      (∀ x : ℝ, |x - μ| ≤ 2 * t → |p x - pv a β x| ≤ δ) →
      l - ε ≤ leftSlope p (μ - t) ∧ rightSlope p (μ - t) ≤ l + ε ∧
      r - ε ≤ leftSlope p (μ + t) ∧ rightSlope p (μ + t) ≤ r + ε := by
  obtain ⟨hkink, c, hc, hq⟩ := hk
  have hR : 0 < R := had.pos
  intro ε hε
  refine ⟨c * ε / 2, by positivity, fun t ht htt => ?_⟩
  refine ⟨t * ε / (8 * R ^ 2), by positivity, t * ε / 16, by positivity, fun β hβ p hp hclose => ?_⟩
  -- the error of the square
  have hsq : t ^ 2 / (4 * c) ≤ t * ε / 8 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left htt ht.le]
  have hsq2 : (2 * t) ^ 2 / (4 * c) = 4 * (t ^ 2 / (4 * c)) := by ring
  have hsqh : (t / 2) ^ 2 / (4 * c) = t ^ 2 / (4 * c) / 4 := by ring
  -- `p` is close to the pressure for `α`
  have hs : |β - α| * R ^ 2 / 2 ≤ t * ε / 16 := by
    have h := mul_le_mul_of_nonneg_right hβ (sq_nonneg R)
    have e : t * ε / (8 * R ^ 2) * R ^ 2 = t * ε / 8 := by field_simp
    linarith
  have near : ∀ u : ℝ, |u| ≤ 2 * t → |p (μ + u) - pv a α (μ + u)| ≤ t * ε / 8 := by
    intro u hu
    have h1 := hclose (μ + u) (by rwa [add_sub_cancel_left])
    have h2 := abs_pv_strength had α β (μ + u)
    linarith [abs_sub_le (p (μ + u)) (pv a β (μ + u)) (pv a α (μ + u))]
  have right : ∀ u : ℝ, 0 ≤ u → u ≤ 2 * t → pv a α μ + u * r - t * ε / 8 ≤ p (μ + u) ∧
      p (μ + u) ≤ pv a α μ + u * r + u ^ 2 / (4 * c) + t * ε / 8 := by
    intro u h0 hu
    obtain ⟨h1, h2⟩ := pv_right had hkink hc hq h0
    obtain ⟨h3, h4⟩ := abs_le.1 (near u (by rwa [abs_of_nonneg h0]))
    constructor <;> linarith
  have left : ∀ u : ℝ, 0 ≤ u → u ≤ 2 * t → pv a α μ - u * l - t * ε / 8 ≤ p (μ - u) ∧
      p (μ - u) ≤ pv a α μ - u * l + u ^ 2 / (4 * c) + t * ε / 8 := by
    intro u h0 hu
    obtain ⟨h1, h2⟩ := pv_left had hkink hc hq (neg_nonpos.2 h0)
    obtain ⟨h3, h4⟩ := abs_le.1 (near (-u) (by rwa [abs_neg, abs_of_nonneg h0]))
    rw [← sub_eq_add_neg] at h1 h2 h3 h4
    rw [neg_sq] at h2
    constructor <;> linarith
  have hpos : 0 < t * ε := mul_pos ht hε
  obtain ⟨r1, r1'⟩ := right t ht.le (by linarith)
  obtain ⟨r2, r2'⟩ := right (2 * t) (by linarith) le_rfl
  obtain ⟨r3, r3'⟩ := right (t / 2) (by linarith) (by linarith)
  obtain ⟨l1, l1'⟩ := left t ht.le (by linarith)
  obtain ⟨l2, l2'⟩ := left (2 * t) (by linarith) le_rfl
  obtain ⟨l3, l3'⟩ := left (t / 2) (by linarith) (by linarith)
  rw [hsq2] at r2' l2'
  rw [hsqh] at r3' l3'
  obtain ⟨hl1, hl2⟩ := slopes_between hp (x := μ - 2 * t) (y := μ - t) (z := μ - t / 2)
    (A := l - ε) (B := l + ε) (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨hr1, hr2⟩ := slopes_between hp (x := μ + t / 2) (y := μ + t) (z := μ + 2 * t)
    (A := r - ε) (B := r + ε) (by linarith) (by linarith) (by linarith) (by linarith)
  exact ⟨hl1, hl2, hr1, hr2⟩

/-- The case `β = α`, as it is used for the ground state. -/
theorem endpoint_slopes_self (had : Admissible a R) (hk : NondegKink a α μ l r) :
    ∀ ε > 0, ∃ t₀ > 0, ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ∃ δ > 0, ∀ p : ℝ → ℝ, ConvexOn ℝ Set.univ p →
      (∀ x : ℝ, |x - μ| ≤ 2 * t → |p x - pv a α x| ≤ δ) →
      l - ε ≤ leftSlope p (μ - t) ∧ rightSlope p (μ - t) ≤ l + ε ∧
      r - ε ≤ leftSlope p (μ + t) ∧ rightSlope p (μ + t) ≤ r + ε := by
  intro ε hε
  obtain ⟨t₀, ht₀, H⟩ := endpoint_slopes had hk ε hε
  refine ⟨t₀, ht₀, fun t ht htt => ?_⟩
  obtain ⟨s, hs, δ, hδ, H'⟩ := H t ht htt
  exact ⟨δ, hδ, H' α (by simpa using hs.le)⟩

end QuantumVDW.Endpoints
