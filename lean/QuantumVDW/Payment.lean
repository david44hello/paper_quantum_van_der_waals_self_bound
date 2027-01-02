module

public import QuantumVDW.CellPenalty
public import QuantumVDW.VacuumThreshold

/-!
# The local and nonlocal costs of a density field
## version 0.10 — 20261226. All coefficients are uniform in particle number and the estimate uses no entropy at zero temperature.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Wide
open GridCut Kac Truncate

variable {d n t : ℕ} {g : Gas d} {α γ μ r h c : ℝ}

def localCost (V c r n : ℝ) := c * V * pay r (n/V)

def LocalBound (g : Gas d) (α μ r c : ℝ) : Prop :=
  ∀ h > 0, ∀ t : ℕ, ∀ b : Cell d t, ∀ n : ℕ, ∀ ψ : Sector g n,
    g.normalized (region h b) ψ →
    μ * n + α / (2 * vol g h) * (n:ℝ)^2 + localCost (vol g h) c r n ≤ g.energy g.φ ψ

theorem local_bound (data : SelfBoundData g α μ r) : ∃ c > 0, LocalBound g α μ r c := by
  obtain ⟨C,hC,hq⟩ := data.nondegenerate.quad
  have hμ := data.negative
  have hα := data.strength
  let c := min (-μ/2) (C * min 1 (-μ/α))
  have hc : 0 < c := lt_min (by linarith)
    (mul_pos hC (lt_min one_pos (div_pos (neg_pos.mpr hμ) hα)))
  refine ⟨c,hc,fun h hh t b n ψ hp => ?_⟩
  let V := vol g h
  have hv : 0 < V := vol_pos g hh
  let ρ := (n:ℝ)/V
  have hρ : 0 ≤ ρ := by unfold ρ; positivity
  have hu := normalized_mono (normalized_shift hp (move h b)) (inside hh b)
  have th : Published.ThermalReference g := fun h => False.elim (data.temp.not_gt h)
  have lim : Published.ThermalLimit g := fun h => False.elim (data.temp.not_gt h)
  have hz := ratio_pressure_zero (ground_reference g data.temp)
    (show MinimumRatio g.reference α μ from data.minimum)
  have hb := Canonical.quadratic lim th (side_pos hh) (Canonical.pure hu) hq
  dsimp only at hb
  rw [Canonical.pure_payoff,energy_shift,hz,zero_mul,zero_sub,neg_neg,sub_zero,sub_zero] at hb
  have he : V * (μ*ρ + α/2 * ρ^2) = μ * n + α / (2 * V) * (n:ℝ)^2 := by
    unfold ρ
    field_simp
  have h1 : μ*ρ + α/2 * ρ^2 + C * min (ρ^2) ((ρ-r)^2) ≤ g.energy g.φ ψ / V := by
    rw [le_div_iff₀' hv,mul_add,he]
    exact hb
  have h2 := penalty_scalar hα hμ hρ (div_nonneg (energy_positive data hp) hv.le) hC h1
  rw [le_div_iff₀' hv,mul_add,he] at h2
  change _ + V * (c * pay r ρ) ≤ _ at h2
  change _ + c * V * pay r ρ ≤ _
  rwa [mul_comm c,mul_assoc V]

def payment (g : Gas d) (α r c h γ : ℝ) (a : Fin n → Cell d t) :=
  (∑ b, localCost (vol g h) c r (count a b)) +
    α / (2*(h*h)^d) * Kac.gap a g.J (γ*h*h)

lemma attraction_deficit (data : SelfBoundData g α μ r) (hg : 0 < γ) (hh : 1 ≤ h)
    {a : Fin n → Cell d t} {x : Position d n} (hx : separated x)
    (ha : ∀ i, x i ∈ region h (a i)) :
    α * interaction (scaled g.J γ) x + α / (2*(h*h)^d) * Kac.gap a g.J (γ*h*h) ≤
      α / (2 * vol g h) * normSq a + loss g α h γ * n := by
  have h0 := zero_lt_one.trans_le hh
  have h1 := (block_bounds (x := h⁻¹ • x) (a := a) g.long (mul_pos hg h0) hh ha).2
  have he : interaction (scaled g.J (γ*h)) (h⁻¹ • x) = h^d * interaction (scaled g.J γ) x := by
    simp only [interaction,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [Pi.smul_apply,Pi.smul_apply,← smul_sub,scaled,scaled,smul_smul,mul_assoc γ,
        mul_inv_cancel₀ h0.ne',mul_one,mul_pow]
      ring
    · rw [mul_zero]
  rw [he] at h1
  have hz : 0 ≤ h^d * (n * ((γ*h)^d * g.J 0)) := by have := g.long.nonneg 0; positivity
  have hb : 2 * (h*h)^d * interaction (scaled g.J γ) x ≤ bilinear true g.J (γ*h*h) a := by
    rw [mul_pow]
    linarith
  have ht := mul_le_mul_of_nonneg_left hb
    (div_nonneg data.strength.le (show 0 ≤ 2*(h*h)^d by positivity))
  rw [← mul_assoc, div_mul_cancel₀ _ (by positivity : 2*(h*h)^d ≠ 0)] at ht
  refine le_trans ?_ (match_bound g data.strength h0 hx ha γ)
  refine (add_le_add ht le_rfl).trans (le_of_eq ?_)
  unfold Kac.gap normSq
  ring

theorem piece_payment (data : SelfBoundData g α μ r) (hl : LocalBound g α μ r c)
    (hg : 0 < γ) (hh : 1 ≤ h) (a : Fin n → Cell d t)
    {ψ : Sector g n} (hp : g.normalized (cube d (t*(h*h))) ψ)
    {D : ℝ} (hw : Multiplier (cut h h a) 1 D) :
    (μ * n + payment g α r c h γ a - loss g α h γ * n) * (mulSmooth ψ hw).mass ≤
      g.energy (g.potential α γ) (mulSmooth ψ hw) := by
  have h0 := zero_lt_one.trans_le hh
  let F := fun b => μ * count a b + α / (2*vol g h) * count a b ^ 2 +
    localCost (vol g h) c r (count a b)
  let C := α / (2*vol g h) * normSq a + loss g α h γ * n -
    α / (2*(h*h)^d) * Kac.gap a g.J (γ*h*h)
  have hf (σ) : ∀ᵐ x, (mulSmooth ψ hw).val σ x ≠ 0 →
      separated x ∧ ∀ i, x i ∈ region h (a i) := by
    filter_upwards [hp.2.1 σ] with x hx hne
    have he : cut h h a x ≠ 0 := by simpa using left_ne_zero_of_mul hne
    obtain ⟨hs,hc⟩ := hx (right_ne_zero_of_mul hne)
    exact ⟨hs,positions h0 hc he⟩
  have hc (σ) : ∀ᵐ x, (mulSmooth ψ hw).val σ x ≠ 0 →
      Slice.sameBox g.φ a x - interaction (g.potential α γ) x ≤ C := by
    filter_upwards [hf σ] with x hx hne
    obtain ⟨hs,ha⟩ := hx hne
    have he : g.potential α γ = fun y => g.φ y - α * scaled g.J γ y := by
      ext y; simp only [Gas.potential,scaled,mul_assoc]
    rw [he,Packing.interaction_sub_mul]
    unfold C
    linarith [short_drop data hs a,attraction_deficit data hg hh hs ha]
  obtain ⟨_,hu⟩ := g.finite_potential α hg
  have he := Slice.local_split g.short hu (grouped hp hw) (region h) F
    (fun σ => (hf σ).mono fun _ hx hne => (hx hne).2)
    (fun z => hl h h0 t z _) C hc
  simp only [F, Finset.sum_add_distrib,← Finset.mul_sum,count_sum,C,normSq] at he
  unfold payment
  linarith

end QuantumVDW.Wide
