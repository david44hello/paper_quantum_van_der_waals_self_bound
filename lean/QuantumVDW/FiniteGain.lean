module

public import QuantumVDW.FiniteGap
public import QuantumVDW.WideEnergy

/-!
# Improved attraction estimate at bounded scaled mass
## version 0.10 — 20261226. The deficit frees a fixed fraction of the cell energy, which can be compared with zero by repulsiveness.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Wide
open Kac GridCut

variable {d n t : ℕ} {g : Gas d} {α γ μ r h τ : ℝ}

def Gain (g : Gas d) (α μ h γ τ : ℝ) (n : ℕ) : Prop :=
  ∀ t, ∀ a : Fin n → Cell d t,
    τ * (normSq a - ((-μ)/α * (h*h)^d * n)) ≤ Kac.gap a g.J (γ*h*h)

theorem gain_exists (data : SelfBoundData g α μ r) {b : ℝ} (hb : 0 < b) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ ∀ h > 0, ∀ᶠ γ in 𝓝[>] (0:ℝ),
      ∀ n : ℕ, γ^d * n ≤ b → Gain g α μ h γ τ n := by
  have hα := data.strength
  have hμ := data.negative
  let κ := ((-μ)/α) / b
  have hκ : 0 < κ := div_pos (div_pos (neg_pos.mpr hμ) hα) hb
  obtain ⟨τ,hτ,hτ',ht⟩ := finite_gap g hκ
  refine ⟨τ,hτ,hτ',fun h hh => ?_⟩
  have hlim : Tendsto (fun γ : ℝ => γ*h*h) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hi : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using (hi.mul_const h).mul_const h
    · filter_upwards [self_mem_nhdsWithin] with γ hγ
      exact mul_pos (mul_pos hγ hh) hh
  filter_upwards [hlim.eventually ht] with γ hγ n hn t a
  refine le_trans ?_ (hγ n t a)
  refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) hτ.le
  have he := mul_le_mul_of_nonneg_left hn (show 0 ≤ κ * (h*h)^d * n by positivity)
  have hkb : κ * b = (-μ)/α := div_mul_cancel₀ _ hb.ne'
  rw [← hkb, mul_assoc γ, mul_pow]
  linarith

theorem improvement (data : SelfBoundData g α μ r) (hg : 0 < γ) (hh : 1 ≤ h)
    (hτ : 0 ≤ τ) (hgain : Gain g α μ h γ τ n)
    {a : Fin n → Cell d t} {x : Position d n} (hx : separated x)
    (ha : ∀ i, x i ∈ region h (a i)) :
    α * interaction (scaled g.J γ) x ≤
      (1-τ) * (α / (2 * vol g h) * normSq a) + (loss g α h γ - τ * μ/2) * n := by
  let P := (h*h)^d
  let V := vol g h
  let S := normSq a
  have h0 := zero_lt_one.trans_le hh
  have hp : 0 < P := by unfold P; positivity
  have hv : 0 < V := vol_pos g h0
  have hα := data.strength
  have hnv : P ≤ V := by
    have hr := g.short.one_le
    exact pow_le_pow_left₀ (by positivity) (show h*h ≤ side h + g.r by unfold side; linarith) d
  have hs : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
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
  have hb : 2 * P * interaction (scaled g.J γ) x ≤ bilinear true g.J (γ*h*h) a := by
    unfold P
    rw [mul_pow]
    linarith
  have hd : τ * (S - (-μ)/α * P * n) ≤
      total true g.J (γ*h*h) * S - bilinear true g.J (γ*h*h) a := hgain t a
  have hj : α * interaction (scaled g.J γ) x ≤
      α * (total true g.J (γ*h*h) / (2*P) * S) - τ * (α/(2*P) * S) - τ * μ/2 * n := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*P)
    have hcancel : α * ((-μ)/α) = -μ := mul_div_cancel₀ _ hα.ne'
    have hle := mul_le_mul_of_nonneg_left (hb.trans (le_sub_comm.mp hd)) hα.le
    rw [mul_assoc γ h h,← sq] at hle
    field_simp
    linarith [congrArg (fun u => u * (τ * P * n)) hcancel]
  have hk : τ * (α / (2*V) * S) ≤ τ * (α/(2*P) * S) := by gcongr
  have hl : α * (total true g.J (γ*h*h) / (2*P) * S) ≤
      α/(2*V) * S + loss g α h γ * n := match_bound g hα h0 hx ha γ
  change _ ≤ (1-τ) * (α / (2*V) * S) + _
  linarith

lemma energy_positive (data : SelfBoundData g α μ r) {D : Set (Pt d)}
    {ψ : Sector g n} (hp : g.normalized D ψ) : 0 ≤ g.energy g.φ ψ := by
  refine add_nonneg (mul_nonneg g.kinetic_pos.le (Packing.kinetic_nonneg _))
    (Finset.sum_nonneg fun σ _ => integral_nonneg_of_ae ?_)
  filter_upwards [hp.2.1 σ] with x hx
  by_cases h : ψ.val σ x = 0
  · simp [h]
  · refine mul_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_) (sq_nonneg _)
    split_ifs with he
    · exact data.repulsive _ ((hx h).1 i j he.ne)
    · exact le_rfl

end QuantumVDW.Wide
