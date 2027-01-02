module

public import QuantumVDW.Assembly
public import QuantumVDW.PackingUniform

/-! # Uniform pressure estimates with respect to the two linear parameters -/

@[expose] public section
open MeasureTheory Filter Set Topology
noncomputable section

namespace QuantumVDW
open Packing

variable {d n : ℕ} {g : Gas d} {D : Set (Pt d)} {A γ : ℝ}

lemma energy_variation (hA : ∀ x, g.J x ≤ A) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    {ψ : Sector g n} (hψ : g.normalized D ψ) (α β : ℝ) :
    |g.energy (g.potential α γ) ψ - g.energy (g.potential β γ) ψ| ≤
      |α-β| * kacBound d A * n := by
  let v := fun x => g.potential α γ x - g.potential β γ x
  obtain ⟨_,ha⟩ := g.finite_potential α hγ
  obtain ⟨_,hb⟩ := g.finite_potential β hγ
  have heq : g.energy (g.potential α γ) ψ - g.energy (g.potential β γ) ψ = ψ.pair v := by
    rw [Gas.energy, Gas.energy, add_sub_add_left_eq_sub]
    simp only [Wave.pair, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← integral_sub (Tensor.integrable_of_bounded ha.measurable ha.bounded hψ σ)
      (Tensor.integrable_of_bounded hb.measurable hb.bounded hψ σ)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← sub_mul]
    have : interaction v x = interaction (g.potential α γ) x - interaction (g.potential β γ) x := by
      simp only [v, interaction, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    rw [this]
  have bound : ∀ x : Position d n, separated x →
      |interaction v x| ≤ |α-β| * kacBound d A * n := by
    intro x hx
    have e : v = fun y => (0:ℝ) - (α-β) * (γ ^ d * g.J (γ • y)) := by
      ext y
      unfold v Gas.potential
      ring
    rw [e, interaction_sub_mul (fun _ => 0) (fun y => γ ^ d * g.J (γ • y)) (α-β)]
    have hz : interaction (fun _ : Pt d => 0) x = 0 := by simp [interaction]
    rw [hz, zero_sub, abs_neg, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (kac_interaction_le g.long hA hγ hγ1 hx) (abs_nonneg _)
  have h := abs_pair_le_of_interaction bound ψ (fun σ => (hψ.2.1 σ).mono fun _ hx h => (hx h).1)
  rwa [hψ.1, mul_one, ← heq] at h

lemma payoff_variation (hA : ∀ x, g.J x ≤ A) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    {L : ℝ} (w : Mixture g L) (α β μ ν : ℝ) :
    w.payoff (g.potential α γ) μ - w.payoff (g.potential β γ) ν ≤
      (|μ-ν| + |α-β| * kacBound d A) * packingCount d L := by
  have hA' := (g.long.nonneg 0).trans (hA 0)
  have hK : 0 ≤ kacBound d A := by unfold kacBound; positivity
  simp only [Mixture.payoff, ← Finset.sum_sub_distrib, add_sub_add_right_eq_sub, ← mul_sub]
  refine mixture_mean_le w (fun i ψ => μ * (i.val : ℝ) - g.energy (g.potential α γ) ψ -
    (ν * (i.val : ℝ) - g.energy (g.potential β γ) ψ)) ?_
  intro i ψ hψ
  have hn : (i.val : ℝ) ≤ packingCount d L := by
    exact_mod_cast particles_le_packingCount (w.vectors i ψ hψ)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hn
    (show 0 ≤ |μ-ν| + |α-β| * kacBound d A by positivity))
  have he := (abs_le.mp (energy_variation hA hγ hγ1 (w.vectors i ψ hψ) α β)).1
  linarith [mul_le_mul_of_nonneg_right (le_abs_self (μ-ν)) (Nat.cast_nonneg i.val : (0:ℝ) ≤ i.val)]

theorem pressure_variation (lim : Published.ThermalLimit g) (hA : ∀ x, g.J x ≤ A)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (α β μ ν : ℝ) :
    |g.p α γ μ - g.p β γ ν| ≤ (|μ-ν| + |α-β| * kacBound d A) * closePacking d := by
  have h (a b x y : ℝ) : g.p a γ x - g.p b γ y ≤
      (|x-y| + |a-b| * kacBound d A) * closePacking d := by
    have h1 := gas_pressures lim a hγ
    have h2 := gas_pressures lim b hγ
    refine le_of_tendsto_of_tendsto ((h1.2 x).sub (h2.2 y))
      ((tendsto_closePacking d).const_mul _) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    change sSup (payoffs g (g.potential a γ) x L) / L^d - sSup (payoffs g (g.potential b γ) y L) / L^d ≤
      (|x-y| + |a-b| * kacBound d A) * ((packingCount d L : ℝ) / L^d)
    rw [← sub_div, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr
      (csSup_le ⟨0, zero_mem_payoffs g _ _ _⟩ ?_)) (by positivity)
    rintro _ ⟨w, rfl⟩
    have h3 := payoff_variation hA hγ hγ1 w a b x y
    have h4 : w.payoff (g.potential b γ) y ≤ sSup (payoffs g (g.potential b γ) y L) :=
      le_csSup (h2.1 y L hL) ⟨w, rfl⟩
    dsimp only
    linarith
  refine abs_le.mpr ⟨?_, h α β μ ν⟩
  have h' := h β α ν μ
  rw [abs_sub_comm ν μ, abs_sub_comm β α] at h'
  linarith

end QuantumVDW
