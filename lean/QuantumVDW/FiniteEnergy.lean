module

public import QuantumVDW.FiniteGain
public import QuantumVDW.VacuumThreshold

/-!
# Binding cost at bounded scaled mass
## version 0.10 — 20261226. The energy bound uses the same partition for all particle numbers and the full Hamiltonian.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Wide
open GridCut Kac Packing Truncate QuantumVDW.Localization

variable {d n t : ℕ} {g : Gas d} {α γ μ r h τ B : ℝ}

lemma fraction_cell (data : SelfBoundData g α μ r) (hh : 0 < h) (hτ : 0 ≤ τ) (ht : τ ≤ 1)
    (b : Cell d t) {ψ : Sector g n} (hp : g.normalized (region h b) ψ) :
    (1-τ) * (μ * n + α / (2 * vol g h) * (n:ℝ)^2) ≤ g.energy g.φ ψ := by
  have h := mul_le_mul_of_nonneg_left (cell_energy data hh b hp) (sub_nonneg.mpr ht)
  exact h.trans (mul_le_of_le_one_left (energy_positive data hp) (by linarith))

theorem finite_piece (data : SelfBoundData g α μ r) (hg : 0 < γ) (hh : 1 ≤ h)
    (hτ : 0 ≤ τ) (ht : τ ≤ 1) (hgain : Gain g α μ h γ τ n)
    (a : Fin n → Cell d t) {ψ : Sector g n} (hp : g.normalized (cube d (t*(h*h))) ψ)
    {C : ℝ} (hw : Multiplier (cut h h a) 1 C) :
    (μ - τ*μ/2 - loss g α h γ) * n * (mulSmooth ψ hw).mass ≤
      g.energy (g.potential α γ) (mulSmooth ψ hw) := by
  have h0 := zero_lt_one.trans_le hh
  let F := fun b => (1-τ) * (μ * count a b + α / (2*vol g h) * count a b ^ 2)
  let c := (1-τ) * (α / (2*vol g h) * normSq a) + (loss g α h γ - τ*μ/2) * n
  have hf (σ) : ∀ᵐ x, (mulSmooth ψ hw).val σ x ≠ 0 →
      separated x ∧ ∀ i, x i ∈ region h (a i) := by
    filter_upwards [hp.2.1 σ] with x hx hne
    have he : cut h h a x ≠ 0 := by simpa using left_ne_zero_of_mul hne
    obtain ⟨hs,hc⟩ := hx (right_ne_zero_of_mul hne)
    exact ⟨hs,positions h0 hc he⟩
  have hc (σ) : ∀ᵐ x, (mulSmooth ψ hw).val σ x ≠ 0 →
      Slice.sameBox g.φ a x - interaction (g.potential α γ) x ≤ c := by
    filter_upwards [hf σ] with x hx hne
    obtain ⟨hs,ha⟩ := hx hne
    have he : g.potential α γ = fun y => g.φ y - α * scaled g.J γ y := by
      ext y; simp only [Gas.potential,scaled,mul_assoc]
    rw [he,interaction_sub_mul]
    refine le_trans ?_ (improvement data hg hh hτ hgain hs ha)
    linarith [short_drop data hs a]
  obtain ⟨_,hu⟩ := g.finite_potential α hg
  have he := Slice.local_split g.short hu (grouped hp hw) (region h) F
    (fun σ => (hf σ).mono fun _ hx hne => (hx hne).2)
    (fun z _ => fraction_cell data h0 hτ ht z) c hc
  simp only [F, Finset.sum_add_distrib,← Finset.mul_sum,count_sum,c,normSq] at he
  linarith

theorem finite_trial (data : SelfBoundData g α μ r) (hg : 0 < γ) (hh : 1 ≤ h)
    (hτ : 0 ≤ τ) (hu : τ ≤ 1) (hgain : Gain g α μ h γ τ n) (ht : 1 ≤ t) (hB : 0 ≤ B)
    (hb : ∀ i : Fin t, ∀ x, |deriv (window h i) x| ≤ B)
    {ψ : Sector g n} (hp : g.normalized (cube d (t*(h*h))) ψ) :
    (μ - τ*μ/2 - error g α B h γ) * n ≤ g.energy (g.potential α γ) ψ := by
  let hw : ∀ a : Fin n → Cell d t, Multiplier (cut h h a) 1 (h⁻¹ * (n * (d * B))) :=
    multiplier (zero_lt_one.trans_le hh) ht hh hB hb
  have hi := Finset.sum_le_sum (s := Finset.univ) fun a _ =>
    finite_piece data hg hh hτ hu hgain a hp (hw a)
  obtain ⟨_,hu'⟩ := g.finite_potential α hg
  obtain ⟨_,hv⟩ := hu'.finiteRange
  have hint := pairIntegrable_of_finiteRange hv hu'.measurable ψ
    (fun σ => (hp.2.1 σ).mono fun _ hx hne => (hx hne).1)
  have he := squares (d := d) (n := n) h ht hh
  rw [← Finset.mul_sum,sum_mass hw he ψ,hp.1,mul_one,sum_energy g _ hw he ψ hint] at hi
  unfold error
  linarith [mul_le_mul_of_nonneg_left (cost_per_particle ht hh hb h hp hw) g.kinetic_pos.le]

theorem finite_bottom (data : SelfBoundData g α μ r) (hg : 0 < γ) (hh : 1 ≤ h)
    (hτ : 0 ≤ τ) (ht : τ ≤ 1) (hgain : Gain g α μ h γ τ n)
    (hB : 0 ≤ B) (hb : ∀ t, ∀ i : Fin t, ∀ x, |deriv (window h i) x| ≤ B) :
    (μ - τ*μ/2 - error g α B h γ) * n ≤ g.E α γ n := by
  obtain ⟨_,hu⟩ := g.finite_potential α hg
  have h0 := zero_lt_one.trans_le hh
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨L,hL,ψ,hp,he⟩ := cube_core (strict_trials g) (bounded_approximation g hu) n ε hε
  obtain ⟨t,ht',ht1⟩ := ((tendsto_natCast_atTop_atTop.atTop_mul_const (mul_pos h0 h0)
    |>.eventually (eventually_ge_atTop L)).and (eventually_ge_atTop 1)).exists
  exact (finite_trial data hg hh hτ ht hgain ht1 hB (hb t) (normalized_mono hp (cube_mono ht'))).trans he.le

end QuantumVDW.Wide
