module

public import QuantumVDW.WideCells
public import QuantumVDW.LocalSplit

/-!
# A lower bound proportional to particle number
## version 0.10 — 20261226. The quadratic local term cancels the attraction at the reference density scale, leaving a small relative error.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Wide
open GridCut Kac Packing Truncate QuantumVDW.Localization

variable {d n t : ℕ} {g : Gas d} {α γ μ r h B : ℝ}

def factor (g : Gas d) (h γ : ℝ) := total true g.J (γ*h*h) * (vol g h / (h*h)^d)
def loss (g : Gas d) (α h γ : ℝ) := α / 2 * |factor g h γ - 1| * closePacking d

lemma match_bound (g : Gas d) (hα : 0 < α) (hh : 0 < h)
    {a : Fin n → Cell d t} {x : Position d n} (hx : separated x)
    (ha : ∀ i, x i ∈ region h (a i)) (γ : ℝ) :
    α * (total true g.J (γ*h*h) / (2*(h*h)^d) * ∑ b, count a b ^ 2) ≤
      α / (2 * vol g h) * (∑ b, count a b ^ 2) + loss g α h γ * n := by
  let V := vol g h
  let S := ∑ b, count a b ^ 2
  have hv : 0 < V := vol_pos g hh
  have hn : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hm : S / V ≤ closePacking d * n :=
    (div_le_iff₀ hv).mpr ((count_squares hx hh ha g).trans_eq (by unfold V; ring))
  have hi := mul_le_mul_of_nonneg_left hm
    (show 0 ≤ α / 2 * |factor g h γ - 1| by positivity)
  have hj := mul_le_mul_of_nonneg_right (le_abs_self (factor g h γ - 1))
    (show 0 ≤ α / 2 * (S/V) by positivity)
  have he : α * (total true g.J (γ*h*h) / (2*(h*h)^d) * S) =
      α / 2 * factor g h γ * (S / V) := by
    unfold factor V
    have hV := vol_pos g hh
    field_simp
  change α * (_ * S) ≤ α / (2*V) * S + loss g α h γ * n
  rw [he,loss,show α / (2*V) * S = α/2 * (S/V) by ring]
  linarith

lemma short_drop (data : SelfBoundData g α μ r)
    {x : Position d n} (hx : separated x) (a : Fin n → Cell d t) :
    Slice.sameBox g.φ a x ≤ interaction g.φ x := by
  rw [← Slice.same_add_cut _ a]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
  split_ifs with h
  · exact data.repulsive _ (hx i j h.1.ne)
  · exact le_rfl

lemma piece (data : SelfBoundData g α μ r) (hg : 0 < γ) (hh : 1 ≤ h) (h1 : γ*h*h ≤ 1)
    (a : Fin n → Cell d t) {ψ : Sector g n} (hp : g.normalized (cube d (t*(h*h))) ψ)
    {C : ℝ} (hw : Multiplier (cut h h a) 1 C) :
    (μ - loss g α h γ) * n * (mulSmooth ψ hw).mass ≤
      g.energy (g.potential α γ) (mulSmooth ψ hw) := by
  have h0 := zero_lt_one.trans_le hh
  let F := fun b => μ * count a b + α / (2*vol g h) * count a b ^ 2
  let c := α / (2*vol g h) * (∑ b, count a b ^ 2) + loss g α h γ * n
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
    refine le_trans ?_ (match_bound g data.strength h0 hs ha γ)
    linarith [short_drop data hs a, mul_le_mul_of_nonneg_left (attraction g hg hh h1 ha)
      data.strength.le]
  obtain ⟨_,hu⟩ := g.finite_potential α hg
  have he := Slice.local_split g.short hu (grouped hp hw) (region h) F
    (fun σ => (hf σ).mono fun _ hx hne => (hx hne).2)
    (fun z _ => cell_energy data h0 z) c hc
  simp only [F, Finset.sum_add_distrib,← Finset.mul_sum,count_sum,c] at he
  linarith

def error (g : Gas d) (α B h γ : ℝ) :=
  loss g α h γ + g.K * (d * (3 * B ^ 2) / h^2)

theorem trial_energy (data : SelfBoundData g α μ r) (hg : 0 < γ) (hh : 1 ≤ h)
    (h1 : γ*h*h ≤ 1) (ht : 1 ≤ t) (hB : 0 ≤ B)
    (hb : ∀ i : Fin t, ∀ x, |deriv (window h i) x| ≤ B)
    {ψ : Sector g n} (hp : g.normalized (cube d (t*(h*h))) ψ) :
    (μ - error g α B h γ) * n ≤ g.energy (g.potential α γ) ψ := by
  let hw : ∀ a : Fin n → Cell d t, Multiplier (cut h h a) 1 (h⁻¹ * (n * (d * B))) :=
    multiplier (zero_lt_one.trans_le hh) ht hh hB hb
  have hi := Finset.sum_le_sum (s := Finset.univ) fun a _ => piece data hg hh h1 a hp (hw a)
  obtain ⟨_,hu⟩ := g.finite_potential α hg
  obtain ⟨_,hv⟩ := hu.finiteRange
  have hint := pairIntegrable_of_finiteRange hv hu.measurable ψ
    (fun σ => (hp.2.1 σ).mono fun _ hx hne => (hx hne).1)
  have he := squares (d := d) (n := n) h ht hh
  rw [← Finset.mul_sum,sum_mass hw he ψ,hp.1,mul_one,sum_energy g _ hw he ψ hint] at hi
  unfold error
  linarith [mul_le_mul_of_nonneg_left (cost_per_particle ht hh hb h hp hw) g.kinetic_pos.le]

theorem bottom_energy (data : SelfBoundData g α μ r) (hg : 0 < γ) (hh : 1 ≤ h) (h1 : γ*h*h ≤ 1)
    (hB : 0 ≤ B) (hb : ∀ t, ∀ i : Fin t, ∀ x, |deriv (window h i) x| ≤ B) (n : ℕ) :
    (μ - error g α B h γ) * n ≤ g.E α γ n := by
  obtain ⟨_,hu⟩ := g.finite_potential α hg
  have h0 := zero_lt_one.trans_le hh
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨L,hL,ψ,hp,he⟩ := cube_core (strict_trials g) (bounded_approximation g hu) n ε hε
  obtain ⟨t,ht,ht1⟩ := ((tendsto_natCast_atTop_atTop.atTop_mul_const (mul_pos h0 h0)
    |>.eventually (eventually_ge_atTop L)).and (eventually_ge_atTop 1)).exists
  exact (trial_energy data hg hh h1 ht1 hB (hb t) (normalized_mono hp (cube_mono ht))).trans he.le

end QuantumVDW.Wide
