module

public import QuantumVDW.Inputs.Modes
public import QuantumVDW.SectorEntropy

/-!
# Entropy of a spectral block
## version 0.10 — 20261226. Apply the canonical variational estimate only to finite truncations, then take their directed limit.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Modes.Block

variable {d n : ℕ} {g : Gas d} {D : Set (Pt d)} {V F : ℝ}

lemma mass_nonneg (b : Block g D n) : 0 ≤ b.mass :=
  ge_of_tendsto b.trace (.of_forall fun _ => Finset.sum_nonneg fun i _ => (b.pos i).le)

def normalized (b : Block g D n) (s : Finset b.Index) (hs : 0 < ∑ i ∈ s, b.p i) :
    Canonical g D n where
  Index := ↥s
  wave i := b.vec i.val
  p i := b.p i.val / ∑ k ∈ s, b.p k
  unit i := b.unit i.val
  orth i j hn := b.orth i.val j.val (fun h => hn (Subtype.ext h))
  nonneg i := div_nonneg (b.pos _).le hs.le
  trace := by
    rw [← Finset.sum_div, Finset.sum_coe_sort]
    exact div_self hs.ne'

lemma finite_bound (b : Block g D n)
    (hf : ∀ w : Canonical g D n, w.payoff g.φ 0 ≤ -F)
    (s : Finset b.Index) (hs : 0 < ∑ i ∈ s, b.p i) :
    g.T * (∑ i ∈ s, Real.negMulLog (b.p i)) ≤
      (∑ i ∈ s, b.p i * g.energy g.φ (b.vec i)) -
        (∑ i ∈ s, b.p i) * F + g.T * Real.negMulLog (∑ i ∈ s, b.p i) := by
  let u := b.normalized s hs
  let q := ∑ i ∈ s, b.p i
  have he (i : ↥s) : b.p i.val = q * u.p i := (mul_div_cancel₀ _ hs.ne').symm
  have hj : g.T * (∑ i ∈ s, Real.negMulLog (b.p i)) -
      (∑ i ∈ s, b.p i * g.energy g.φ (b.vec i)) =
      q * u.payoff g.φ 0 + g.T * Real.negMulLog q := by
    rw [← Finset.sum_coe_sort,← Finset.sum_coe_sort (s := s)]
    conv_rhs =>
      rhs
      rw [← one_mul (g.T * _),← u.trace]
    rw [Canonical.payoff,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change g.T * Real.negMulLog (b.p i.val) - b.p i.val * g.energy g.φ (b.vec i.val) =
      q * (u.p i * (0 * n - g.energy g.φ (b.vec i.val)) + g.T * Real.negMulLog (u.p i)) +
      u.p i * (g.T * Real.negMulLog q)
    rw [he i,Real.negMulLog_mul]
    ring
  have ha := mul_le_mul_of_nonneg_left (hf u) hs.le
  unfold q at hj
  linarith

lemma bound (b : Block g D n) (hV : 0 < V)
    (hf : ∀ u : Canonical g D n, u.payoff g.φ 0 ≤ -F) (s : Finset b.Index) :
    g.T * (∑ i ∈ s, Real.negMulLog (b.p i)) ≤
      b.energy - b.mass * F + g.T * (b.mass * Real.log V + (V⁻¹ - b.mass)) := by
  have ht : Tendsto (fun s : Finset b.Index => ∑ i ∈ s, b.p i) atTop (𝓝 b.mass) := b.trace
  have he : Tendsto (fun s : Finset b.Index => ∑ i ∈ s, b.p i * g.energy g.φ (b.vec i))
      atTop (𝓝 b.energy) := b.form
  refine ge_of_tendsto ((he.sub (ht.mul_const F)).add
    (((ht.mul_const (Real.log V)).add (ht.const_sub V⁻¹)).const_mul g.T)) ?_
  filter_upwards [eventually_ge_atTop s] with t ht
  have hle : (∑ i ∈ s, Real.negMulLog (b.p i)) ≤ ∑ i ∈ t, Real.negMulLog (b.p i) :=
    Finset.sum_le_sum_of_subset_of_nonneg ht
      (fun i _ _ => Real.negMulLog_nonneg (b.pos i).le (b.le_one i))
  refine (mul_le_mul_of_nonneg_left hle g.temp_nonneg).trans ?_
  by_cases h : t.Nonempty
  · have hp := Finset.sum_pos (s := t) (fun i _ => b.pos i) h
    exact (b.finite_bound hf t hp).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (Mixture.entropy_term hp hV) g.temp_nonneg))
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp only [Finset.sum_empty,zero_mul,mul_zero,sub_zero,zero_add]
    exact mul_nonneg g.temp_nonneg (inv_pos.mpr hV).le

lemma empty (b : Block g D n) (h : IsEmpty b.Index) :
    b.mass = 0 ∧ b.energy = 0 := by
  have ht : HasSum b.p 0 := by simp
  have he : HasSum (fun i => b.p i * g.energy g.φ (b.vec i)) 0 := by simp
  exact ⟨b.trace.unique ht,b.form.unique he⟩

end QuantumVDW.Modes.Block
