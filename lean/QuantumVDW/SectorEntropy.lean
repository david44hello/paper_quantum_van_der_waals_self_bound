module

public import QuantumVDW.Canonical
public import QuantumVDW.PackingStability

/-!
# Conditioning a finite trial on the number of particles
## version 0.10 — 20261226. The entropy lost is bounded using the number of nonempty sectors allowed by packing.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Mixture

variable {d : ℕ} {g : Gas d} {L : ℝ}

def sectorProb (w : Mixture g L) (j : Fin (w.cutoff+1)) := ∑ ψ ∈ w.family j, w.weight j ψ

lemma sector_nn (w : Mixture g L) (j : Fin (w.cutoff+1)) : 0 ≤ w.sectorProb j :=
  Finset.sum_nonneg (w.nonneg j)

lemma sector_occupied (w : Mixture g L) (j : Fin (w.cutoff+1)) (h : 0 < w.sectorProb j) :
    j.val ≤ packingCount d L := by
  obtain ⟨ψ,hψ,-⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  exact Packing.particles_le_packingCount (w.vectors j ψ hψ)

def conditioned (w : Mixture g L) (j : Fin (w.cutoff+1)) (h : 0 < w.sectorProb j) :
    Canonical g (cube d L) j.val where
  Index := ↥(w.family j)
  wave i := i.val
  p i := w.weight j i.val / w.sectorProb j
  unit i := w.vectors j i.val i.property
  orth i k hn := w.orthogonal j i.val i.property k.val k.property
    (fun he => hn (Subtype.ext he))
  nonneg i := div_nonneg (w.nonneg j _ i.property) h.le
  trace := by
    rw [← Finset.sum_div, Finset.sum_coe_sort]
    exact div_self h.ne'

lemma sector_bound (w : Mixture g L) (v : Pt d → ℝ) (μ M : ℝ)
    (hM : ∀ n, ∀ u : Canonical g (cube d L) n, u.payoff v μ ≤ M)
    (j : Fin (w.cutoff+1)) :
    ∑ ψ ∈ w.family j, (w.weight j ψ * (μ * j.val - g.energy v ψ) +
      g.T * Real.negMulLog (w.weight j ψ)) ≤
      w.sectorProb j * M + g.T * Real.negMulLog (w.sectorProb j) := by
  rcases (w.sector_nn j).eq_or_lt with hz | h
  · have he := (Finset.sum_eq_zero_iff_of_nonneg (w.nonneg j)).mp hz.symm
    rw [← hz]
    simp only [zero_mul,Real.negMulLog_zero,mul_zero,zero_add]
    exact le_of_eq (Finset.sum_eq_zero fun i hi => by simp [he i hi])
  let u := w.conditioned j h
  let p := w.sectorProb j
  have hp (i : ↥(w.family j)) : w.weight j i.val = p * u.p i := (mul_div_cancel₀ _ h.ne').symm
  have hi : p * u.payoff v μ + g.T * Real.negMulLog p ≤
      p * M + g.T * Real.negMulLog p := by gcongr; exact hM j.val u
  refine le_trans (le_of_eq ?_) hi
  rw [← Finset.sum_coe_sort]
  conv_rhs =>
    rhs
    rw [← one_mul (g.T * _),← u.trace]
  rw [Canonical.payoff,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change w.weight j i.val * (μ * j.val - g.energy v i.val) + g.T * _ =
    p * (u.p i * (μ * j.val - g.energy v i.val) + g.T * Real.negMulLog (u.p i)) +
      u.p i * (g.T * Real.negMulLog p)
  rw [hp i,Real.negMulLog_mul]
  ring

lemma entropy_term {p V : ℝ} (hp : 0 < p) (hV : 0 < V) :
    Real.negMulLog p ≤ p * Real.log V + (V⁻¹ - p) := by
  have h := Real.log_le_sub_one_of_pos (div_pos (inv_pos.mpr hV) hp)
  rw [Real.log_div (inv_ne_zero hV.ne') hp.ne', Real.log_inv] at h
  have ht := mul_le_mul_of_nonneg_left h hp.le
  rw [show p * (V⁻¹ / p - 1) = V⁻¹ - p by field_simp] at ht
  rw [Real.negMulLog]
  linarith

theorem sector_entropy (w : Mixture g L) {V : ℝ} (hV : (packingCount d L : ℝ) + 1 ≤ V) :
    ∑ j, Real.negMulLog (w.sectorProb j) ≤ Real.log V := by
  classical
  let s := Finset.univ.filter fun j => 0 < w.sectorProb j
  have hv : 0 < V := lt_of_lt_of_le (by positivity) hV
  have hs : s.card ≤ packingCount d L + 1 := by
    let f : ↥s → Fin (packingCount d L + 1) :=
      fun j => ⟨j.val.val, Nat.lt_succ_of_le (w.sector_occupied _
        (Finset.mem_filter.mp j.property).2)⟩
    have hf : Function.Injective f :=
      fun _ _ he => by
        have hv := congrArg Fin.val he
        exact Subtype.ext (Fin.ext hv)
    simpa using Fintype.card_le_of_injective f hf
  have ht : (∑ j, w.sectorProb j) = 1 := w.trace
  have h1 (j) : Real.negMulLog (w.sectorProb j) ≤
      w.sectorProb j * Real.log V + ((if j ∈ s then V⁻¹ else 0) - w.sectorProb j) := by
    by_cases h : 0 < w.sectorProb j
    · simpa [s,h] using entropy_term h hv
    · have hz := le_antisymm (not_lt.mp h) (w.sector_nn j)
      simp [s,hz]
  refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,← Finset.sum_mul,ht,
    Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,one_mul]
  have hs' : (s.card : ℝ) ≤ V := le_trans (by exact_mod_cast hs) hV
  linarith [(mul_le_mul_of_nonneg_right hs' (inv_nonneg.mpr hv.le)), mul_inv_cancel₀ hv.ne']

theorem grand_upper (w : Mixture g L) (v : Pt d → ℝ) (μ M : ℝ)
    (hM : ∀ n, ∀ u : Canonical g (cube d L) n, u.payoff v μ ≤ M)
    {V : ℝ} (hV : (packingCount d L : ℝ) + 1 ≤ V) :
    w.payoff v μ ≤ M + g.T * Real.log V := by
  have ht : (∑ j, w.sectorProb j) = 1 := w.trace
  have h := Finset.sum_le_sum (s := Finset.univ) fun j _ => w.sector_bound v μ M hM j
  rw [Finset.sum_add_distrib,← Finset.sum_mul, ← Finset.mul_sum,ht,one_mul] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (w.sector_entropy hV) g.temp_nonneg))

end QuantumVDW.Mixture
