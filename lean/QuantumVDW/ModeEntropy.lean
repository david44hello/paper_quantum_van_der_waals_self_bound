module

public import QuantumVDW.BlockEntropy

/-!
# Entropy bound summed over occupied particle numbers
## version 0.10 — 20261226. The occupation entropy is paid once per mode, irrespective of the total number of particles.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Modes

variable {d n : ℕ} {g : Gas d} {Z : Type} [Fintype Z] [DecidableEq Z]
  {D : Z → Set (Pt d)} {w : State g n D} {V : ℝ} {M : ℕ}

def cost (w : State g n D) (F : ℕ → ℝ) (z : Z) :=
  ∑ i, w.p i * ∑ a, (localEnergy g a z (w.vec i a) - (w.vec i a).mass * F (number a z))

lemma trace_one (r : Reductions w) (z : Z) : ∑ k, (r.part z k).mass = 1 := by
  simpa only [mul_one,w.mass,w.trace] using r.law z (fun _ => 1)

lemma truncated_sum (r : Reductions w) (z : Z) (F : ℕ → ℝ)
    (hM : ∀ k, ∀ ψ : Sector g k, g.normalized (D z) ψ → k ≤ M)
    (hV : (M:ℝ)+1 ≤ V)
    (hf : ∀ k, ∀ u : Canonical g (D z) k, u.payoff g.φ 0 ≤ -F k)
    (s : ∀ k, Finset (r.part z k).Index) :
    g.T * (∑ k, ∑ i ∈ s k, Real.negMulLog ((r.part z k).p i)) ≤
      cost w F z + g.T * Real.log V := by
  classical
  have hv : 0 < V := lt_of_lt_of_le (by positivity) hV
  let A := Finset.univ.filter fun k : Fin (n+1) => k.val ≤ M
  have hA : A.card ≤ M + 1 := by
    let f : ↥A → Fin (M+1) := fun i => ⟨i.val.val,Nat.lt_succ_of_le (Finset.mem_filter.mp i.property).2⟩
    have hf' : Function.Injective f := fun _ _ he => by
      have hj := congrArg Fin.val he
      exact Subtype.ext (Fin.ext hj)
    simpa using Fintype.card_le_of_injective f hf'
  have he (k : Fin (n+1)) :
      g.T * (∑ i ∈ s k, Real.negMulLog ((r.part z k).p i)) ≤
      (r.part z k).energy - (r.part z k).mass * F k.val + g.T *
        ((r.part z k).mass * Real.log V + ((if k ∈ A then V⁻¹ else 0) - (r.part z k).mass)) := by
    by_cases hk : k ∈ A
    · rw [ite_eq_left hk]
      exact (r.part z k).bound hv (hf _) _
    · have hem : IsEmpty (r.part z k).Index := ⟨fun i => hk
        (Finset.mem_filter.mpr ⟨Finset.mem_univ k,hM _ _ ((r.part z k).unit i)⟩)⟩
      obtain ⟨h1,h2⟩ := (r.part z k).empty hem
      have hs : s k = ∅ := Finset.eq_empty_of_forall_notMem fun i _ => isEmptyElim i
      simp [hs,hk,h1,h2]
  have hb := Finset.sum_le_sum (s := Finset.univ) fun k _ => he k
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_sub_distrib,Finset.sum_ite_mem,
    Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,trace_one,one_mul,r.localForm,r.law] at hb
  have hcard : (A.card:ℝ) * V⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv,div_le_one hv]
    exact le_trans (by exact_mod_cast hA) hV
  unfold cost
  simp only [Finset.sum_sub_distrib,mul_sub]
  linarith [mul_le_mul_of_nonneg_left hcard g.temp_nonneg]

theorem entropy_budget (r : Reductions w) (hs : SubadditiveEntropy w r) (F : ℕ → ℝ)
    (hT : 0 < g.T)
    (hM : ∀ z k, ∀ ψ : Sector g k, g.normalized (D z) ψ → k ≤ M)
    (hV : (M:ℝ)+1 ≤ V)
    (hf : ∀ z k, ∀ u : Canonical g (D z) k, u.payoff g.φ 0 ≤ -F k) :
    g.T * (∑ i, Real.negMulLog (w.p i)) ≤ (∑ z, cost w F z) + Fintype.card Z * (g.T * Real.log V) := by
  rw [← le_div_iff₀' hT]
  apply le_of_forall_lt_imp_le_of_dense
  intro e he
  obtain ⟨s,h⟩ := hs e he
  rw [le_div_iff₀' hT]
  refine (mul_le_mul_of_nonneg_left h hT.le).trans ?_
  have hb := Finset.sum_le_sum (s := Finset.univ) fun z _ =>
    truncated_sum r z F (hM z) hV (hf z) (s z)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hb
  exact hb

end QuantumVDW.Modes
