module

public import QuantumVDW.LinkUpper
public import QuantumVDW.SeamBound

/-!
# The sum of the oscillation errors
## version 0.10 — 20261226. The integral gap between the two step functions bounds the total cost over every finite set of displacements.
-/

@[expose] public section
open Set MeasureTheory Filter Topology
noncomputable section
namespace QuantumVDW.Glue
open Corridor Kac Packing
variable {d : ℕ} {g : Gas d} {δ h γ α η r : ℝ}

def oscillation (g : Gas d) (δ : ℝ) := total true g.J δ - total false g.J δ

lemma step_le (g : Gas d) (hd : 0 < δ) (x : Pt d) :
    step false g.J δ x ≤ step true g.J δ x := by
  obtain ⟨y,hy⟩ := band_nonempty hd (idx δ x)
  exact (edge_compare g.long hy).1.trans (edge_compare g.long hy).2

lemma oscillation_limit (g : Gas d) : Tendsto (oscillation g) (𝓝[>] 0) (𝓝 0) := by
  simpa only [sub_self,show oscillation g = fun δ => total true g.J δ - total false g.J δ from rfl,total] using (step_limit g.long true).sub (step_limit g.long false)

lemma sum_oscillation (g : Gas d) (hd : 0 < δ) (h1 : δ ≤ 1) (S : Finset (Site d)) :
    (∑ k ∈ S, (weight true g.J δ (-k) - weight false g.J δ (-k))) ≤ oscillation g δ := by
  let f := fun k : ↥S => -k.val
  have hi : Function.Injective f := fun _ _ he => Subtype.ext (neg_injective he)
  let V := ⋃ k, box δ (f k)
  have hT := step_int g.long hd h1 true
  have hF := step_int g.long hd h1 false
  rw [← Finset.sum_coe_sort,Finset.sum_sub_distrib]
  change (∑ k, weight true g.J δ (f k)) - (∑ k, weight false g.J δ (f k)) ≤ _
  rw [tile_sum f hi g.long hd h1,tile_sum f hi g.long hd h1,oscillation,total,total,
    ← integral_sub hT hF,← integral_sub (hT.integrableOn (s := V)) (hF.integrableOn (s := V))]
  refine setIntegral_le_integral (hT.sub hF) ?_
  exact .of_forall fun x => sub_nonneg.mpr (step_le g hd x)

lemma sum_factor (g : Gas d) (ha : 0 < α) (hg : 0 < γ) (hh : 0 < h)
    (h1 : γ*h ≤ 1) (S : Finset (Site d)) :
    (∑ k ∈ S, linkFactor g α γ h k) ≤ α / h^d := by
  simp only [linkFactor,← Finset.mul_sum,← Finset.sum_div]
  rw [← Finset.sum_coe_sort]
  have he := (tile_le (fun k : ↥S => -k.val) (fun _ _ he => Subtype.ext (neg_injective he))
    g.long (mul_pos hg hh) h1 false).trans (total_lower_le g (mul_pos hg hh) h1)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right ha.le he) (by positivity)

lemma sum_spread (g : Gas d) (ha : 0 < α) (hg : 0 < γ) (hh : 0 < h)
    (h1 : γ*h ≤ 1) (S : Finset (Site d)) :
    (∑ k ∈ S, spread g α γ h k) ≤ α * (oscillation g (γ*h) / h^d) := by
  simp only [spread,highFactor,linkFactor,← mul_sub,← sub_div,← Finset.mul_sum,← Finset.sum_div]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (sum_oscillation g (mul_pos hg hh) h1 S) (by positivity)) ha.le

def cap (d : ℕ) (r : ℝ) := ((d:ℝ)+3)^d + |r|

lemma cap_pos (d : ℕ) (r : ℝ) : 0 < cap d r := by unfold cap; positivity

lemma cells_cap (hh : 1 ≤ h) (d : ℕ) (r : ℝ) :
    cellCount d h + |r| * h^d ≤ cap d r * h^d := by
  have hp := zero_lt_one.trans_le hh
  rw [cellCount,cap,add_mul _ |r|,← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (by positivity) (by linarith) _) le_rfl

def linkError (g : Gas d) (α γ h r η : ℝ) (k : Site d) :=
  linkFactor g α γ h k * (η*h^d)^2 + spread g α γ h k * cellCount d h ^ 2 +
    2*linkFactor g α γ h k*(cap d r * h^d)*(η*h^d)

def smallError (g : Gas d) (α δ r η : ℝ) :=
  α * (η^2 + 2*cap d r*η + oscillation g δ*(cap d r)^2)

theorem error_total (g : Gas d) (ha : 0 < α) (hg : 0 < γ) (hh : 1 ≤ h)
    (h1 : γ*h ≤ 1) (r : ℝ) (he : 0 < η) (S : Finset (Site d)) :
    (∑ k ∈ S, linkError g α γ h r η k) ≤ smallError g α (γ*h) r η * h^d := by
  have hp := zero_lt_one.trans_le hh
  have hc := cap_pos d r
  have hb : cellCount d h ≤ cap d r * h^d :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ |r| * h^d)).trans (cells_cap hh d r)
  have hs : 0 ≤ ∑ k ∈ S, spread g α γ h k :=
    Finset.sum_nonneg fun k _ => sub_nonneg.mpr (factors g ha hg hp k).2
  have h2 := mul_le_mul (sum_spread g ha hg hp h1 S)
    (pow_le_pow_left₀ (cellCount_nonneg hp.le) hb 2) (sq_nonneg _) (hs.trans (sum_spread g ha hg hp h1 S))
  have h3 := sum_factor g ha hg hp h1 S
  simp only [linkError,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum]
  refine le_trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_right h3 (sq_nonneg _)) h2)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h3 (by norm_num : (0:ℝ) ≤ 2)) (by positivity)) (by positivity))) ?_
  unfold smallError
  apply le_of_eq
  field_simp
  ring

end QuantumVDW.Glue
