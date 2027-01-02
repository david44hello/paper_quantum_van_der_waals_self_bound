module

public import Mathlib

/-! # Comparing the two regions with the original Gibbs state

Only a finite law is needed. One can group the outcomes by the number of
particles, the volumes of the two regions, and the number of wall blocks.
All errors and the finite-volume free energies in the comparison are totals.
-/

@[expose] public section

noncomputable section
namespace QuantumVDW

structure Law (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  total : ∑ i, weight i = 1

namespace Law

variable {Ω : Type*} [Fintype Ω]

def mean (w : Law Ω) (f : Ω → ℝ) : ℝ := ∑ i, w.weight i * f i

theorem mono (w : Law Ω) {f g : Ω → ℝ} (hf : ∀ i, f i ≤ g i) : w.mean f ≤ w.mean g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i) (w.nonneg i)

@[simp] theorem constant (w : Law Ω) (x : ℝ) : w.mean (fun _ => x) = x := by
  rw [mean, ← Finset.sum_mul, w.total, one_mul]

theorem nonnegative (w : Law Ω) {f : Ω → ℝ} (hf : ∀ i, 0 ≤ f i) : 0 ≤ w.mean f :=
  Finset.sum_nonneg fun i _ => mul_nonneg (w.nonneg i) (hf i)

theorem add (w : Law Ω) (f g : Ω → ℝ) :
    w.mean (fun i => f i + g i) = w.mean f + w.mean g := by
  simp only [mean, mul_add, Finset.sum_add_distrib]

theorem sub (w : Law Ω) (f g : Ω → ℝ) :
    w.mean (fun i => f i - g i) = w.mean f - w.mean g := by
  simp only [mean, mul_sub, Finset.sum_sub_distrib]

theorem mul (w : Law Ω) (x : ℝ) (f : Ω → ℝ) :
    w.mean (fun i => x * f i) = x * w.mean f := by
  unfold mean
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem abs_mean (w : Law Ω) (f : Ω → ℝ) :
    |w.mean f| ≤ w.mean (fun i => |f i|) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact Finset.sum_le_sum fun i _ => by rw [abs_mul, abs_of_nonneg (w.nonneg i)]

end Law

namespace Comparison

variable {Ω : Type*} [Fintype Ω] {w : Law Ω}
variable {l r ε m : ℝ} {X A B W : Ω → ℝ}

theorem density_error (concentration : w.mean (fun i => |X i - m|) ≤ ε/8)
    (density : w.mean (fun i => |X i - (l*A i + r*B i)|) ≤ ε/8) :
    w.mean (fun i => |m - (l*A i + r*B i)|) ≤ ε/4 := by
  refine (w.mono fun i => abs_sub_le m (X i) (l*A i + r*B i)).trans ?_
  rw [Law.add, show (fun i => |m - X i|) = (fun i => |X i - m|) from
    funext fun _ => abs_sub_comm _ _]
  linarith

theorem both_types (hl : 0 ≤ l) (hm : m ∈ Set.Icc (l+ε) (r-ε))
    (small : r * (1 - w.mean A - w.mean B) ≤ ε/4)
    (fractions : ∀ i, 0 ≤ A i ∧ 0 ≤ B i ∧ A i + B i ≤ 1)
    (err : w.mean (fun i => |m - (l*A i + r*B i)|) ≤ ε/4) :
    ε/2 ≤ (r-l)*w.mean A ∧ ε/2 ≤ (r-l)*w.mean B := by
  have he := (w.abs_mean _).trans err
  rw [Law.sub, Law.constant, Law.add, Law.mul, Law.mul] at he
  have h := w.mono (f := fun i => A i + B i) (g := fun _ => 1) fun i => (fractions i).2.2
  rw [Law.add, Law.constant] at h
  obtain ⟨h1,h2⟩ := abs_le.mp he
  constructor
  · linarith [hm.2]
  · nlinarith [hm.1, mul_nonneg hl (sub_nonneg.mpr h)]

/-- If no wall is present the entire torus has one of the two labels.
Thus an interior limiting density would require many walls. -/
theorem many_walls (hε : 0 < ε) (hm : m ∈ Set.Icc (l+ε) (r-ε))
    (hw : ∀ i, 0 ≤ W i)
    (pure : ∀ i, W i < 1 → (A i = 1 ∧ B i = 0) ∨ (A i = 0 ∧ B i = 1))
    (err : w.mean (fun i => |m - (l*A i + r*B i)|) ≤ ε/4) :
    3/4 ≤ w.mean W := by
  have h : ∀ i, ε ≤ |m - (l*A i + r*B i)| + ε * W i := by
    intro i
    rcases lt_or_ge (W i) 1 with hi | hi
    · have hp := mul_nonneg hε.le (hw i)
      rcases pure i hi with ⟨ha,hb⟩|⟨ha,hb⟩
      · rw [ha,hb,mul_one,mul_zero,add_zero]
        linarith [le_abs_self (m-l), hm.1]
      · rw [ha,hb,mul_zero,mul_one,zero_add]
        linarith [neg_le_abs (m-r), hm.2]
    · nlinarith [abs_nonneg (m - (l*A i + r*B i))]
  have h' := w.mono h
  rw [Law.constant, Law.add, Law.mul] at h'
  apply le_of_mul_le_mul_left _ hε
  linarith

/-- Cancellation of the common pressure and both domain energies.
Here F is minus the total pressure, c the cost per wall block, and
D the complete error for the one bit specifying the type. -/
theorem split_glue {a b F G H c D δ W : ℝ} (hε : 0 < ε) (hlr : l < r)
    (ha : ε/2 ≤ (r-l)*a) (hb : ε/2 ≤ (r-l)*b)
    (hw : 0 ≤ W) (hc : 0 < c) (hD : D ≤ c/4)
    (hδ : δ * (r-l) ≤ c * ε / 8)
    (split : G + H + (1-a-b)*F + c*W - D ≤ F)
    (glueA : 0 < a → a * F ≤ G + δ/a * W)
    (glueB : 0 < b → b * F ≤ H + δ/b * W) : W ≤ 1/2 := by
  have aux (t : ℝ) (ht : ε/2 ≤ (r-l)*t) : 0 < t ∧ δ/t ≤ c/4 := by
    have h : 0 < t := pos_of_mul_pos_right (by linarith : 0 < (r-l)*t) (by linarith)
    refine ⟨h, (div_le_iff₀ h).mpr ?_⟩
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hlr)
    linarith [mul_le_mul_of_nonneg_left ht hc.le]
  obtain ⟨ha0,ha'⟩ := aux a ha
  obtain ⟨hb0,hb'⟩ := aux b hb
  apply le_of_mul_le_mul_left _ hc
  linarith [glueA ha0, glueB hb0, mul_le_mul_of_nonneg_right ha' hw,
    mul_le_mul_of_nonneg_right hb' hw]

/-- The two comparison inequalities of Section 7 imply (7.5). -/
theorem ground_comparison {F G θ P c W e D : ℝ} (hw : 0 ≤ W) (he : e ≤ c/4)
    (split : G + c/2 * W - D ≤ F) (glue : -θ * P ≤ G + e * W) :
    c/4 * W - D ≤ F + θ * P := by
  linarith [mul_le_mul_of_nonneg_right he hw]

end Comparison
end QuantumVDW
