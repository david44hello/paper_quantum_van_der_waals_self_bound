module

public import QuantumVDW.WideWindow
public import QuantumVDW.ReferenceCell

/-!
# Reference estimates after dilation
## version 0.10 — 20261226. A block has pitch h squared, overlap h and an extra unit of room at each end.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Wide
open GridCut Kac Packing

variable {d n t : ℕ} {g : Gas d} {α γ μ r h : ℝ}

def side (h : ℝ) := h * (h+1) + 2
def vol (g : Gas d) (h : ℝ) := (side h + g.r)^d
def region (h : ℝ) (b : Cell d t) := {x : Pt d | Fits h b (h⁻¹ • x)}
def move (h : ℝ) (b : Cell d t) : Pt d := fun j => 1 - (b j).val * (h*h)

lemma side_pos (hh : 0 < h) : 0 < side h := by unfold side; positivity

lemma vol_pos (g : Gas d) (hh : 0 < h) : 0 < vol g h := by
  have hr := zero_le_one.trans g.short.one_le
  have hs := side_pos hh
  unfold vol
  positivity

lemma inside (hh : 0 < h) (b : Cell d t) :
    translated (region h b) (move h b) ⊆ cube d (side h) := by
  intro x hx i _
  have ht : Fits h b (h⁻¹ • (x - move h b)) := hx
  have he := ht i
  simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,move,inv_mul_eq_div,
    le_div_iff₀ hh,div_le_iff₀ hh] at he
  unfold side
  constructor <;> linarith [he.1,he.2]

theorem cell_energy (data : SelfBoundData g α μ r) (hh : 0 < h) (b : Cell d t)
    {ψ : Sector g n} (hp : g.normalized (region h b) ψ) :
    μ * n + α / (2 * vol g h) * (n:ℝ)^2 ≤ g.energy g.φ ψ := by
  have hu := normalized_mono (normalized_shift hp (move h b)) (inside hh b)
  have th : Published.ThermalReference g := fun h => False.elim (data.temp.not_gt h)
  have lim : Published.ThermalLimit g := fun h => False.elim (data.temp.not_gt h)
  have hz := ratio_pressure_zero (ground_reference g data.temp)
    (show MinimumRatio g.reference α μ from data.minimum)
  have hb := canonical_bound th lim data.strength.le μ (side_pos hh) (Canonical.pure hu)
  rw [Canonical.pure_payoff,energy_shift,hz,zero_mul] at hb
  unfold vol
  linarith

lemma capacity {x : Position d n} (hx : separated x) (hh : 0 < h)
    {a : Fin n → Cell d t} (ha : ∀ i, x i ∈ region h (a i)) (b : Cell d t) (g : Gas d) :
    count a b ≤ closePacking d * vol g h := by
  let ι := ↥(Slice.fiber a b)
  let y : ι → Pt d := fun i => x i.val + move h b
  have h1 : ∀ i j, i ≠ j → 1 ≤ eucl (y i - y j) := by
    intro i j hij
    simpa [y] using hx i.val j.val (fun he => hij (Subtype.ext he))
  have h2 (i : ι) : y i ∈ cube d (side h) := by
    apply inside hh b
    have he : a i.val = b := (Finset.mem_filter.mp i.property).2
    change x i.val + move h b - move h b ∈ region h b
    rw [add_sub_cancel_right]
    simpa only [he] using ha i.val
  have h3 : (Slice.fiber a b).card ≤ packingCount d (side h) := by
    simpa [ι] using card_le_packingCount y h1 h2
  have hs := side_pos hh
  refine (le_trans (show count a b ≤ (packingCount d (side h) : ℝ) from by
    unfold count; exact_mod_cast h3) (packingCount_le_closePacking hs)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl g.short.one_le) d) (closePacking_pos d).le

lemma count_squares {x : Position d n} (hx : separated x) (hh : 0 < h)
    {a : Fin n → Cell d t} (ha : ∀ i, x i ∈ region h (a i)) (g : Gas d) :
    (∑ b, count a b ^ 2) ≤ closePacking d * vol g h * n := by
  calc _ ≤ ∑ b, closePacking d * vol g h * count a b :=
        Finset.sum_le_sum fun b _ => by
          rw [sq]
          exact mul_le_mul_of_nonneg_right (capacity hx hh ha b g) (count_nonneg _ _)
    _ = _ := by rw [← Finset.mul_sum,count_sum]

lemma attraction (g : Gas d) (hg : 0 < γ) (hh : 1 ≤ h) (h1 : γ*h*h ≤ 1)
    {x : Position d n} {a : Fin n → Cell d t} (ha : ∀ i, x i ∈ region h (a i)) :
    interaction (scaled g.J γ) x ≤
      total true g.J (γ*h*h) / (2*(h*h)^d) * ∑ b, count a b ^ 2 := by
  have hh0 := zero_lt_one.trans_le hh
  have he : interaction (scaled g.J (γ*h)) (h⁻¹ • x) = h^d * interaction (scaled g.J γ) x := by
    simp only [interaction,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [Pi.smul_apply,Pi.smul_apply,← smul_sub,scaled,scaled,smul_smul,mul_assoc γ,
        mul_inv_cancel₀ hh0.ne',mul_one,mul_pow]
      ring
    · rw [mul_zero]
  have hb := upper (x := h⁻¹ • x) (a := a) g.long (mul_pos hg hh0) hh h1 ha
  rw [he] at hb
  rw [← mul_le_mul_iff_right₀ (by positivity : 0 < h^d)]
  refine hb.trans_eq ?_
  rw [mul_pow]
  field_simp

end QuantumVDW.Wide
