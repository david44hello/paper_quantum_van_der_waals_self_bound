module

public import QuantumVDW.BoardRows
public import QuantumVDW.LowerLimit

/-!
# Letting the board grow
## version 0.10 — 20261226. Pressure is evaluated in the usual Dirichlet cubes. A fixed number of outer layers gives no contribution to the limit.
-/

@[expose] public section
open Set MeasureTheory Filter Topology
noncomputable section
namespace QuantumVDW.Glue
open GridCut Corridor Kac
variable {d m : ℕ} {g : Gas d} {v : Pt d → ℝ} {h μ A H C : ℝ} {F : Site d → ℝ}

lemma pad_ratio (d m : ℕ) : Tendsto
    (fun t : ℕ => ((pad d t m).card:ℝ) / ((t:ℝ)+2*m)^d) atTop (𝓝 0) := by
  have hu := (tendsto_const_nhds (x := (1:ℝ))).sub (bulk_fraction m d)
  rw [sub_self] at hu
  refine hu.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with t ht
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  rw [card_pad,sub_div,div_self (by positivity),div_pow]

lemma row_limit (reg : BoxRegular g v) (hh : 0 < h) (hm : 1 ≤ m) (hc : 0 ≤ C)
    (hF : ∀ k ∉ radiusSet d m, F k = 0)
    (hfin : ∀ q : ℕ, 0 < q →
      (q:ℝ)^d * A + (∑ b : Cell d q, ∑ c : Cell d q, F (index c - index b)) / 2 ≤
        g.tot v μ (q*h) + C * (outside d q + (q:ℝ)^d * H)) :
    A + (∑ k ∈ radiusSet d m, F k) / 2 ≤
      h^d * g.pressure v μ + C * H := by
  let M := C + (∑ k ∈ radiusSet d m, |F k|)/2
  have ht : Tendsto (fun t : ℕ => (t:ℝ) + 2*m) atTop atTop :=
    tendsto_atTop_mono (fun t : ℕ => le_add_of_nonneg_right (show 0 ≤ 2*(m:ℝ) by positivity))
      tendsto_natCast_atTop_atTop
  have hp := ((reg.2 μ).comp (ht.atTop_mul_const hh)).const_mul (h^d)
  have hu := (hp.add (tendsto_const_nhds (x := C*H))).add ((pad_ratio d m).const_mul M)
  rw [mul_zero,add_zero] at hu
  apply ge_of_tendsto hu
  refine .of_forall fun t => ?_
  have hm' : 0 < m := hm
  let q := (t:ℝ) + 2*m
  have hq : 0 < q := by unfold q; positivity
  have h0 := hfin (t+2*m) (by omega)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h0
  have he : h^d * g.boxPressure v μ (q*h) = g.tot v μ (q*h) / q^d := by
    change h^d * (g.tot v μ (q*h) / (q*h)^d) = _
    rw [mul_pow]
    field_simp
  change _ ≤ h^d * g.boxPressure v μ (q*h) + C*H + M * (((pad d t m).card:ℝ) / q^d)
  rw [he,← mul_div_assoc]
  apply le_of_mul_le_mul_right _ (show 0 < q^d by positivity)
  rw [add_mul,add_mul,add_mul,div_mul_cancel₀ _ (by positivity),div_mul_cancel₀ _ (by positivity)]
  have h1 := mul_le_mul_of_nonneg_left (outside_pad d t hm) hc
  have h2 := board_deficit hF t
  unfold M q
  linarith

end QuantumVDW.Glue
