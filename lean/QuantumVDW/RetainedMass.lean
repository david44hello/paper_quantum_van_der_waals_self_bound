module

public import QuantumVDW.SeedBoundary
public import QuantumVDW.DenseGlue

/-!
# The retained particle count controls the boundary
## version 0.10 — 20261226. A deterministic bound on the number of particles, together with packing in each cell, replaces a bound on the volume of filled holes.
-/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace QuantumVDW.Glue
open Kac Corridor GridCut Packing Slice Torus

variable {d n : ℕ} {g : Gas d} {U : Set (Pt d)} {ψ : Sector g n}
  {r ε η h x y A : ℝ}

lemma sum_number (hh : 0 < h) (D : Finset (Site d)) (x : Position d n) :
    (∑ b ∈ D, number h b x) ≤ n := by
  have he := sum_cells hh D x (fun _ => 1)
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at he
  unfold number
  rw [← he]
  exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

lemma sum_population (hh : 0 < h) (hp : g.normalized U ψ) (D : Finset (Site d)) :
    ∑ b ∈ D, population ψ h b ≤ n := by
  unfold population meanPotential
  rw [Finset.sum_comm]
  calc _ ≤ ∑ σ, (n:ℝ) * ∫ x, ‖ψ.val σ x‖^2 := by
          refine Finset.sum_le_sum fun σ _ => ?_
          have hi b := Tensor.integrable_bm ψ (number_bm h b) σ
          rw [← integral_finsetSum _ (fun b _ => hi b),← integral_const_mul]
          refine integral_mono (integrable_finsetSum D fun b _ => hi b)
            ((integrable_norm_sq ψ σ).const_mul _) ?_
          intro z
          dsimp only
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (sum_number hh D z) (sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum,show (∑ σ, ∫ x, ‖ψ.val σ x‖^2) = 1 from hp.1,mul_one]

lemma number_to_edge (hd : 2 ≤ d) (D : Finset (Site d)) (hy : 0 ≤ y) (hA : 0 < A)
    (hx : y ≤ x) (hu : y ≤ A * D.card) :
    y ≤ x ^ ((d:ℝ)⁻¹) * A ^ power d * (boundaryCells D).card := by
  have he := (Real.rpow_le_rpow hy hx (by positivity : (0:ℝ) ≤ (d:ℝ)⁻¹))
  have hf := Real.rpow_le_rpow hy hu (Surface.exponent_pos hd).le
  rw [Real.mul_rpow hA.le (Nat.cast_nonneg _)] at hf
  have hh := inner_boundary hd D
  have h0 := hy.trans hx
  calc y = y^((d:ℝ)⁻¹) * y^power d := by rw [mul_comm]; exact (Surface.rpow_mul_root hd hy).symm
    _ ≤ x^((d:ℝ)⁻¹) * (A^power d * (D.card:ℝ)^power d) :=
      mul_le_mul he hf (by positivity) (by positivity)
    _ ≤ _ := by rw [← mul_assoc]; gcongr

def capacity (d : ℕ) := ((d:ℝ)+3)^d

lemma capacity_pos (d : ℕ) : 0 < capacity d := by unfold capacity; positivity

lemma by_edge (hh : 1 ≤ h) (hp : g.normalized U ψ) (D : Finset (Site d)) :
    (∑ b ∈ D, population ψ h b) / h^d ≤
      (n / h^d) ^ ((d:ℝ)⁻¹) * (capacity d) ^ power d * (boundaryCells D).card := by
  have h0 := zero_lt_one.trans_le hh
  have hs := sum_population h0 hp D
  refine number_to_edge g.dim D
    (div_nonneg (Finset.sum_nonneg fun b _ => (pop_range h0 hp b).1) (by positivity))
    (capacity_pos d) (div_le_div_of_nonneg_right hs (by positivity)) ?_
  rw [Finset.sum_div]
  calc _ ≤ ∑ _b ∈ D, capacity d := by
          refine Finset.sum_le_sum fun b _ => (div_le_iff₀ (by positivity)).mpr ?_
          refine (pop_range h0 hp b).2.trans ?_
          simpa [capacity,cap] using cells_cap hh d 0
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]

variable {Ω : Type} [Fintype Ω] {wave : Ω → Sector g n} {regions : Ω → Set (Pt d)}
    {w : Law Ω} {D : Ω → Finset (Site d)}

def retained (ψ : Ω → Sector g n) (h : ℝ) (w : Law Ω) (D : Ω → Finset (Site d)) :=
  sumSeed w D (fun i => population (ψ i) h)

def surfacePrice (d : ℕ) := 1 / (2 * (capacity d)^power d)

lemma price_positive (d : ℕ) : 0 < surfacePrice d := by
  have hc := capacity_pos d
  unfold surfacePrice
  positivity

theorem edge_bound (hh : 1 ≤ h) (hp : ∀ i, g.normalized (regions i) (wave i)) (hn : 0 < n)
    (hu : (n:ℝ)/2 ≤ retained wave h w D) :
    surfacePrice d * h * (n:ℝ)^power d ≤ h^d * edgeCount w D := by
  have h0 := zero_lt_one.trans_le hh
  let x := (n:ℝ) / h^d
  have hx : 0 < x := by unfold x; positivity
  have hc := capacity_pos d
  have hm : x/2 ≤ x^((d:ℝ)⁻¹) * (capacity d)^power d * edgeCount w D := by
    have he := w.mono (fun i => by_edge hh (hp i) (D i))
    rw [Law.mul] at he
    refine le_trans ?_ he
    have hq : (w.mean fun i => (∑ b ∈ D i, population (wave i) h b) / h^d) =
        retained wave h w D / h^d := by
      simp only [Law.mean,retained,sumSeed,Finset.sum_div,mul_div_assoc]
    rw [hq,show x/2 = (n:ℝ)/2 / h^d by unfold x; ring]
    exact div_le_div_of_nonneg_right hu (by positivity)
  have hw : surfacePrice d * x^power d ≤ edgeCount w D := by
    apply le_of_mul_le_mul_right _ (show 0 < x^((d:ℝ)⁻¹) * (capacity d)^power d by positivity)
    rw [mul_comm (edgeCount w D)]
    refine le_trans (le_of_eq ?_) hm
    have hi : x^power d * x^((d:ℝ)⁻¹) = x := Surface.rpow_mul_root g.dim hx.le
    unfold surfacePrice
    field_simp
    simpa only [one_div] using hi
  calc _ = surfacePrice d * (h^d * x^power d) := by
          unfold x
          rw [scale_power g.dim h0 (by positivity : 0 < (n:ℝ)),mul_assoc]
    _ = h^d * (surfacePrice d * x^power d) := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hw (by positivity)

end QuantumVDW.Glue
