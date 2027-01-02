module

public import QuantumVDW.TorusSplitMain

/-!
# Proposition 5.1 (Splitting): Final Assembly on `TorMeasuredSystem`
## version 0.10 — 20261226. Combines `single_block_lower`, `pair_decomp_z`, `WallLayer.choose_cut`, `tor_wall_price`, `tor_false_labels_pointwise`, `tor_partition_entropy`, and `tor_measurement_cost_pointwise` to prove Proposition 5.1 (`tor_splitting`).
-/

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section

namespace QuantumVDW.TwoPhase
open Torus Glue Corridor Kac GridCut Packing Walls Measurement Truncate _root_.QuantumVDW.Localization

variable {d ν n : ℕ}

lemma measMean_finset_sum {ι : Type*} {g : Gas d} {L D : ℝ} {Z : Type*} [Fintype Z]
    {u : Canonical g (cube d L) n} {Q : Z → Position d n → ℝ} {z : Z}
    (hQ : Outcome (Q z) D) (s : Finset ι) (f : ι → Position d n → ℝ) (hf : ∀ i ∈ s, BM (f i)) :
    measMean u Q z (fun y => ∑ i ∈ s, f i y) = ∑ i ∈ s, measMean u Q z (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold measMean Slice.meanPotential
    simp
  | insert a s ha ih =>
    have heq : (fun y => ∑ i ∈ insert a s, f i y) = fun y => f a y + ∑ i ∈ s, f i y := by
      funext y; exact Finset.sum_insert ha
    rw [heq, measMean_add hQ (hf a (Finset.mem_insert_self a s))
      (BM.sum s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-! ## Step 1: Averaging `pair_decomp_z` + `single_block_lower` over measurement outcomes -/

/-- Combines kinetic splitting, pair decomposition, single-block lower bounds, and
strong subadditivity over any finite measurement `Q` and partition family `P`. -/
lemma payoff_partition_lower {g : Gas d} {β γ h x D C_cor α μ l r τ s ε_pair c C_blk Lc : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hh : g.r + 5 ≤ h) (h1 : γ * h ≤ 1)
    [NeZero ν] (hν : 2 * (⌈1 / (γ * h)⌉₊ + 4) < ν)
    {Z : Type*} [Fintype Z] (u : Canonical g (cube d ((ν : ℝ) * h)) n)
    (Q : Z → Position d n → ℝ) (hD : 0 ≤ D) (hQ : ∀ z, Outcome (Q z) D)
    (hQsum : ∀ y, ∑ z, Q z y = 1)
    (sys : TorMeasuredSystem g β γ h x D u Q hD hQ C_cor)
    (hsb : ∀ z, 0 < measProb u Q z → ∀ b : Block d ν,
      -pv g.reference α μ * h ^ d +
        c * h ^ d * measMean u Q z (fun y => min ((torDensity h b y - l) ^ 2) ((torDensity h b y - r) ^ 2)) -
        (C_blk * (τ + s + 1 / h) + C_cor * (1 + Lc) / h) * h ^ d ≤
      measKin u hD hQ z b + measPhi u Q z b / 2 - g.T * sys.S z {b} -
        x * measNum u Q z b - (β / 2) * h ^ d * measMean u Q z (fun y => (torDensity h b y) ^ 2))
    {β' : Block d ν → ℝ} (hβ'_nn : ∀ k, 0 ≤ β' k) (hβ'_sum : ∑ k, β' k ≤ ε_pair)
    (hβ'_supp : ∀ k, ⌈1 / (γ * h)⌉₊ + 2 < torDist k 0 → β' k = 0)
    (hβ'_bd : ∀ z, 0 < measProb u Q z → ∀ b c : Block d ν, b ≠ c →
      |-measPair (β := β) (γ := γ) u Q z b c -
        h ^ d * (h ^ d * torLowKac g β γ h (c - b)) *
          measMean u Q z (fun y => torDensity h b y * torDensity h c y)| ≤ β' (c - b) * h ^ d)
    (hsp0 : torSpread (ν := ν) g β γ h 0 * (((d : ℝ) + 3) ^ d) ^ 2 * h ^ d ≤ β' 0)
    (P : Z → TorPartition d ν)
    (hpart : ∀ z, 0 < measProb u Q z →
      Disjoint (P z).A0 (P z).A1 ∧ Disjoint (P z).A0 (P z).A2 ∧ Disjoint (P z).A1 (P z).A2 ∧
      (P z).A0 ∪ (P z).A1 ∪ (P z).A2 = Finset.univ ∧
      ∀ b ∈ (P z).A1, ∀ c ∈ (P z).A2, ⌈1 / (γ * h)⌉₊ + 2 < torDist b c) :
    phaseFreeEnergy (β := β) (γ := γ) (x := x) u Q hD hQ sys.S (fun z => (P z).A1) l +
    phaseFreeEnergy (β := β) (γ := γ) (x := x) u Q hD hQ sys.S (fun z => (P z).A2) r -
    pv g.reference α μ * h ^ d * (∑ z, measProb u Q z * (((P z).A0).card : ℝ)) +
    ∑ z, measProb u Q z * (
      c * h ^ d * ∑ b ∈ (P z).A0, measMean u Q z (fun y => min ((torDensity h b y - l) ^ 2) ((torDensity h b y - r) ^ 2)) +
      (1 / 4) * h ^ d * ∑ b ∈ (P z).A0, ∑ c_b ∈ (P z).A0, (h ^ d * torLowKac g β γ h (c_b - b)) *
        measMean u Q z (fun y => (torDensity h b y - torDensity h c_b y) ^ 2) -
      seamLoss (β := β) (γ := γ) u Q l r z (P z)) -
    (C_blk * (τ + s + 1 / h) + C_cor * (1 + Lc) / h + ε_pair) * h ^ d *
      (∑ z, measProb u Q z * (((P z).A0).card : ℝ)) -
    g.K * (∑ i, u.p i * ∑ σ, ∑ j : Fin n, ∑ a : Fin d,
      ∫ y, (∑ z : Z, fderiv ℝ (Q z) y (dir j a) ^ 2 / (4 * Q z y)) * ‖(u.wave i).val σ y‖ ^ 2) -
    g.T * (∑ z, Real.negMulLog (measProb u Q z)) ≤
    -u.payoff (wrapPot g β γ ((ν : ℝ) * h)) x := by
  have hr0 : 0 ≤ g.r := zero_le_one.trans g.short.one_le
  have hh0 : 0 < h := by linarith
  have hprob_nn (z : Z) : 0 ≤ measProb u Q z := measProb_nonneg hQ z
  -- 1. Unfold -u.payoff and apply sum_measKin_le, sum_measPair_eq, sum_measNum_eq, sys.ent_measure
  have hpay_eq : -u.payoff (wrapPot g β γ ((ν : ℝ) * h)) x =
      g.K * (∑ i, u.p i * (u.wave i).kinetic) +
      (∑ i, u.p i * (u.wave i).pair (wrapPot g β γ ((ν : ℝ) * h))) -
      x * (n : ℝ) - g.T * (∑ i, Real.negMulLog (u.p i)) := by
    unfold Canonical.payoff Gas.energy
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : ∑ i, u.p i * (x * (n : ℝ) - (g.K * (u.wave i).kinetic + (u.wave i).pair (wrapPot g β γ ((ν : ℝ) * h)))) =
        x * (n : ℝ) - g.K * (∑ i, u.p i * (u.wave i).kinetic) -
        (∑ i, u.p i * (u.wave i).pair (wrapPot g β γ ((ν : ℝ) * h))) := by
      have hexp : ∀ i, u.p i * (x * (n : ℝ) - (g.K * (u.wave i).kinetic + (u.wave i).pair (wrapPot g β γ ((ν : ℝ) * h)))) =
          u.p i * (x * (n : ℝ)) - g.K * (u.p i * (u.wave i).kinetic) - u.p i * (u.wave i).pair (wrapPot g β γ ((ν : ℝ) * h)) :=
        fun i => by ring
      simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, u.trace, one_mul]
    linarith
  have hkin := sum_measKin_le hh0 hD u Q hQ hQsum
  have hpair := sum_measPair_eq hβ.le hγ hh0 u Q hQ hQsum
  have hnum := sum_measNum_eq hh0 u Q hQ hQsum
  have hent := sys.ent_measure
  -- 2. Per-outcome lower bound (valid for every z : Z)
  have hz_le (z : Z) :
      measProb u Q z * (
        ((∑ b ∈ (P z).A1, measKin u hD hQ z b) - g.T * sys.S z (P z).A1 - x * (∑ b ∈ (P z).A1, measNum u Q z b) +
          (∑ b ∈ (P z).A1, ∑ c_b ∈ (P z).A1, measPair (β := β) (γ := γ) u Q z b c_b) / 2 -
          h ^ d * ∑ b ∈ (P z).A1, ∑ c_b ∈ ((P z).A1)ᶜ, (h ^ d * torLowKac g β γ h (c_b - b)) *
            (l * (measNum u Q z b / h ^ d) - l ^ 2 / 2)) +
        ((∑ b ∈ (P z).A2, measKin u hD hQ z b) - g.T * sys.S z (P z).A2 - x * (∑ b ∈ (P z).A2, measNum u Q z b) +
          (∑ b ∈ (P z).A2, ∑ c_b ∈ (P z).A2, measPair (β := β) (γ := γ) u Q z b c_b) / 2 -
          h ^ d * ∑ b ∈ (P z).A2, ∑ c_b ∈ ((P z).A2)ᶜ, (h ^ d * torLowKac g β γ h (c_b - b)) *
            (r * (measNum u Q z b / h ^ d) - r ^ 2 / 2)) -
        pv g.reference α μ * h ^ d * (((P z).A0).card : ℝ) +
        (c * h ^ d * ∑ b ∈ (P z).A0, measMean u Q z (fun y => min ((torDensity h b y - l) ^ 2) ((torDensity h b y - r) ^ 2)) +
         (1 / 4) * h ^ d * ∑ b ∈ (P z).A0, ∑ c_b ∈ (P z).A0, (h ^ d * torLowKac g β γ h (c_b - b)) *
           measMean u Q z (fun y => (torDensity h b y - torDensity h c_b y) ^ 2) -
         seamLoss (β := β) (γ := γ) u Q l r z (P z)) -
        (C_blk * (τ + s + 1 / h) + C_cor * (1 + Lc) / h + ε_pair) * h ^ d * (((P z).A0).card : ℝ)) ≤
      measProb u Q z * (
        (∑ b : Block d ν, measKin u hD hQ z b) +
        (∑ b : Block d ν, ∑ c_b : Block d ν, measPair (β := β) (γ := γ) u Q z b c_b) / 2 -
        x * (∑ b : Block d ν, measNum u Q z b) -
        g.T * sys.S z Finset.univ) := by
    rcases (hprob_nn z).eq_or_lt with hz0 | hz
    · simp [← hz0]
    · refine mul_le_mul_of_nonneg_left ?_ hz.le
      obtain ⟨hd01, hd02, hd12, hcov, hap⟩ := hpart z hz
      have hsplit (f : Block d ν → ℝ) :
          ∑ b : Block d ν, f b = (∑ b ∈ (P z).A0, f b) + (∑ b ∈ (P z).A1, f b) + (∑ b ∈ (P z).A2, f b) := by
        rw [← hcov, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩), Finset.sum_union hd01]
      have hkin_sp := hsplit (measKin u hD hQ z)
      have hnum_sp := hsplit (measNum u Q z)
      have hssa := mul_le_mul_of_nonneg_left
        (ssa_partition_le (sys.ent_empty z) (sys.ent_nonneg z) (sys.ent_ssa z) hcov) g.temp_nonneg
      have hpd := pair_decomp_z (l := l) (r := r) hβ hγ hh h1 hν u Q hQ hβ'_nn hβ'_sum hβ'_supp hβ'_bd hsp0 hz (P z)
        hd01 hd02 hd12 hcov hap
      have hsb_sum :
          -pv g.reference α μ * h ^ d * (((P z).A0).card : ℝ) +
          c * h ^ d * ∑ b ∈ (P z).A0, measMean u Q z (fun y => min ((torDensity h b y - l) ^ 2) ((torDensity h b y - r) ^ 2)) -
          (C_blk * (τ + s + 1 / h) + C_cor * (1 + Lc) / h) * h ^ d * (((P z).A0).card : ℝ) ≤
          (∑ b ∈ (P z).A0, measKin u hD hQ z b) +
          (∑ b ∈ (P z).A0, (measPhi u Q z b / 2 - (β / 2) * h ^ d * measMean u Q z (fun y => (torDensity h b y) ^ 2))) -
          g.T * (∑ b ∈ (P z).A0, sys.S z {b}) -
          x * (∑ b ∈ (P z).A0, measNum u Q z b) := by
        have hsum := Finset.sum_le_sum fun b (_ : b ∈ (P z).A0) => hsb z hz b
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
        have hc1 : ((P z).A0.card : ℝ) * (-pv g.reference α μ * h ^ d) = -pv g.reference α μ * h ^ d * ((P z).A0.card : ℝ) := by ring
        have hc2 : ((P z).A0.card : ℝ) * ((C_blk * (τ + s + 1 / h) + C_cor * (1 + Lc) / h) * h ^ d) =
            (C_blk * (τ + s + 1 / h) + C_cor * (1 + Lc) / h) * h ^ d * ((P z).A0.card : ℝ) := by ring
        have hc3 : ∑ b ∈ (P z).A0, c * h ^ d * measMean u Q z (fun y => min ((torDensity h b y - l) ^ 2) ((torDensity h b y - r) ^ 2)) =
            c * h ^ d * ∑ b ∈ (P z).A0, measMean u Q z (fun y => min ((torDensity h b y - l) ^ 2) ((torDensity h b y - r) ^ 2)) :=
          (Finset.mul_sum ..).symm
        have hc4 : ∑ b ∈ (P z).A0, g.T * sys.S z {b} = g.T * ∑ b ∈ (P z).A0, sys.S z {b} := (Finset.mul_sum ..).symm
        have hc5 : ∑ b ∈ (P z).A0, x * measNum u Q z b = x * ∑ b ∈ (P z).A0, measNum u Q z b := (Finset.mul_sum ..).symm
        have hrew : ∑ b ∈ (P z).A0, (measPhi u Q z b / 2 - (β / 2) * h ^ d * measMean u Q z (fun y => (torDensity h b y) ^ 2)) =
            (∑ b ∈ (P z).A0, measPhi u Q z b / 2) -
            (∑ b ∈ (P z).A0, (β / 2) * h ^ d * measMean u Q z (fun y => (torDensity h b y) ^ 2)) :=
          Finset.sum_sub_distrib _ _
        linarith [hsum, hc1, hc2, hc3, hc4, hc5, hrew]
      have hnum_dist : x * (∑ b : Block d ν, measNum u Q z b) =
          x * (∑ b ∈ (P z).A0, measNum u Q z b) + x * (∑ b ∈ (P z).A1, measNum u Q z b) + x * (∑ b ∈ (P z).A2, measNum u Q z b) := by
        rw [hnum_sp]; ring
      have hT_dist : g.T * (sys.S z (P z).A1 + sys.S z (P z).A2 + ∑ b ∈ (P z).A0, sys.S z {b}) =
          g.T * sys.S z (P z).A1 + g.T * sys.S z (P z).A2 + g.T * (∑ b ∈ (P z).A0, sys.S z {b}) := by ring
      have herr_dist : (C_blk * (τ + s + 1 / h) + C_cor * (1 + Lc) / h + ε_pair) * h ^ d * (((P z).A0).card : ℝ) =
          (C_blk * (τ + s + 1 / h) + C_cor * (1 + Lc) / h) * h ^ d * (((P z).A0).card : ℝ) +
          ε_pair * h ^ d * (((P z).A0).card : ℝ) := by ring
      linarith [hkin_sp, hnum_sp, hnum_dist, hssa, hT_dist, herr_dist, hpd, hsb_sum]
  have hsum_z := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => hz_le z
  have hlhs_eq : ∑ z : Z, measProb u Q z * (
        ((∑ b ∈ (P z).A1, measKin u hD hQ z b) - g.T * sys.S z (P z).A1 - x * (∑ b ∈ (P z).A1, measNum u Q z b) +
          (∑ b ∈ (P z).A1, ∑ c_b ∈ (P z).A1, measPair (β := β) (γ := γ) u Q z b c_b) / 2 -
          h ^ d * ∑ b ∈ (P z).A1, ∑ c_b ∈ ((P z).A1)ᶜ, (h ^ d * torLowKac g β γ h (c_b - b)) *
            (l * (measNum u Q z b / h ^ d) - l ^ 2 / 2)) +
        ((∑ b ∈ (P z).A2, measKin u hD hQ z b) - g.T * sys.S z (P z).A2 - x * (∑ b ∈ (P z).A2, measNum u Q z b) +
          (∑ b ∈ (P z).A2, ∑ c_b ∈ (P z).A2, measPair (β := β) (γ := γ) u Q z b c_b) / 2 -
          h ^ d * ∑ b ∈ (P z).A2, ∑ c_b ∈ ((P z).A2)ᶜ, (h ^ d * torLowKac g β γ h (c_b - b)) *
            (r * (measNum u Q z b / h ^ d) - r ^ 2 / 2)) -
        pv g.reference α μ * h ^ d * (((P z).A0).card : ℝ) +
        (c * h ^ d * ∑ b ∈ (P z).A0, measMean u Q z (fun y => min ((torDensity h b y - l) ^ 2) ((torDensity h b y - r) ^ 2)) +
         (1 / 4) * h ^ d * ∑ b ∈ (P z).A0, ∑ c_b ∈ (P z).A0, (h ^ d * torLowKac g β γ h (c_b - b)) *
           measMean u Q z (fun y => (torDensity h b y - torDensity h c_b y) ^ 2) -
         seamLoss (β := β) (γ := γ) u Q l r z (P z)) -
        (C_blk * (τ + s + 1 / h) + C_cor * (1 + Lc) / h + ε_pair) * h ^ d * (((P z).A0).card : ℝ)) =
      phaseFreeEnergy (β := β) (γ := γ) (x := x) u Q hD hQ sys.S (fun z => (P z).A1) l +
      phaseFreeEnergy (β := β) (γ := γ) (x := x) u Q hD hQ sys.S (fun z => (P z).A2) r -
      pv g.reference α μ * h ^ d * (∑ z, measProb u Q z * (((P z).A0).card : ℝ)) +
      ∑ z, measProb u Q z * (
        c * h ^ d * ∑ b ∈ (P z).A0, measMean u Q z (fun y => min ((torDensity h b y - l) ^ 2) ((torDensity h b y - r) ^ 2)) +
        (1 / 4) * h ^ d * ∑ b ∈ (P z).A0, ∑ c_b ∈ (P z).A0, (h ^ d * torLowKac g β γ h (c_b - b)) *
          measMean u Q z (fun y => (torDensity h b y - torDensity h c_b y) ^ 2) -
        seamLoss (β := β) (γ := γ) u Q l r z (P z)) -
      (C_blk * (τ + s + 1 / h) + C_cor * (1 + Lc) / h + ε_pair) * h ^ d *
        (∑ z, measProb u Q z * (((P z).A0).card : ℝ)) := by
    let F1 (z : Z) : ℝ :=
      (∑ b ∈ (P z).A1, measKin u hD hQ z b) - g.T * sys.S z (P z).A1 - x * (∑ b ∈ (P z).A1, measNum u Q z b) +
        (∑ b ∈ (P z).A1, ∑ c_b ∈ (P z).A1, measPair (β := β) (γ := γ) u Q z b c_b) / 2 -
        h ^ d * ∑ b ∈ (P z).A1, ∑ c_b ∈ ((P z).A1)ᶜ, (h ^ d * torLowKac g β γ h (c_b - b)) *
          (l * (measNum u Q z b / h ^ d) - l ^ 2 / 2)
    let F2 (z : Z) : ℝ :=
      (∑ b ∈ (P z).A2, measKin u hD hQ z b) - g.T * sys.S z (P z).A2 - x * (∑ b ∈ (P z).A2, measNum u Q z b) +
        (∑ b ∈ (P z).A2, ∑ c_b ∈ (P z).A2, measPair (β := β) (γ := γ) u Q z b c_b) / 2 -
        h ^ d * ∑ b ∈ (P z).A2, ∑ c_b ∈ ((P z).A2)ᶜ, (h ^ d * torLowKac g β γ h (c_b - b)) *
          (r * (measNum u Q z b / h ^ d) - r ^ 2 / 2)
    let F3 (z : Z) : ℝ :=
      c * h ^ d * ∑ b ∈ (P z).A0, measMean u Q z (fun y => min ((torDensity h b y - l) ^ 2) ((torDensity h b y - r) ^ 2)) +
      (1 / 4) * h ^ d * ∑ b ∈ (P z).A0, ∑ c_b ∈ (P z).A0, (h ^ d * torLowKac g β γ h (c_b - b)) *
        measMean u Q z (fun y => (torDensity h b y - torDensity h c_b y) ^ 2) -
      seamLoss (β := β) (γ := γ) u Q l r z (P z)
    let E_c : ℝ := C_blk * (τ + s + 1 / h) + C_cor * (1 + Lc) / h + ε_pair
    have hterm_z (z : Z) :
        measProb u Q z * (F1 z + F2 z - pv g.reference α μ * h ^ d * (((P z).A0).card : ℝ) + F3 z -
          E_c * h ^ d * (((P z).A0).card : ℝ)) =
        measProb u Q z * F1 z + measProb u Q z * F2 z -
          pv g.reference α μ * h ^ d * (measProb u Q z * (((P z).A0).card : ℝ)) +
          measProb u Q z * F3 z - E_c * h ^ d * (measProb u Q z * (((P z).A0).card : ℝ)) := by ring
    change ∑ z : Z, measProb u Q z * (F1 z + F2 z - pv g.reference α μ * h ^ d * (((P z).A0).card : ℝ) + F3 z -
        E_c * h ^ d * (((P z).A0).card : ℝ)) =
      (∑ z : Z, measProb u Q z * F1 z) + (∑ z : Z, measProb u Q z * F2 z) -
      pv g.reference α μ * h ^ d * (∑ z : Z, measProb u Q z * (((P z).A0).card : ℝ)) +
      (∑ z : Z, measProb u Q z * F3 z) -
      E_c * h ^ d * (∑ z : Z, measProb u Q z * (((P z).A0).card : ℝ))
    simp_rw [hterm_z]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hrhs_eq : ∑ z : Z, measProb u Q z * (
        (∑ b : Block d ν, measKin u hD hQ z b) +
        (∑ b : Block d ν, ∑ c_b : Block d ν, measPair (β := β) (γ := γ) u Q z b c_b) / 2 -
        x * (∑ b : Block d ν, measNum u Q z b) -
        g.T * sys.S z Finset.univ) =
      (∑ z : Z, measProb u Q z * ∑ b : Block d ν, measKin u hD hQ z b) +
      (∑ z : Z, measProb u Q z * ((∑ b : Block d ν, ∑ c_b : Block d ν, measPair (β := β) (γ := γ) u Q z b c_b) / 2)) -
      x * (∑ z : Z, measProb u Q z * ∑ b : Block d ν, measNum u Q z b) -
      g.T * (∑ z : Z, measProb u Q z * sys.S z Finset.univ) := by
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hX : ∑ z : Z, measProb u Q z * (x * ∑ b : Block d ν, measNum u Q z b) =
        x * ∑ z : Z, measProb u Q z * ∑ b : Block d ν, measNum u Q z b := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
    have hT : ∑ z : Z, measProb u Q z * (g.T * sys.S z Finset.univ) =
        g.T * ∑ z : Z, measProb u Q z * sys.S z Finset.univ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
    rw [hX, hT]
  rw [hlhs_eq, hrhs_eq, hpair, hnum] at hsum_z
  linarith [hpay_eq, hkin, hent, hsum_z]

/-! ## Step 2: Converting partition expectations to label-law expectations -/

/-- State expectation of a label-dependent observable `Φ y lbl`. -/
def labelMean {g : Gas d} {R_sm h B ζ l r : ℝ} [NeZero ν]
    (u : Canonical g (cube d ((ν : ℝ) * h)) n) (ψ : ℝ → ℝ)
    (Φ : Position d n → (Block d ν → Fin 3) → ℝ) : ℝ :=
  ∑ i, u.p i * ∑ σ, ∫ y,
    (∑ lbl : Block d ν → Fin 3,
      familyProb (labelProb ψ B ζ l r) (fun b => torSmooth R_sm h b y) lbl * Φ y lbl) *
      ‖(u.wave i).val σ y‖ ^ 2

lemma _root_.QuantumVDW.Glue.BM.congr {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : BM f) (h : ∀ x, f x = g x) : BM g := by
  rwa [show g = f from funext fun x => (h x).symm]

lemma familyProb_sum_one [NeZero ν] (ψ : ℝ → ℝ) (B ζ l r : ℝ) (m : Block d ν → ℝ) :
    ∑ lbl : Block d ν → Fin 3, familyProb (labelProb ψ B ζ l r) m lbl = 1 := by
  unfold familyProb
  rw [← Fintype.prod_sum (fun b a => labelProb ψ B ζ l r a (m b))]
  simp [sum_labelProb]

lemma familyProb_torSmooth_bm [NeZero ν] {ψ : ℝ → ℝ} (hψ : IsCutoff ψ)
    {B ζ l r R_sm h : ℝ} (hζ : 0 < ζ) (lbl : Block d ν → Fin 3) :
    BM (fun y : Position d n => familyProb (labelProb ψ B ζ l r) (fun b => torSmooth R_sm h b y) lbl) := by
  have hcont : Continuous (fun y : Position d n => familyProb (labelProb ψ B ζ l r) (fun b => torSmooth R_sm h b y) lbl) := by
    unfold familyProb
    have hprod (s : Finset (Block d ν)) :
        Continuous (fun y : Position d n => ∏ b ∈ s, labelProb ψ B ζ l r (lbl b) (torSmooth R_sm h b y)) := by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.prod_empty]; exact continuous_const
      | insert b s hb ih =>
        simp_rw [Finset.prod_insert hb]
        exact ((contDiff_labelProb (B := B) hψ hζ l r (lbl b)).continuous.comp (torSmooth_smooth R_sm h b).continuous).mul ih
    exact hprod Finset.univ
  refine ⟨hcont.measurable, 1, fun y => ?_⟩
  have hnn : 0 ≤ familyProb (labelProb ψ B ζ l r) (fun b => torSmooth R_sm h b y) lbl :=
    Finset.prod_nonneg fun _ _ => (labelProb_pos _ _ _ _ _ _ _).le
  rw [abs_of_nonneg hnn]
  have htot := familyProb_sum_one (ν := ν) ψ B ζ l r (fun b => torSmooth R_sm h b y)
  rw [← htot]
  exact Finset.single_le_sum (f := fun g => familyProb (labelProb ψ B ζ l r) (fun b => torSmooth R_sm h b y) g)
    (fun g _ => Finset.prod_nonneg fun _ _ => (labelProb_pos _ _ _ _ _ _ _).le) (Finset.mem_univ lbl)

lemma labelMean_mono_ae {g : Gas d} {R_sm h B ζ l r : ℝ} [NeZero ν]
    {ψ : ℝ → ℝ} (hψ : IsCutoff ψ) (hζ : 0 < ζ)
    (u : Canonical g (cube d ((ν : ℝ) * h)) n)
    {Φ₁ Φ₂ : Position d n → (Block d ν → Fin 3) → ℝ}
    (h1 : ∀ lbl, BM (fun y => Φ₁ y lbl)) (h2 : ∀ lbl, BM (fun y => Φ₂ y lbl))
    (hle : ∀ y, separated y → (∀ k, y k ∈ cube d ((ν : ℝ) * h)) → ∀ lbl, Φ₁ y lbl ≤ Φ₂ y lbl) :
    labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ Φ₁ ≤
    labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ Φ₂ := by
  unfold labelMean
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => ?_) (u.nonneg i)
  have hint1 := Tensor.integrable_bm (u.wave i)
    (BM.sum Finset.univ fun lbl _ => (familyProb_torSmooth_bm (B := B) (R_sm := R_sm) (h := h) (l := l) (r := r) hψ hζ lbl).mul (h1 lbl)) σ
  have hint2 := Tensor.integrable_bm (u.wave i)
    (BM.sum Finset.univ fun lbl _ => (familyProb_torSmooth_bm (B := B) (R_sm := R_sm) (h := h) (l := l) (r := r) hψ hζ lbl).mul (h2 lbl)) σ
  refine integral_mono_ae hint1 hint2 ?_
  filter_upwards [(u.unit i).2.1 σ] with y hy
  by_cases h0 : (u.wave i).val σ y = 0
  · simp [h0]
  · obtain ⟨hsep, hcube⟩ := hy h0
    refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun lbl _ => ?_) (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left (hle y hsep hcube lbl)
      (Finset.prod_nonneg fun _ _ => (labelProb_pos _ _ _ _ _ _ _).le)

lemma labelMean_const {g : Gas d} {R_sm h B ζ l r : ℝ} [NeZero ν]
    (u : Canonical g (cube d ((ν : ℝ) * h)) n) (ψ : ℝ → ℝ) (c : ℝ) :
    labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ (fun _ _ => c) = c := by
  unfold labelMean
  have hsum (y : Position d n) : ∑ lbl : Block d ν → Fin 3,
      familyProb (labelProb ψ B ζ l r) (fun b => torSmooth R_sm h b y) lbl * c = c := by
    rw [← Finset.sum_mul, familyProb_sum_one, one_mul]
  simp_rw [hsum, integral_const_mul, ← Finset.mul_sum]
  have hu (i : u.Index) : ∑ σ, ∫ y, ‖(u.wave i).val σ y‖ ^ 2 = 1 := (u.unit i).1
  simp_rw [hu, mul_one, ← Finset.sum_mul, u.trace, one_mul]

lemma labelMean_add {g : Gas d} {R_sm h B ζ l r : ℝ} [NeZero ν]
    {ψ : ℝ → ℝ} (hψ : IsCutoff ψ) (hζ : 0 < ζ)
    (u : Canonical g (cube d ((ν : ℝ) * h)) n)
    {Φ₁ Φ₂ : Position d n → (Block d ν → Fin 3) → ℝ}
    (h1 : ∀ lbl, BM (fun y => Φ₁ y lbl)) (h2 : ∀ lbl, BM (fun y => Φ₂ y lbl)) :
    labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ (fun y lbl => Φ₁ y lbl + Φ₂ y lbl) =
    labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ Φ₁ +
    labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ Φ₂ := by
  unfold labelMean
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_add]; congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hint1 := Tensor.integrable_bm (u.wave i)
    (BM.sum Finset.univ fun lbl _ => (familyProb_torSmooth_bm (B := B) (R_sm := R_sm) (h := h) (l := l) (r := r) hψ hζ lbl).mul (h1 lbl)) σ
  have hint2 := Tensor.integrable_bm (u.wave i)
    (BM.sum Finset.univ fun lbl _ => (familyProb_torSmooth_bm (B := B) (R_sm := R_sm) (h := h) (l := l) (r := r) hψ hζ lbl).mul (h2 lbl)) σ
  rw [← integral_add hint1 hint2]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [mul_add, Finset.sum_add_distrib, add_mul]

lemma labelMean_sub {g : Gas d} {R_sm h B ζ l r : ℝ} [NeZero ν]
    {ψ : ℝ → ℝ} (hψ : IsCutoff ψ) (hζ : 0 < ζ)
    (u : Canonical g (cube d ((ν : ℝ) * h)) n)
    {Φ₁ Φ₂ : Position d n → (Block d ν → Fin 3) → ℝ}
    (h1 : ∀ lbl, BM (fun y => Φ₁ y lbl)) (h2 : ∀ lbl, BM (fun y => Φ₂ y lbl)) :
    labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ (fun y lbl => Φ₁ y lbl - Φ₂ y lbl) =
    labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ Φ₁ -
    labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ Φ₂ := by
  unfold labelMean
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_sub]; congr 1
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hint1 := Tensor.integrable_bm (u.wave i)
    (BM.sum Finset.univ fun lbl _ => (familyProb_torSmooth_bm (B := B) (R_sm := R_sm) (h := h) (l := l) (r := r) hψ hζ lbl).mul (h1 lbl)) σ
  have hint2 := Tensor.integrable_bm (u.wave i)
    (BM.sum Finset.univ fun lbl _ => (familyProb_torSmooth_bm (B := B) (R_sm := R_sm) (h := h) (l := l) (r := r) hψ hζ lbl).mul (h2 lbl)) σ
  rw [← integral_sub hint1 hint2]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [mul_sub, Finset.sum_sub_distrib, sub_mul]

lemma labelMean_const_mul {g : Gas d} {R_sm h B ζ l r : ℝ} [NeZero ν]
    (u : Canonical g (cube d ((ν : ℝ) * h)) n) (ψ : ℝ → ℝ) (c : ℝ)
    (Φ : Position d n → (Block d ν → Fin 3) → ℝ) :
    labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ (fun y lbl => c * Φ y lbl) =
    c * labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ Φ := by
  unfold labelMean
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, mul_comm c (u.p i), mul_assoc]; congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have h1 : ∑ lbl : Block d ν → Fin 3,
      familyProb (labelProb ψ B ζ l r) (fun b => torSmooth R_sm h b y) lbl * (c * Φ y lbl) =
      c * ∑ lbl : Block d ν → Fin 3,
        familyProb (labelProb ψ B ζ l r) (fun b => torSmooth R_sm h b y) lbl * Φ y lbl := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun lbl _ => by ring
  dsimp only; rw [h1]; ring

lemma labelMean_finset_sum {ι : Type*} {g : Gas d} {R_sm h B ζ l r : ℝ} [NeZero ν]
    {ψ : ℝ → ℝ} (hψ : IsCutoff ψ) (hζ : 0 < ζ)
    (u : Canonical g (cube d ((ν : ℝ) * h)) n) (s : Finset ι)
    (Φ : ι → Position d n → (Block d ν → Fin 3) → ℝ)
    (hΦ : ∀ k ∈ s, ∀ lbl, BM (fun y => Φ k y lbl)) :
    labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ (fun y lbl => ∑ k ∈ s, Φ k y lbl) =
    ∑ k ∈ s, labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ (Φ k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [labelMean]
  | insert k s' hk ih =>
    simp_rw [Finset.sum_insert hk]
    rw [labelMean_add hψ hζ u (hΦ k (Finset.mem_insert_self k s'))
      (fun lbl => BM.sum s' fun j hj => hΦ j (Finset.mem_insert_of_mem hj) lbl)]
    rw [ih fun j hj => hΦ j (Finset.mem_insert_of_mem hj)]

open Classical in
/-- Any `∑ P_part, measProb u Q P_part * measMean u Q P_part (F P_part)` for `Q = torPartProb`
equals `labelMean u ψ (fun y lbl => F (buildPartition lbl) y)`! -/
lemma expected_partition_eq_labelMean [NeZero ν] (hd : 2 ≤ d)
    {g : Gas d} {ψ : ℝ → ℝ} {B ζ l r R_sm h D : ℝ}
    (u : Canonical g (cube d ((ν : ℝ) * h)) n)
    {R_w : ℕ} (hRw : 1 ≤ R_w) (N cutD : ℕ)
    (hQ : ∀ P_part, Outcome (torPartProb (ν := ν) (n := n) hd ψ B ζ l r R_sm h hRw N cutD P_part) D)
    (F : TorPartition d ν → Position d n → ℝ) (hF : ∀ P_part, BM (F P_part)) :
    let Q := torPartProb (ν := ν) (n := n) hd ψ B ζ l r R_sm h hRw N cutD
    ∑ P_part : TorPartition d ν, measProb u Q P_part * measMean u Q P_part (F P_part) =
      labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ
        (fun y lbl => F (buildPartition hd lbl hRw N cutD) y) := by
  classical
  intro Q
  have hterm (P_part : TorPartition d ν) :
      measProb u Q P_part * measMean u Q P_part (F P_part) =
      ∑ i, u.p i * ∑ σ, ∫ y, (Q P_part y * F P_part y) * ‖(u.wave i).val σ y‖ ^ 2 := by
    by_cases hz : measProb u Q P_part = 0
    · rw [hz, zero_mul]
      rcases (hQ P_part).pos_or_zero with hpos | hzero
      · exfalso
        have hex_i : ∃ i, 0 < u.p i := by
          by_contra! hall; linarith [Finset.sum_nonpos (s := Finset.univ) fun i _ => hall i, u.trace]
        obtain ⟨i, hi⟩ := hex_i
        have hle := Finset.single_le_sum (f := fun j => u.p j * Slice.meanPotential (u.wave j) (Q P_part))
          (fun j _ => mul_nonneg (u.nonneg j) (Finset.sum_nonneg fun σ _ =>
            integral_nonneg fun y => mul_nonneg (hpos y).le (sq_nonneg _))) (Finset.mem_univ i)
        have h0 : Slice.meanPotential (u.wave i) (Q P_part) = 0 := by
          have hnn : 0 ≤ Slice.meanPotential (u.wave i) (Q P_part) :=
            Finset.sum_nonneg fun σ _ => integral_nonneg fun y => mul_nonneg (hpos y).le (sq_nonneg _)
          change u.p i * Slice.meanPotential (u.wave i) (Q P_part) ≤ measProb u Q P_part at hle
          nlinarith
        have hwave0 (σ) : ∀ᵐ y, (u.wave i).val σ y = 0 := by
          have hσ0 : ∫ y, Q P_part y * ‖(u.wave i).val σ y‖ ^ 2 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun σ' _ => integral_nonneg fun y =>
              mul_nonneg (hpos y).le (sq_nonneg _)).mp h0 σ (Finset.mem_univ σ)
          have hae := (integral_eq_zero_iff_of_nonneg (fun y => mul_nonneg (hpos y).le (sq_nonneg _))
            (Tensor.integrable_bm (u.wave i) (outcome_bm (hQ P_part)) σ)).mp hσ0
          filter_upwards [hae] with y hy
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hy).resolve_left (hpos y).ne'))
        have hmass0 : (u.wave i).mass = 0 := Finset.sum_eq_zero fun σ _ =>
          integral_eq_zero_of_ae (by filter_upwards [hwave0 σ] with y hy; simp [hy])
        linarith [(u.unit i).1]
      · simp only [Q, hzero, zero_mul, integral_zero, Finset.sum_const_zero, mul_zero]
    · unfold measMean Slice.meanPotential
      rw [← mul_assoc, mul_inv_cancel₀ hz, one_mul]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  unfold labelMean
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]; congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← integral_finsetSum _ fun P_part _ =>
    Tensor.integrable_bm (u.wave i) ((outcome_bm (hQ P_part)).mul (hF P_part)) σ]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  rw [← Finset.sum_mul]; congr 1
  have hfiber : ∑ P_part : TorPartition d ν, Q P_part y * F P_part y =
      ∑ P_part : TorPartition d ν, ∑ lbl ∈ Finset.univ.filter (fun lbl => buildPartition hd lbl hRw N cutD = P_part),
        familyProb (labelProb ψ B ζ l r) (fun b => torSmooth R_sm h b y) lbl *
          F (buildPartition hd lbl hRw N cutD) y := by
    refine Finset.sum_congr rfl fun P_part _ => ?_
    unfold Q torPartProb partitionProb
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun lbl hlbl => ?_
    rw [(Finset.mem_filter.mp hlbl).2]
  rw [hfiber, ← Finset.sum_biUnion (fun P₁ _ P₂ _ hne =>
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2))]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext lbl; simp

/-! ## Step 3: Pointwise layer geometry, deep-core price, and seam bound -/

/-- Exact cardinality of a torus `L∞`-ball of radius `s` when `2 * s + 1 < ν`. -/
lemma torBall_card_eq [NeZero ν] {s : ℕ} (hs : 2 * s + 1 < ν) (b : Block d ν) :
    (Finset.univ.filter fun c : Block d ν => torDist c b ≤ s).card = (2 * s + 1) ^ d := by
  let f : Site d → Block d ν := fun t => b + torProj ν t
  have himg : (Finset.univ.filter fun c : Block d ν => torDist c b ≤ s) = (radiusSet d s).image f := by
    ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, mem_radius]
    constructor
    · intro hcb
      obtain ⟨t, htproj, htdist⟩ := exists_lift_dist (torLift b) c
      refine ⟨t - torLift b, fun a => ?_, ?_⟩
      · have h1 := htdist a; rw [torProj_torLift] at h1
        have h2 := torDist_le_iff.mp hcb a
        simp only [Pi.sub_apply]; rw [abs_le]
        have hsym : torCoord (c a - b a) = torCoord (b a - c a) := by rw [← neg_sub, torCoord_neg]
        omega
      · funext a; have := congrFun htproj a
        simp only [f, torProj, Pi.add_apply, Pi.sub_apply] at this ⊢
        rw [← this]; simp [torLift]
    · rintro ⟨t, ht, rfl⟩
      rw [torDist_le_iff]; intro a
      have ha : |t a| ≤ (s : ℤ) := ht a
      have ha_lo := (abs_le.mp ha).1
      have ha_hi := (abs_le.mp ha).2
      have hsub : f t a - b a = ((t a : ℤ) : ZMod ν) := by simp [f, torProj]
      rw [hsub]
      have h1 : torCoord ((t a : ℤ) : ZMod ν) ≤ (t a).natAbs := by
        have hν0 : 0 < ν := NeZero.pos ν
        by_cases h0 : 0 ≤ t a
        · have hlt : (t a).natAbs < ν := by omega
          have heq : ((t a : ℤ) : ZMod ν) = ((t a).natAbs : ZMod ν) := by
            have : t a = ((t a).natAbs : ℤ) := by omega
            conv_lhs => rw [this]
            exact Int.cast_natCast (t a).natAbs
          rw [heq]; unfold torCoord; rw [ZMod.val_natCast_of_lt hlt]; exact min_le_left _ _
        · have hlt : (t a).natAbs < ν := by omega
          have heq : ((t a : ℤ) : ZMod ν) = -((t a).natAbs : ZMod ν) := by
            have : t a = -((t a).natAbs : ℤ) := by omega
            conv_lhs => rw [this]
            rw [Int.cast_neg, Int.cast_natCast]
          rw [heq, torCoord_neg]; unfold torCoord
          rw [ZMod.val_natCast_of_lt hlt]; exact min_le_left _ _
      omega
  rw [himg, Finset.card_image_of_injOn]
  · simp only [radiusSet, Pi.card_Icc, Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1; omega
  · intro t₁ ht1 t₂ ht2 heq
    have h1 := mem_radius.mp ht1; have h2 := mem_radius.mp ht2
    funext a
    have ha := congrFun heq a
    simp only [f, torProj, Pi.add_apply, add_right_inj] at ha
    have hdiv : ((ν : ℤ) ∣ t₁ a - t₂ a) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact sub_eq_zero.mpr ha
    obtain ⟨q, hq⟩ := hdiv
    have ha1 := abs_le.mp (h1 a); have ha2 := abs_le.mp (h2 a)
    have hq0 : q = 0 := by
      by_contra hne
      have hge : (ν : ℤ) ≤ |t₁ a - t₂ a| := by
        rw [hq, abs_mul, abs_of_pos (by exact_mod_cast NeZero.pos ν)]
        have : (1 : ℤ) ≤ |q| := Int.one_le_abs hne
        nlinarith
      have hle : |t₁ a - t₂ a| ≤ 2 * (s : ℤ) := by rw [abs_le]; constructor <;> omega
      omega
    rw [hq0, mul_zero] at hq; omega

lemma sum_union_biUnion {α : Type*} [DecidableEq α] (D : Finset α) (B : ℕ → Finset α)
    (j : ℕ) (f : α → ℝ)
    (h1 : Disjoint D ((Finset.range j).biUnion B))
    (h2 : ((Finset.range j : Finset ℕ) : Set ℕ).PairwiseDisjoint B) :
    ∑ z ∈ D ∪ (Finset.range j).biUnion B, f z =
      (∑ z ∈ D, f z) + ∑ i ∈ Finset.range j, ∑ z ∈ B i, f z := by
  rw [Finset.sum_union h1, Finset.sum_biUnion h2]

set_option maxHeartbeats 800000 in
/-- Pointwise (in `y` and `lbl`) nested-layer inequalities:
(a) `Deep` and `Band 0, ..., Band (M-1)` are pairwise disjoint subsets of `Γ`, and for every `j < M`,
    every `z ∈ Deep ∪ ⋃_{i < j} Band i` has its `R_range`-ball inside `(P j).A0`, so its `torPay` sum
    is bounded by the `A0` single-block + gradient payment;
(b) `∑ i < M, ∑ z ∈ Band i, pay z ≤ C_pay * |Γ|`;
(c) `c_deep * |Γ| - C_f_deep * fΓ ≤ ∑ z ∈ Deep, pay z`;
(d) `seam_j ≤ β * C₂ * (∑ z ∈ Band j, pay z) + β * Cap^2 * fΓ`. -/
lemma pointwise_layers_and_seam [NeZero ν] (hd : 2 ≤ d)
    (g : Gas d) {β γ h δ R_sm l r ζ c b_cn Kb : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hh : g.r + 5 ≤ h) (h1 : γ * h ≤ 1) (hγh : γ * h = δ)
    (hR : 2 * h ≤ R_sm) (hlr : l < r) (hζ : ζ = (r - l) / 16)
    (hc : 0 < c) (hbcn : 0 < b_cn) (hKb : ∀ s, |deriv bump1D s| ≤ Kb)
    {M D0_n J s_lip N : ℕ} (hM : 1 ≤ M) (hD0 : 1 ≤ D0_n)
    (hR_range : ⌈1 / (γ * h)⌉₊ + 2 ≤ D0_n) (hRJ : R_sm / h ≤ (J : ℝ))
    (hs1 : 1 ≤ s_lip) (hsJ : s_lip + J ≤ D0_n)
    (hν_big : 2 * ((5 * M + 2) * D0_n + D0_n) + 4 < ν)
    (h2R_lip : 8 * R_sm + 4 * ((s_lip : ℝ) + 4) * h < (ν : ℝ) * h)
    (hsm_lip_bd : 2 * ((radiusSet d 1).card : ℝ) * (d : ℝ) * Kb * (20 * ((d : ℝ) + 3)) ^ d *
      ((2 + (s_lip : ℝ)) * h / R_sm) ≤ ζ / 8)
    (hpatch : ∀ x x' : Site d, Near J x x' →
      ∃ (K : Finset (Site d)) (lam : ℝ),
        0 ≤ lam ∧ b_cn ≤ lam * K.card ∧
        K ⊆ Walls.cube x (D0 δ) ∧ K ⊆ Walls.cube x' (D0 δ) ∧
        ∀ w ∈ K, lam ≤ h ^ d * linkFactor g β γ h (w - x) ∧
          lam ≤ h ^ d * linkFactor g β γ h (w - x'))
    (y : Position d n) (hy_sep : separated y) (hy_cube : ∀ k, y k ∈ cube d ((ν : ℝ) * h))
    (lbl : Block d ν → Fin 3) :
    let R_w : ℕ := (5 * M + 2) * D0_n
    let hRw : 1 ≤ R_w := Nat.mul_pos (by omega) (by omega)
    let cutD : ℕ → ℕ := fun j => (5 * (M - j) - 2) * D0_n
    let Γ := torVisWall lbl R_w N
    let Deep := Γ.filter fun z => (5 * M + 1) * D0_n < wallDepth Γ z
    let Band : ℕ → Finset (Block d ν) := fun i =>
      Γ.filter fun z => (5 * (M - i) - 4) * D0_n < wallDepth Γ z ∧ wallDepth Γ z ≤ 5 * (M - i) * D0_n
    let u_y : Block d ν → ℝ := fun b => torDensity h b y
    let m_y : Block d ν → ℝ := fun b => torSmooth R_sm h b y
    let pay_y : Block d ν → ℝ := torPay g β γ h l r c u_y
    let fΓ : ℕ := (@Finset.filter (Block d ν) (fun b =>
      (∃ c_b ∈ Γ, torDist b c_b ≤ R_w) ∧ IsFalseLabel ζ l r (m_y b) (lbl b)) (Classical.decPred _) Finset.univ).card
    let M₀ : ℝ := ((d : ℝ) + 3) ^ d
    let Cap : ℝ := M₀ + max |l| |r|
    let c_mid : ℝ := min (c * (ζ / 4) ^ 2) (b_cn * (ζ / 2) ^ 2 / 8)
    let C₂ : ℝ := max (1 / c) (8 * Cap ^ 2 / (b_cn * ζ ^ 2))
    let C_pay : ℝ := c * Cap ^ 2 + (1 / 4) * β * (2 * M₀) ^ 2
    -- (a) Payment inside A0(j)
    (∀ j < M,
      let P_j := buildPartition hd lbl hRw N (cutD j)
      (∑ z ∈ Deep, pay_y z) + (∑ i ∈ Finset.range j, ∑ z ∈ Band i, pay_y z) ≤
        c * ∑ b ∈ P_j.A0, min ((u_y b - l) ^ 2) ((u_y b - r) ^ 2) +
        (1 / 4) * ∑ b ∈ P_j.A0, ∑ c_b ∈ P_j.A0, (h ^ d * torLowKac g β γ h (c_b - b)) * (u_y b - u_y c_b) ^ 2) ∧
    -- (b) Total Band payment ≤ C_pay * |Γ|
    (∑ i ∈ Finset.range M, ∑ z ∈ Band i, pay_y z ≤ C_pay * (Γ.card : ℝ)) ∧
    -- (c) Deep price from tor_wall_price
    ((c_mid / 2) * ((2 * s_lip + 1 : ℕ) : ℝ) ^ d / ((2 * (R_w + D0_n) + 1 : ℕ) : ℝ) ^ d * (Γ.card : ℝ) -
      (c_mid / 2) * ((2 * s_lip + 1 : ℕ) : ℝ) ^ d * ((2 * R_w + 1 : ℕ) : ℝ) ^ d /
        ((2 * (R_w + D0_n) + 1 : ℕ) : ℝ) ^ d * (fΓ : ℝ) ≤
      ∑ z ∈ Deep, pay_y z) ∧
    -- (d) Seam upper bound for every j < M
    (∀ j < M,
      let P_j := buildPartition hd lbl hRw N (cutD j)
      ∑ b ∈ P_j.A1, ∑ c_b ∈ P_j.A0, (h ^ d * torLowKac g β γ h (c_b - b)) *
        (((u_y b - l) ^ 2 + (u_y c_b - l) ^ 2) / 2) +
      ∑ b ∈ P_j.A2, ∑ c_b ∈ P_j.A0, (h ^ d * torLowKac g β γ h (c_b - b)) *
        (((u_y b - r) ^ 2 + (u_y c_b - r) ^ 2) / 2) ≤
      β * C₂ * (∑ z ∈ Band j, pay_y z) + β * Cap ^ 2 * (fΓ : ℝ)) := by
  intro R_w hRw cutD Γ Deep Band u_y m_y pay_y fΓ M₀ Cap c_mid C₂ C_pay
  have hr0 : 0 ≤ g.r := zero_le_one.trans g.short.one_le
  classical
  have hh1 : 1 ≤ h := by linarith
  have hh0 : 0 < h := zero_lt_one.trans_le hh1
  have hhd_pos : 0 < h ^ d := pow_pos hh0 d
  have hR0 : 0 < R_sm := by linarith
  have hζ0 : 0 < ζ := by linarith
  have h2R : 2 * R_sm < (ν : ℝ) * h := by
    have : 0 ≤ 4 * ((s_lip : ℝ) + 4) * h := by positivity
    linarith
  have hDν : 2 * D0 δ + 2 < ν := by
    have : D0 δ ≤ D0_n := by unfold D0; rw [← hγh]; exact hR_range
    omega
  have hν_kac : 2 * (⌈1 / (γ * h)⌉₊ + 4) < ν := by omega
  let jK (k : Block d ν) : ℝ := h ^ d * torLowKac g β γ h k
  have hjK_nn (k : Block d ν) : 0 ≤ jK k := mul_nonneg hhd_pos.le (torLowKac_nonneg g hβ hγ hh0 k)
  have hjK_symm (k : Block d ν) : jK (-k) = jK k := by simp [jK, torLowKac_symm g hβ hγ hh0 hν_kac]
  have hjK_sum : ∑ k : Block d ν, jK k ≤ β := torLowKac_sum_le g hβ hγ hh0 h1
  have hpay_nn (b : Block d ν) : 0 ≤ pay_y b := torPay_nonneg g hβ hγ hh0 hc.le u_y b
  -- Density bounds: 0 ≤ u_y b ≤ M₀, |u_y b - ρ| ≤ Cap for ρ ∈ {l, r}
  have hu_nn (b : Block d ν) : 0 ≤ u_y b := div_nonneg (Nat.cast_nonneg _) hhd_pos.le
  have hu_le (b : Block d ν) : u_y b ≤ M₀ := by
    unfold u_y torDensity M₀
    rw [div_le_iff₀ hhd_pos]
    have hocc : ((occupants h (torLift b) y).card : ℝ) ≤ cellCount d h :=
      card_le_cellCount hy_sep _ (fun a => h * ((torLift b a : ℤ) : ℝ)) hh0.le fun i hi a => by
        have := (mem_selected.mp hi) a (mem_univ _); exact ⟨this.1, this.2.le⟩
    have hc1 : cellCount d h ≤ ((d : ℝ) + 3) ^ d * h ^ d := by
      unfold cellCount; rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) d
    exact hocc.trans hc1
  have hu_cap (b : Block d ν) (ρ : ℝ) (hρ : ρ = l ∨ ρ = r) : |u_y b - ρ| ≤ Cap := by
    have hρm : |ρ| ≤ max |l| |r| := by rcases hρ with rfl | rfl; exact le_max_left _ _; exact le_max_right _ _
    exact (abs_sub _ _).trans (add_le_add (by rw [abs_of_nonneg (hu_nn b)]; exact hu_le b) hρm)
  -- Smooth closeness and Lipschitz bounds for m_y
  have hm_close (b : Block d ν) : |m_y b - torAvg R_sm h u_y b| ≤ ζ / 8 := by
    have hcl := torSmooth_close hR hh1 h2R hKb hy_sep hy_cube b
    have h1s : (1 : ℝ) ≤ 2 * (2 + (s_lip : ℝ)) := by
      have : (0 : ℝ) ≤ (s_lip : ℝ) := Nat.cast_nonneg _; linarith
    have hfac : ((radiusSet d 1).card : ℝ) * (d : ℝ) * Kb * (20 * ((d : ℝ) + 3)) ^ d * (h / R_sm) ≤
        2 * ((radiusSet d 1).card : ℝ) * (d : ℝ) * Kb * (20 * ((d : ℝ) + 3)) ^ d *
          ((2 + (s_lip : ℝ)) * h / R_sm) := by
      have hKb0 : 0 ≤ Kb := (abs_nonneg _).trans (hKb 0)
      have hnn : 0 ≤ ((radiusSet d 1).card : ℝ) * (d : ℝ) * Kb * (20 * ((d : ℝ) + 3)) ^ d * (h / R_sm) := by positivity
      calc _ = 1 * (((radiusSet d 1).card : ℝ) * (d : ℝ) * Kb * (20 * ((d : ℝ) + 3)) ^ d * (h / R_sm)) := (one_mul _).symm
        _ ≤ (2 * (2 + (s_lip : ℝ))) * (((radiusSet d 1).card : ℝ) * (d : ℝ) * Kb * (20 * ((d : ℝ) + 3)) ^ d * (h / R_sm)) :=
            mul_le_mul_of_nonneg_right h1s hnn
        _ = _ := by ring
    exact hcl.trans (hfac.trans hsm_lip_bd)
  have hm_lip (b c_b : Block d ν) (hbc : torDist b c_b ≤ s_lip) : |m_y b - m_y c_b| ≤ ζ / 8 :=
    (torSmooth_lip hR hh1 hKb hy_sep hy_cube hbc h2R_lip).trans hsm_lip_bd
  have hm_step (b c_b : Block d ν) (hnb : TorNb b c_b) : |m_y b - m_y c_b| ≤ ζ / 8 :=
    hm_lip b c_b (hnb.2.trans hs1)
  have hvar (b : Block d ν) : (u_y b - torAvg R_sm h u_y b) ^ 2 ≤
      (8 / b_cn) * (pay_y b + torAvg R_sm h pay_y b) :=
    tor_avg_sq_le g hβ hγ hh0 hR0 hc.le hbcn h2R hRJ hDν hpatch u_y b
  -- Pairwise disjointness of Deep and Band i (i < M)
  have hdisj_Band (i₁ i₂ : ℕ) (hi₁ : i₁ < M) (hi₂ : i₂ < M) (hne : i₁ ≠ i₂) : Disjoint (Band i₁) (Band i₂) := by
    refine Finset.disjoint_left.mpr fun z h1 h2 => ?_
    have d1 := (Finset.mem_filter.mp h1).2
    have d2 := (Finset.mem_filter.mp h2).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 5 * (M - i₂) ≤ 5 * (M - i₁) - 4 := by omega
      have : 5 * (M - i₂) * D0_n ≤ (5 * (M - i₁) - 4) * D0_n := Nat.mul_le_mul_right D0_n this
      omega
    · have : 5 * (M - i₁) ≤ 5 * (M - i₂) - 4 := by omega
      have : 5 * (M - i₁) * D0_n ≤ (5 * (M - i₂) - 4) * D0_n := Nat.mul_le_mul_right D0_n this
      omega
  have hdisj_Deep (i : ℕ) (hi : i < M) : Disjoint Deep (Band i) := by
    refine Finset.disjoint_left.mpr fun z h1 h2 => ?_
    have d1 := (Finset.mem_filter.mp h1).2
    have d2 := (Finset.mem_filter.mp h2).2
    have : 5 * (M - i) ≤ 5 * M + 1 := by omega
    have : 5 * (M - i) * D0_n ≤ (5 * M + 1) * D0_n := Nat.mul_le_mul_right D0_n this
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  -- Part (a): Deep ∪ ⋃_{i < j} Band i sits strictly inside A0(j) with full R_range-ball in A0(j)
  · intro j hj P_j
    let S : Finset (Block d ν) := Deep ∪ (Finset.range j).biUnion Band
    have hdisj_S : Disjoint Deep ((Finset.range j).biUnion Band) :=
      Finset.disjoint_right.mpr fun z hz hD => by
        obtain ⟨i, hi, hzB⟩ := Finset.mem_biUnion.mp hz
        exact Finset.disjoint_left.mp (hdisj_Deep i ((Finset.mem_range.mp hi).trans hj)) hD hzB
    have hdisj_range : ((Finset.range j : Finset ℕ) : Set ℕ).PairwiseDisjoint Band := fun i₁ hi₁ i₂ hi₂ hne =>
      hdisj_Band i₁ i₂ ((Finset.mem_range.mp hi₁).trans hj) ((Finset.mem_range.mp hi₂).trans hj) hne
    have hsum_S : ∑ z ∈ S, pay_y z = (∑ z ∈ Deep, pay_y z) + ∑ i ∈ Finset.range j, ∑ z ∈ Band i, pay_y z :=
      sum_union_biUnion Deep Band j pay_y hdisj_S hdisj_range
    have hS_A0 : ∀ z ∈ S, ∀ w : Block d ν, torDist z w ≤ D0_n → w ∈ P_j.A0 := by
      intro z hz w hzw
      have hz_dep : cutD j + D0_n < wallDepth Γ z := by
        rcases Finset.mem_union.mp hz with hD | hB
        · have h1 := (Finset.mem_filter.mp hD).2
          have h2 : (5 * (M - j) - 2) + 1 ≤ 5 * M + 1 := by omega
          have h3 : ((5 * (M - j) - 2) + 1) * D0_n ≤ (5 * M + 1) * D0_n := Nat.mul_le_mul_right D0_n h2
          unfold cutD; linarith
        · obtain ⟨i, hi, hzB⟩ := Finset.mem_biUnion.mp hB
          have hij : i < j := Finset.mem_range.mp hi
          have h1 := (Finset.mem_filter.mp hzB).2.1
          have h2 : (5 * (M - j) - 2) + 1 ≤ 5 * (M - i) - 4 := by omega
          have h3 : ((5 * (M - j) - 2) + 1) * D0_n ≤ (5 * (M - i) - 4) * D0_n := Nat.mul_le_mul_right D0_n h2
          unfold cutD; linarith
      have hw_dep : cutD j < wallDepth Γ w := by
        have hlip := wallDepth_lip Γ z w
        omega
      have hw_inΓ : w ∈ Γ := by
        by_contra hw_not
        rw [wallDepth_eq_zero hw_not] at hw_dep; omega
      -- w ∈ Γ and wallDepth Γ w > cutD j implies w ∉ A1 and w ∉ A2, so w ∈ A0!
      simp only [P_j, buildPartition, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_filter, not_or]
      exact ⟨⟨fun h => h.1 hw_inΓ, fun h => by have := h.2.1; change wallDepth Γ w ≤ cutD j at this; omega⟩,
        ⟨fun h => h.1 hw_inΓ, fun h => by have := h.2.1; change wallDepth Γ w ≤ cutD j at this; omega⟩⟩
    have hS_sub : S ⊆ P_j.A0 := fun z hz => hS_A0 z hz z (by rw [torDist_self]; exact Nat.zero_le _)
    rw [← hsum_S]
    unfold pay_y torPay
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    refine add_le_add ?_ ?_
    · refine mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ => le_min (sq_nonneg _) (sq_nonneg _)) hc.le
    · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have hreidx (b : Block d ν) (hb : b ∈ S) :
          ∑ k : Block d ν, jK k * (u_y b - u_y (b + k)) ^ 2 =
          ∑ c_b ∈ P_j.A0, jK (c_b - b) * (u_y b - u_y c_b) ^ 2 := by
        have h1 : ∑ k : Block d ν, jK k * (u_y b - u_y (b + k)) ^ 2 =
            ∑ c_b : Block d ν, jK (c_b - b) * (u_y b - u_y c_b) ^ 2 :=
          Finset.sum_equiv (Equiv.addLeft b) (fun _ => by simp) (fun k _ => by simp [add_sub_cancel_left])
        rw [h1]
        symm
        refine Finset.sum_subset (Finset.subset_univ P_j.A0) fun c_b _ hc_not => ?_
        have hfar : ⌈1 / (γ * h)⌉₊ + 2 < torDist (c_b - b) 0 := by
          by_contra! hle
          have hdist : torDist b c_b ≤ D0_n := by
            have heq : torDist (c_b - b) 0 = torDist b c_b := by
              rw [torDist_symm b c_b]; have := torDist_add_right (c_b - b) 0 b; simpa using this.symm
            omega
          exact hc_not (hS_A0 b hb c_b hdist)
        simp [jK, torLowKac_supp g hβ hγ hh0 hν_kac hfar]
      calc ∑ b ∈ S, ∑ k : Block d ν, jK k * (u_y b - u_y (b + k)) ^ 2
          = ∑ b ∈ S, ∑ c_b ∈ P_j.A0, jK (c_b - b) * (u_y b - u_y c_b) ^ 2 :=
            Finset.sum_congr rfl fun b hb => hreidx b hb
        _ ≤ ∑ b ∈ P_j.A0, ∑ c_b ∈ P_j.A0, jK (c_b - b) * (u_y b - u_y c_b) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ =>
              Finset.sum_nonneg fun _ _ => mul_nonneg (hjK_nn _) (sq_nonneg _)
  -- Part (b): Total Band payment ≤ C_pay * |Γ|
  · have hdisj_all : ((Finset.range M : Finset ℕ) : Set ℕ).PairwiseDisjoint Band := fun i₁ hi₁ i₂ hi₂ hne =>
      hdisj_Band i₁ i₂ (Finset.mem_range.mp hi₁) (Finset.mem_range.mp hi₂) hne
    rw [← Finset.sum_biUnion hdisj_all]
    have hsub_Γ : (Finset.range M).biUnion Band ⊆ Γ :=
      Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _
    have hpay_le (b : Block d ν) : pay_y b ≤ C_pay := by
      unfold pay_y torPay C_pay
      have h1 : min ((u_y b - l) ^ 2) ((u_y b - r) ^ 2) ≤ Cap ^ 2 := by
        refine (min_le_left _ _).trans ?_
        rw [← sq_abs (u_y b - l)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hu_cap b l (Or.inl rfl)) 2
      have h2 : ∑ k : Block d ν, jK k * (u_y b - u_y (b + k)) ^ 2 ≤ β * (2 * M₀) ^ 2 := by
        calc ∑ k : Block d ν, jK k * (u_y b - u_y (b + k)) ^ 2
            ≤ ∑ k : Block d ν, jK k * (2 * M₀) ^ 2 :=
              Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (by
                rw [← sq_abs (u_y b - u_y (b + k))]
                refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
                have := abs_sub (u_y b) (u_y (b + k))
                rw [abs_of_nonneg (hu_nn b), abs_of_nonneg (hu_nn (b + k))] at this
                linarith [hu_le b, hu_le (b + k)]) (hjK_nn k)
          _ = (∑ k : Block d ν, jK k) * (2 * M₀) ^ 2 := (Finset.sum_mul ..).symm
          _ ≤ β * (2 * M₀) ^ 2 := mul_le_mul_of_nonneg_right hjK_sum (sq_nonneg _)
      linarith [mul_le_mul_of_nonneg_left h1 hc.le, mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    calc ∑ z ∈ (Finset.range M).biUnion Band, pay_y z
        ≤ ∑ z ∈ Γ, pay_y z := Finset.sum_le_sum_of_subset_of_nonneg hsub_Γ fun z _ _ => hpay_nn z
      _ ≤ ∑ _z ∈ Γ, C_pay := Finset.sum_le_sum fun z _ => hpay_le z
      _ = C_pay * (Γ.card : ℝ) := by simp [mul_comm]
  -- Part (c): Deep price from tor_wall_price with M_price = 5 * M and c_mid / 2
  · have hcmid_pos : 0 < c_mid / 2 := by
      unfold c_mid; exact half_pos (lt_min (by positivity) (by positivity))
    have hcharge : ∀ b : Block d ν,
        (∀ c_b : Block d ν, torDist c_b b ≤ s_lip → 7 * ζ / 8 ≤ |m_y c_b - l| ∧ 7 * ζ / 8 ≤ |m_y c_b - r|) →
        (c_mid / 2) * ((2 * s_lip + 1 : ℕ) : ℝ) ^ d ≤
          ∑ z ∈ Finset.univ.filter (fun z : Block d ν => torDist z b ≤ D0_n), pay_y z := by
      intro b hmid
      let B_s := Finset.univ.filter fun c_b : Block d ν => torDist c_b b ≤ s_lip
      have hcard_Bs : B_s.card = (2 * s_lip + 1) ^ d := torBall_card_eq (by omega) b
      have hpt_c (c_b : Block d ν) (hc_b : c_b ∈ B_s) : c_mid ≤ pay_y c_b + torAvg R_sm h pay_y c_b := by
        have hmb := hmid c_b (Finset.mem_filter.mp hc_b).2
        have hmin_le : c * min ((u_y c_b - l) ^ 2) ((u_y c_b - r) ^ 2) ≤ pay_y c_b := by
          unfold pay_y torPay
          have hnn : 0 ≤ (1 / 4 : ℝ) * ∑ k : Block d ν, jK k * (u_y c_b - u_y (c_b + k)) ^ 2 :=
            mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => mul_nonneg (hjK_nn k) (sq_nonneg _))
          linarith
        have hpab_nn : 0 ≤ torAvg R_sm h pay_y c_b :=
          Finset.sum_nonneg fun _ _ => mul_nonneg (torWeight_nonneg _ _ _) (hpay_nn _)
        exact bad_mid_point hζ0 hc hbcn (hpay_nn c_b) hpab_nn hmin_le (hvar c_b) (hm_close c_b) hmb.1 hmb.2
      have hsum_Bs : c_mid * ((2 * s_lip + 1 : ℕ) : ℝ) ^ d ≤
          (∑ c_b ∈ B_s, pay_y c_b) + (∑ c_b ∈ B_s, torAvg R_sm h pay_y c_b) := by
        rw [← Finset.sum_add_distrib]
        calc c_mid * ((2 * s_lip + 1 : ℕ) : ℝ) ^ d = ∑ _c ∈ B_s, c_mid := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard_Bs, Nat.cast_pow, mul_comm]
          _ ≤ ∑ c_b ∈ B_s, (pay_y c_b + torAvg R_sm h pay_y c_b) := Finset.sum_le_sum hpt_c
      have h1_le : ∑ c_b ∈ B_s, pay_y c_b ≤
          ∑ z ∈ Finset.univ.filter (fun z : Block d ν => torDist z b ≤ D0_n), pay_y z :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun c_b hc_b =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc_b).2.trans (by omega)⟩)
          fun z _ _ => hpay_nn z
      have h2_le : ∑ c_b ∈ B_s, torAvg R_sm h pay_y c_b ≤
          ∑ z ∈ Finset.univ.filter (fun z : Block d ν => torDist z b ≤ D0_n), pay_y z := by
        refine (sum_torAvg_le hR0 hh0 h2R hRJ hpay_nn B_s).trans ?_
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun z _ _ => hpay_nn z
        obtain ⟨c_b, hc_b, hzc⟩ := (Finset.mem_filter.mp hz).2
        have htri := torDist_triangle z c_b b
        have hcb := (Finset.mem_filter.mp hc_b).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, by omega⟩
      linarith
    have hwp := tor_wall_price (N := N) hd lbl hlr hζ hcmid_pos hD0 hsJ (show 1 ≤ 5 * M by omega) hν_big
      hpay_nn hm_step hm_lip hcharge
    convert hwp using 2
    congr 1; exact_mod_cast congrArg Finset.card (by ext x; simp [Γ, R_w])
  -- Part (d): Seam upper bound for every j < M
  · intro j hj P_j
    have hRν : R_w ≤ ν := by omega
    have hcut_hi : cutD j + D0_n ≤ R_w := by
      have : (5 * (M - j) - 2) + 1 ≤ 5 * M + 2 := by omega
      have := Nat.mul_le_mul_right D0_n this
      unfold cutD R_w; linarith
    have hcut_lo : D0_n < cutD j := by
      have : 1 < 5 * (M - j) - 2 := by omega
      have := Nat.mul_lt_mul_of_pos_right this (show 0 < D0_n by omega)
      unfold cutD; linarith
    obtain ⟨hcross1, hcross2⟩ := buildPartition_cross hd lbl hRw N (cutD j) D0_n hRν hcut_hi hcut_lo
    have hdisj := buildPartition_disjoint hd lbl hRw N (cutD j)
    let Shell := Γ.filter fun x => (5 * (M - j) - 3) * D0_n < wallDepth Γ x ∧ wallDepth Γ x ≤ (5 * (M - j) - 1) * D0_n
    let TrueShell := Shell.filter fun x => ¬ IsFalseLabel ζ l r (m_y x) (lbl x)
    let FalseΓ := Finset.univ.filter fun b : Block d ν =>
      (∃ c_b ∈ Γ, torDist b c_b ≤ R_w) ∧ IsFalseLabel ζ l r (m_y b) (lbl b)
    have hpt_good (x : Block d ν) (ρ : ℝ) (hρ : ρ = l ∨ ρ = r) (hnear : |m_y x - ρ| ≤ 2 * ζ) :
        (u_y x - ρ) ^ 2 ≤ C₂ * (pay_y x + torAvg R_sm h pay_y x) := by
      have hmin_le : c * min ((u_y x - l) ^ 2) ((u_y x - r) ^ 2) ≤ pay_y x := by
        unfold pay_y torPay
        have hnn : 0 ≤ (1 / 4 : ℝ) * ∑ k : Block d ν, jK k * (u_y x - u_y (x + k)) ^ 2 :=
          mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => mul_nonneg (hjK_nn k) (sq_nonneg _))
        linarith
      have hpab_nn : 0 ≤ torAvg R_sm h pay_y x :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (torWeight_nonneg _ _ _) (hpay_nn _)
      exact bad_near_phase hlr hζ hc hbcn (by unfold Cap M₀; positivity) hρ (hu_cap x ρ hρ)
        (hpay_nn x) hpab_nn hmin_le (hvar x) ((hm_close x).trans (by linarith)) hnear
    -- Bound any (u_y x - ρ)^2 by good-part + false-part for x ∈ Shell with matching label!
    have hval_x (x : Block d ν) (hx : x ∈ Shell) (ρ : ℝ) (f : Fin 3)
        (hρ : (ρ = l ∧ f = 0) ∨ (ρ = r ∧ f = 1)) (hlbl : lbl x = f) :
        (u_y x - ρ) ^ 2 ≤
          (if x ∈ TrueShell then C₂ * (pay_y x + torAvg R_sm h pay_y x) else 0) +
          (if x ∈ FalseΓ then Cap ^ 2 else 0) := by
      by_cases hfl : IsFalseLabel ζ l r (m_y x) (lbl x)
      · have hxF : x ∈ FalseΓ := Finset.mem_filter.mpr
          ⟨Finset.mem_univ x, ⟨x, (Finset.mem_filter.mp hx).1, by rw [torDist_self]; exact Nat.zero_le _⟩, hfl⟩
        have hxT : x ∉ TrueShell := fun h => (Finset.mem_filter.mp h).2 hfl
        rw [ite_eq_right hxT, ite_eq_left hxF, zero_add, ← sq_abs (u_y x - ρ)]
        have hρ' : ρ = l ∨ ρ = r := by rcases hρ with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact Or.inl rfl; exact Or.inr rfl
        exact pow_le_pow_left₀ (abs_nonneg _) (hu_cap x ρ hρ') 2
      · have hxT : x ∈ TrueShell := Finset.mem_filter.mpr ⟨hx, hfl⟩
        have hxF : x ∉ FalseΓ := fun h => hfl (Finset.mem_filter.mp h).2.2
        rw [ite_eq_left hxT, ite_eq_right hxF, add_zero]
        have hnear : |m_y x - ρ| ≤ 2 * ζ := by
          unfold IsFalseLabel at hfl; push Not at hfl
          rcases hρ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hfl.1 hlbl
          · exact hfl.2.1 hlbl
        have hρ' : ρ = l ∨ ρ = r := by rcases hρ with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact Or.inl rfl; exact Or.inr rfl
        exact hpt_good x ρ hρ' hnear
    let g_fn (x : Block d ν) : ℝ :=
      (if x ∈ TrueShell then C₂ * (pay_y x + torAvg R_sm h pay_y x) else 0) +
      (if x ∈ FalseΓ then Cap ^ 2 else 0)
    have hg_nn (x : Block d ν) : 0 ≤ g_fn x := by
      unfold g_fn
      refine add_nonneg ?_ ?_
      · split_ifs
        · exact mul_nonneg (le_trans (by positivity) (le_max_left _ _))
            (add_nonneg (hpay_nn x) (Finset.sum_nonneg fun _ _ => mul_nonneg (torWeight_nonneg _ _ _) (hpay_nn _)))
        · exact le_rfl
      · split_ifs <;> positivity
    have hcut_sub : cutD j - D0_n = (5 * (M - j) - 3) * D0_n := by
      unfold cutD
      rw [show 5 * (M - j) - 2 = (5 * (M - j) - 3) + 1 by omega, add_mul, one_mul, Nat.add_sub_cancel]
    have hcut_add : cutD j + D0_n = (5 * (M - j) - 1) * D0_n := by
      unfold cutD
      rw [show 5 * (M - j) - 1 = (5 * (M - j) - 2) + 1 by omega, add_mul, one_mul]
    -- Bound A1 × A0 and A2 × A0 using g_fn!
    have hside1 : ∑ b ∈ P_j.A1, ∑ c_b ∈ P_j.A0, jK (c_b - b) * (((u_y b - l) ^ 2 + (u_y c_b - l) ^ 2) / 2) ≤
        ∑ b ∈ P_j.A1, ∑ c_b ∈ P_j.A0, jK (c_b - b) * ((g_fn b + g_fn c_b) / 2) := by
      refine Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun c_b hc_b => ?_
      by_cases hdist : torDist b c_b ≤ D0_n
      · refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (add_le_add ?_ ?_) (by norm_num)) (hjK_nn _)
        · have hc_not1 : c_b ∉ P_j.A1 := Finset.disjoint_left.mp hdisj.1 hc_b
          obtain ⟨hbΓ, _, _, hdb1, hdb2, _, _, hlb, _⟩ := hcross1 b hb c_b hc_not1 hdist
          change cutD j - D0_n < wallDepth Γ b at hdb1
          change wallDepth Γ b ≤ cutD j at hdb2
          have hbSh : b ∈ Shell := Finset.mem_filter.mpr ⟨hbΓ, by rw [← hcut_sub]; omega, by rw [← hcut_add]; omega⟩
          exact hval_x b hbSh l 0 (Or.inl ⟨rfl, rfl⟩) hlb
        · have hc_not1 : c_b ∉ P_j.A1 := Finset.disjoint_left.mp hdisj.1 hc_b
          obtain ⟨_, hcΓ, _, _, _, hdc1, hdc2, _, hlc⟩ := hcross1 b hb c_b hc_not1 hdist
          change cutD j < wallDepth Γ c_b at hdc1
          change wallDepth Γ c_b ≤ cutD j + D0_n at hdc2
          have hcSh : c_b ∈ Shell := Finset.mem_filter.mpr ⟨hcΓ, by rw [← hcut_sub]; omega, by rw [← hcut_add]; omega⟩
          exact hval_x c_b hcSh l 0 (Or.inl ⟨rfl, rfl⟩) hlc
      · push Not at hdist
        have hfar : ⌈1 / (γ * h)⌉₊ + 2 < torDist (c_b - b) 0 := by
          have heq : torDist (c_b - b) 0 = torDist b c_b := by
            rw [torDist_symm b c_b]; have := torDist_add_right (c_b - b) 0 b; simpa using this.symm
          omega
        simp [jK, torLowKac_supp g hβ hγ hh0 hν_kac hfar]
    have hside2 : ∑ b ∈ P_j.A2, ∑ c_b ∈ P_j.A0, jK (c_b - b) * (((u_y b - r) ^ 2 + (u_y c_b - r) ^ 2) / 2) ≤
        ∑ b ∈ P_j.A2, ∑ c_b ∈ P_j.A0, jK (c_b - b) * ((g_fn b + g_fn c_b) / 2) := by
      refine Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun c_b hc_b => ?_
      by_cases hdist : torDist b c_b ≤ D0_n
      · refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (add_le_add ?_ ?_) (by norm_num)) (hjK_nn _)
        · have hc_not2 : c_b ∉ P_j.A2 := Finset.disjoint_left.mp hdisj.2.1 hc_b
          obtain ⟨hbΓ, _, _, hdb1, hdb2, _, _, hlb, _⟩ := hcross2 b hb c_b hc_not2 hdist
          change cutD j - D0_n < wallDepth Γ b at hdb1
          change wallDepth Γ b ≤ cutD j at hdb2
          have hbSh : b ∈ Shell := Finset.mem_filter.mpr ⟨hbΓ, by rw [← hcut_sub]; omega, by rw [← hcut_add]; omega⟩
          exact hval_x b hbSh r 1 (Or.inr ⟨rfl, rfl⟩) hlb
        · have hc_not2 : c_b ∉ P_j.A2 := Finset.disjoint_left.mp hdisj.2.1 hc_b
          obtain ⟨_, hcΓ, _, _, _, hdc1, hdc2, _, hlc⟩ := hcross2 b hb c_b hc_not2 hdist
          change cutD j < wallDepth Γ c_b at hdc1
          change wallDepth Γ c_b ≤ cutD j + D0_n at hdc2
          have hcSh : c_b ∈ Shell := Finset.mem_filter.mpr ⟨hcΓ, by rw [← hcut_sub]; omega, by rw [← hcut_add]; omega⟩
          exact hval_x c_b hcSh r 1 (Or.inr ⟨rfl, rfl⟩) hlc
      · push Not at hdist
        have hfar : ⌈1 / (γ * h)⌉₊ + 2 < torDist (c_b - b) 0 := by
          have heq : torDist (c_b - b) 0 = torDist b c_b := by
            rw [torDist_symm b c_b]; have := torDist_add_right (c_b - b) 0 b; simpa using this.symm
          omega
        simp [jK, torLowKac_supp g hβ hγ hh0 hν_kac hfar]
    -- Collapse the g_fn sums into (β / 2) * ∑ x, g_fn x!
    have hjK_tot_b (b : Block d ν) (S : Finset (Block d ν)) : ∑ c_b ∈ S, jK (c_b - b) ≤ β := by
      calc ∑ c_b ∈ S, jK (c_b - b)
          ≤ ∑ c_b : Block d ν, jK (c_b - b) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => hjK_nn _
        _ = ∑ k : Block d ν, jK k :=
            Finset.sum_equiv (Equiv.subRight b) (fun _ => by simp) (fun _ _ => rfl)
        _ ≤ β := hjK_sum
    have hjK_tot_c (c_b : Block d ν) (S : Finset (Block d ν)) : ∑ b ∈ S, jK (c_b - b) ≤ β := by
      calc ∑ b ∈ S, jK (c_b - b)
          ≤ ∑ b : Block d ν, jK (c_b - b) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => hjK_nn _
        _ = ∑ k : Block d ν, jK k :=
            Finset.sum_equiv (Equiv.subLeft c_b) (fun _ => by simp) (fun _ _ => rfl)
        _ ≤ β := hjK_sum
    have hsum_g :
        (∑ b ∈ P_j.A1, ∑ c_b ∈ P_j.A0, jK (c_b - b) * ((g_fn b + g_fn c_b) / 2)) +
        (∑ b ∈ P_j.A2, ∑ c_b ∈ P_j.A0, jK (c_b - b) * ((g_fn b + g_fn c_b) / 2)) ≤
        (β / 2) * ∑ x : Block d ν, g_fn x := by
      have hexp (S : Finset (Block d ν)) :
          ∑ b ∈ S, ∑ c_b ∈ P_j.A0, jK (c_b - b) * ((g_fn b + g_fn c_b) / 2) =
          (1 / 2) * (∑ b ∈ S, (∑ c_b ∈ P_j.A0, jK (c_b - b)) * g_fn b) +
          (1 / 2) * (∑ c_b ∈ P_j.A0, (∑ b ∈ S, jK (c_b - b)) * g_fn c_b) := by
        have h1 : ∀ b c_b, jK (c_b - b) * ((g_fn b + g_fn c_b) / 2) =
            (1 / 2) * (jK (c_b - b) * g_fn b) + (1 / 2) * (jK (c_b - b) * g_fn c_b) := fun _ _ => by ring
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        congr 1; congr 1
        rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul]
      rw [hexp P_j.A1, hexp P_j.A2]
      have hA1 : ∑ b ∈ P_j.A1, (∑ c_b ∈ P_j.A0, jK (c_b - b)) * g_fn b ≤ β * ∑ b ∈ P_j.A1, g_fn b := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (hjK_tot_b b P_j.A0) (hg_nn b)
      have hA2 : ∑ b ∈ P_j.A2, (∑ c_b ∈ P_j.A0, jK (c_b - b)) * g_fn b ≤ β * ∑ b ∈ P_j.A2, g_fn b := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (hjK_tot_b b P_j.A0) (hg_nn b)
      have hA0 : (∑ c_b ∈ P_j.A0, (∑ b ∈ P_j.A1, jK (c_b - b)) * g_fn c_b) +
          (∑ c_b ∈ P_j.A0, (∑ b ∈ P_j.A2, jK (c_b - b)) * g_fn c_b) ≤ β * ∑ c_b ∈ P_j.A0, g_fn c_b := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun c_b _ => ?_
        rw [← add_mul, ← Finset.sum_union hdisj.2.2.1]
        exact mul_le_mul_of_nonneg_right (hjK_tot_c c_b (P_j.A1 ∪ P_j.A2)) (hg_nn c_b)
      have hcov_sum : β * (∑ x ∈ P_j.A0, g_fn x) + β * (∑ x ∈ P_j.A1, g_fn x) + β * (∑ x ∈ P_j.A2, g_fn x) =
          β * ∑ x : Block d ν, g_fn x := by
        rw [← mul_add, ← mul_add, ← Finset.sum_union hdisj.1,
          ← Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj.2.1, hdisj.2.2.1⟩), hdisj.2.2.2]
      linarith
    -- Finally bound ∑ x, g_fn x ≤ 2 * C₂ * ∑ z ∈ Band j, pay_y z + Cap^2 * fΓ!
    have hg_sum : ∑ x : Block d ν, g_fn x ≤ 2 * C₂ * (∑ z ∈ Band j, pay_y z) + Cap ^ 2 * (fΓ : ℝ) := by
      unfold g_fn
      simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
      have hF_sum : ∑ _x ∈ FalseΓ, Cap ^ 2 = Cap ^ 2 * (fΓ : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; congr 1
        dsimp only [fΓ]
        exact congrArg (fun s : Finset (Block d ν) => (s.card : ℝ)) (by ext x; simp only [FalseΓ, Finset.mem_filter])
      rw [hF_sum]
      refine add_le_add ?_ le_rfl
      have hC2_nn : 0 ≤ C₂ := le_trans (by positivity) (le_max_left _ _)
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      have hadd1 : (5 * (M - j) - 4) * D0_n + D0_n = (5 * (M - j) - 3) * D0_n := by
        rw [← Nat.add_one_mul]; congr 1; omega
      have hadd2 : (5 * (M - j) - 1) * D0_n + D0_n = 5 * (M - j) * D0_n := by
        rw [← Nat.add_one_mul]; congr 1; omega
      have hShell_sub : TrueShell ⊆ Band j := fun x hx => by
        have hxS := Finset.filter_subset _ _ hx
        obtain ⟨hxΓ, hd1, hd2⟩ := Finset.mem_filter.mp hxS
        exact Finset.mem_filter.mpr ⟨hxΓ, by omega, by omega⟩
      have h1_pay : ∑ x ∈ TrueShell, pay_y x ≤ ∑ z ∈ Band j, pay_y z :=
        Finset.sum_le_sum_of_subset_of_nonneg hShell_sub fun z _ _ => hpay_nn z
      have h2_pay : ∑ x ∈ TrueShell, torAvg R_sm h pay_y x ≤ ∑ z ∈ Band j, pay_y z := by
        refine (sum_torAvg_le hR0 hh0 h2R hRJ hpay_nn TrueShell).trans ?_
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun z _ _ => hpay_nn z
        obtain ⟨x, hx, hzx⟩ := (Finset.mem_filter.mp hz).2
        have hxS := Finset.filter_subset _ _ hx
        obtain ⟨_, hd1, hd2⟩ := Finset.mem_filter.mp hxS
        have hlip1 := wallDepth_lip Γ x z
        have hlip2 := wallDepth_lip Γ z x
        have hsym := torDist_symm z x
        have hz_pos : (5 * (M - j) - 4) * D0_n < wallDepth Γ z := by omega
        have hz_inΓ : z ∈ Γ := by
          by_contra hnot; rw [wallDepth_eq_zero hnot] at hz_pos; omega
        exact Finset.mem_filter.mpr ⟨hz_inΓ, hz_pos, by omega⟩
      nlinarith
    have hbeta_half : (β / 2) * (Cap ^ 2 * (fΓ : ℝ)) ≤ β * Cap ^ 2 * (fΓ : ℝ) := by
      have : 0 ≤ β * Cap ^ 2 * (fΓ : ℝ) := by positivity
      linarith
    have hstep := (add_le_add hside1 hside2).trans (hsum_g.trans (mul_le_mul_of_nonneg_left hg_sum (by positivity)))
    linarith

/-! ## Step 4: Proposition 5.1 (`tor_splitting`) -/

set_option maxHeartbeats 1200000 in
/-- **Proposition 5.1 (Splitting)** on any `TorMeasuredSystem`:
for fixed `(g, α, μ, l, r)` with `NondegKink`, produces universal constants `M ≥ 1`, `c₃ > 0`,
`C_blk ≥ 0`, `Lc ≥ 0`, `t_box > 0`, `b_cn > 0` (independent of `β, γ, h, x, δ, η, B, N, ν, u`)
such that for any admissible parameter tuple and any `TorMeasuredSystem` provider, there exists a
cut `j₀ < M` whose partition measurement `Q` satisfies the splitting lower bound with positive
excess `(c₃ / 2) * h^d * E[|Γ|]` minus explicit small error terms. -/
theorem tor_splitting (g : Gas d) (hd : 2 ≤ d) (lim : Published.ThermalLimit g)
    (ref : Published.ThermalReference g) {α μ l r : ℝ} (hα : 0 < α)
    (hk : NondegKink g.reference α μ l r)
    (hlr : l < r) (r_lip : ℝ → ℝ) (hrlip : ∀ t > 0, 0 < r_lip t) :
    ∃ (c c₃ t_box b_cn C_blk Lc c_mid Cap C_pay C₂ : ℝ) (M : ℕ),
      0 < c ∧ 0 < c₃ ∧ 0 < t_box ∧ t_box ≤ 1 / 4 ∧ 0 < b_cn ∧ 0 ≤ C_blk ∧ 0 ≤ Lc ∧
      0 < c_mid ∧ 0 ≤ Cap ∧ 0 < C_pay ∧ 0 < C₂ ∧ 1 ≤ M ∧
      Cap = ((d : ℝ) + 3) ^ d + max |l| |r| ∧
      c_mid = min (c * (((r - l) / 16) / 4) ^ 2) (b_cn * (((r - l) / 16) / 2) ^ 2 / 8) ∧
      C₂ = max (1 / c) (8 * Cap ^ 2 / (b_cn * ((r - l) / 16) ^ 2)) ∧
      -- Single-block lower bound with the exact same (c, C_blk, Lc)
      (∀ {β γ h x D C_cor τ s : ℝ} {ν' n' : ℕ} [NeZero ν'] {Z : Type} [Fintype Z]
        (u : Canonical g (cube d ((ν' : ℝ) * h)) n') (Q : Z → Position d n' → ℝ)
        (hD : 0 ≤ D) (hQ : ∀ z, Outcome (Q z) D)
        (sys : TorMeasuredSystem g β γ h x D u Q hD hQ C_cor),
        g.r + 5 ≤ h → 0 ≤ C_cor → |x - μ| ≤ τ → |β - α| ≤ s →
        ∀ z, 0 < measProb u Q z → ∀ b : Block d ν',
          -pv g.reference α μ * h ^ d +
            c * h ^ d * measMean u Q z (fun y => min ((torDensity h b y - l) ^ 2) ((torDensity h b y - r) ^ 2)) -
            (C_blk * (τ + s + 1 / h) + C_cor * (1 + Lc) / h) * h ^ d ≤
          measKin u hD hQ z b + measPhi u Q z b / 2 - g.T * sys.S z {b} -
            x * measNum u Q z b - (β / 2) * h ^ d * measMean u Q z (fun y => (torDensity h b y) ^ 2)) ∧
      -- Common-neighbor patch property for any β ≥ α / 2
      (∀ β ≥ α / 2, ∀ δ : ℝ, 0 < δ → δ ≤ min (t_box / 2) (1 / 2) →
        let J := ⌊t_box / δ⌋₊
        1 ≤ J ∧ J ≤ D0 δ ∧ t_box ≤ (2 * (J : ℝ) + 1) * δ ∧
        ∀ γ h : ℝ, 0 < γ → 0 < h → γ * h = δ →
        ∀ x x' : Site d, Near J x x' →
          ∃ (K : Finset (Site d)) (lam : ℝ),
            0 ≤ lam ∧ b_cn ≤ lam * K.card ∧
            K ⊆ Walls.cube x (D0 δ) ∧ K ⊆ Walls.cube x' (D0 δ) ∧
            ∀ w ∈ K, lam ≤ h ^ d * linkFactor g β γ h (w - x) ∧
              lam ≤ h ^ d * linkFactor g β γ h (w - x')) ∧
      -- Splitting bound for any valid parameters and TorMeasuredSystem provider
      ∀ {β γ h δ R_sm x C_cor τ s B η C_k : ℝ} {ψ : ℝ → ℝ}
        {ν n D0_n J s_lip N : ℕ} [NeZero ν]
        (hψ : IsCutoff ψ) {Kψ Kb : ℝ} (hKψ : ∀ t, |deriv ψ t| ≤ Kψ) (hKb : ∀ t, |deriv bump1D t| ≤ Kb)
        (hβ_lo : α / 2 ≤ β) (hβ_hi : β ≤ 2 * α) (hγ : 0 < γ)
        (hh : g.r + 5 ≤ h) (h1 : γ * h ≤ 1) (hγh : γ * h = δ)
        (hR : 2 * h ≤ R_sm) (hCcor : 0 ≤ C_cor) (hxτ : |x - μ| ≤ τ) (hβs : |β - α| ≤ s)
        (hB : 0 ≤ B) (hη : 0 < η) (hCk : 0 < C_k)
        (hD0 : 1 ≤ D0_n) (hR_range : ⌈1 / (γ * h)⌉₊ + 2 ≤ D0_n)
        (hRJ : R_sm / h ≤ (J : ℝ)) (hs1 : 1 ≤ s_lip) (hsJ : s_lip + J ≤ D0_n)
        (hδ_le : δ ≤ min (t_box / 2) (1 / 2)) (hJ_def : J = ⌊t_box / δ⌋₊)
        (hν_big : 2 * ((5 * M + 2) * D0_n + D0_n) + 4 < ν)
        (hν_charge : 4 * ((5 * M + 2) * D0_n + 1 + N) + 8 < ν)
        (hNν : 2 * N + 2 < ν)
        (h2R_lip : 8 * R_sm + 4 * ((s_lip : ℝ) + 4) * h < (ν : ℝ) * h)
        (hsm_lip_bd : 2 * ((radiusSet d 1).card : ℝ) * (d : ℝ) * Kb * (20 * ((d : ℝ) + 3)) ^ d *
          ((2 + (s_lip : ℝ)) * h / R_sm) ≤ ((r - l) / 16) / 8)
        (hratio : (r_lip t_box / (16 * (M : ℝ))) ^ d * (c_mid / 2) ≤
          (c_mid / 2) * ((2 * s_lip + 1 : ℕ) : ℝ) ^ d / ((2 * ((5 * M + 2) * D0_n + D0_n) + 1 : ℕ) : ℝ) ^ d)
        (u : Canonical g (cube d ((ν : ℝ) * h)) n)
        (hsys : ∀ (cutD : ℕ) (D : ℝ) (hD : 0 ≤ D)
          (hQ : ∀ P_part, Outcome (torPartProb (ν := ν) (n := n) hd ψ B ((r - l) / 16) l r R_sm h
            (Nat.mul_pos (by omega) (by omega) : 1 ≤ (5 * M + 2) * D0_n) N cutD P_part) D),
          Nonempty (TorMeasuredSystem g β γ h x D u
            (torPartProb (ν := ν) (n := n) hd ψ B ((r - l) / 16) l r R_sm h
              (Nat.mul_pos (by omega) (by omega) : 1 ≤ (5 * M + 2) * D0_n) N cutD) hD hQ C_cor)),
        let R_w : ℕ := (5 * M + 2) * D0_n
        let hRw : 1 ≤ R_w := Nat.mul_pos (by omega) (by omega)
        let ζ : ℝ := (r - l) / 16
        let W : ℝ := labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ
          (fun _ lbl => ((torVisWall lbl R_w N).card : ℝ))
        ∃ j₀ < M,
          let cutD := (5 * (M - j₀) - 2) * D0_n
          let Q := torPartProb (n := n) hd ψ B ζ l r R_sm h hRw N cutD
          ∃ (D : ℝ) (hD : 0 ≤ D) (hQ : ∀ P_part, Outcome (Q P_part) D),
            ∃ sys : TorMeasuredSystem g β γ h x D u Q hD hQ C_cor,
              let ε_pair : ℝ := (3 : ℝ) ^ d * phiInterC g / h + 2 * β * (((d : ℝ) + 3) ^ d) ^ 2 * Glue.oscillation g (γ * h)
              let tail_f : ℝ := (ν : ℝ) ^ d * ∑ k ∈ Finset.Icc (N + 1) (ν ^ d),
                ((9 : ℝ) ^ d) ^ k * (((2 * R_w + 1 : ℕ) : ℝ) ^ d * (k : ℝ)) *
                  ((2 : ℝ) ^ ((2 * R_w + 1) ^ d)) ^ k * Real.exp (-(η * B / 4) * (k : ℝ))
              let tail_H : ℝ := (ν : ℝ) ^ d * ∑ k ∈ Finset.Icc (N + 1) (ν ^ d),
                ((9 : ℝ) ^ d) ^ k * (1 + C_k * (k : ℝ)) * Real.exp (-C_k * (k : ℝ))
              let C_fish : ℝ := g.K * (32 * (d : ℝ) * ((radiusSet d 1).card : ℝ) ^ 2 * (4 : ℝ) ^ (2 * d) *
                (5 * (R_sm / h)) ^ d * (5 * ((d : ℝ) + 3)) ^ d * (2 * (R_w : ℝ) + 3) ^ d *
                (Kψ / ζ) ^ 2 * Kb ^ 2 * (B ^ 2 / R_sm ^ (d + 2)))
              let C_fΓ : ℝ := (c_mid / 2) * ((2 * s_lip + 1 : ℕ) : ℝ) ^ d + β * Cap ^ 2
              phaseFreeEnergy (β := β) (γ := γ) (x := x) u Q hD hQ sys.S (fun P_part => P_part.A1) l +
              phaseFreeEnergy (β := β) (γ := γ) (x := x) u Q hD hQ sys.S (fun P_part => P_part.A2) r -
              pv g.reference α μ * h ^ d * (∑ P_part, measProb u Q P_part * (P_part.A0.card : ℝ)) +
              (2 * c₃ - C_fΓ * (η / 2) - (C_blk * (τ + s + 1 / h) + C_cor * (1 + Lc) / h + ε_pair) -
                C_fish / h ^ d - g.T * (C_k + 1 + (3 : ℝ) ^ d * Real.log 2) / h ^ d) * h ^ d * W -
              C_fΓ * h ^ d * tail_f - g.T * Real.log 2 - g.T * tail_H ≤
              -u.payoff (wrapPot g β γ ((ν : ℝ) * h)) x := by
  classical
  obtain ⟨c, hc, C_blk, hCblk, Lc, hLc, hsb_all⟩ := single_block_lower g lim ref hα hk
  obtain ⟨t_box, ht_pos, ht_le, b_cn, hbcn, hpatch_half⟩ := Walls.lower_patch g (half_pos hα)
  let ζ : ℝ := (r - l) / 16
  have hζ0 : 0 < ζ := by unfold ζ; linarith
  let M₀ : ℝ := ((d : ℝ) + 3) ^ d
  let Cap : ℝ := M₀ + max |l| |r|
  let c_mid : ℝ := min (c * (ζ / 4) ^ 2) (b_cn * (ζ / 2) ^ 2 / 8)
  have hcmid : 0 < c_mid := lt_min (by positivity) (by positivity)
  have hCap : 0 ≤ Cap := by unfold Cap M₀; positivity
  let C₂ : ℝ := max (1 / c) (8 * Cap ^ 2 / (b_cn * ζ ^ 2))
  have hC2 : 0 < C₂ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let C_pay : ℝ := c * Cap ^ 2 + (1 / 4) * (2 * α) * (2 * M₀) ^ 2
  have hCpay : 0 < C_pay := by unfold C_pay M₀; positivity
  have hrlip_t : 0 < r_lip t_box := hrlip t_box ht_pos
  let b_deep : ℝ := (c_mid / 2) * (r_lip t_box / 16 : ℝ) ^ d
  have hbdeep : 0 < b_deep := by positivity
  obtain ⟨M, hM, c₃, hc3, hchoose⟩ :=
    Walls.choose_cut d (a := 1) (b := b_deep) (C := C_pay) (β := 2 * α * C₂)
      one_pos hbdeep hCpay (by positivity)
  refine ⟨c, c₃, t_box, b_cn, C_blk, Lc, c_mid, Cap, C_pay, C₂, M,
    hc, hc3, ht_pos, ht_le, hbcn, hCblk, hLc, hcmid, hCap, hCpay, hC2, hM,
    rfl, rfl, rfl, hsb_all, ?_, ?_⟩
  -- 1. Common-neighbor patch property for any β ≥ α / 2 (monotonicity in α)
  · intro β hβ δ hδ hδle
    obtain ⟨hJ1, hJD0, hJ2, hp⟩ := hpatch_half δ hδ hδle
    refine ⟨hJ1, hJD0, hJ2, fun γ h hγ hh hγh x x' hxx' => ?_⟩
    obtain ⟨K, lam, hlam0, hbcn_le, hKx, hKx', hKlam⟩ := hp γ h hγ hh hγh x x' hxx'
    refine ⟨K, lam, hlam0, hbcn_le, hKx, hKx', fun w hw => ?_⟩
    have hmono (k : Site d) : linkFactor g (α / 2) γ h k ≤ linkFactor g β γ h k := by
      unfold linkFactor
      have hwn : 0 ≤ Kac.weight false g.J (γ * h) (-k) / h ^ d := by
        unfold Kac.weight
        have hed : 0 ≤ edge false g.J (γ * h) (-k) :=
          (edge_bounds (mul_pos hγ hh) false (-k) (a := 0) (b := (g.long.bounded.choose))
            fun z _ => ⟨g.long.nonneg z, g.long.bounded.choose_spec z⟩).1
        positivity
      exact mul_le_mul_of_nonneg_right hβ hwn
    exact ⟨(hKlam w hw).1.trans (mul_le_mul_of_nonneg_left (hmono _) (by positivity)),
      (hKlam w hw).2.trans (mul_le_mul_of_nonneg_left (hmono _) (by positivity))⟩
  -- 2. Main splitting bound!
  · intro β γ h δ R_sm x C_cor τ s B η C_k ψ ν n D0_n J s_lip N _ hψ Kψ Kb hKψ hKb
      hβ_lo hβ_hi hγ hh h1 hγh hR hCcor hxτ hβs hB hη hCk hD0 hR_range hRJ hs1 hsJ
      hδ_le hJ_def hν_big hν_charge hNν h2R_lip hsm_lip_bd hratio u hsys
    intro R_w hRw ζ' W
    have hζ_eq : ζ' = ζ := rfl
    have hβ_pos : 0 < β := by linarith
    have hr0 : 0 ≤ g.r := zero_le_one.trans g.short.one_le
    classical
  have hh1 : 1 ≤ h := by linarith
    have hh0 : 0 < h := zero_lt_one.trans_le hh1
    have hhd_pos : 0 < h ^ d := pow_pos hh0 d
    have hR0 : 0 < R_sm := by linarith
    have h2R : 2 * R_sm < (ν : ℝ) * h := by
      have : 0 ≤ 4 * ((s_lip : ℝ) + 4) * h := by positivity
      linarith
    have hν_kac : 2 * (⌈1 / (γ * h)⌉₊ + 4) < ν := by omega
    have hδ_pos : 0 < δ := hγh ▸ mul_pos hγ hh0
    -- Get common-neighbor patch for β ≥ α / 2
    have hpatch_β : ∀ x_s x_s' : Site d, Near J x_s x_s' →
        ∃ (K : Finset (Site d)) (lam : ℝ),
          0 ≤ lam ∧ b_cn ≤ lam * K.card ∧
          K ⊆ Walls.cube x_s (D0 δ) ∧ K ⊆ Walls.cube x_s' (D0 δ) ∧
          ∀ w ∈ K, lam ≤ h ^ d * linkFactor g β γ h (w - x_s) ∧
            lam ≤ h ^ d * linkFactor g β γ h (w - x_s') := by
      obtain ⟨_, _, _, hp⟩ := hpatch_half δ hδ_pos hδ_le
      intro x_s x_s' hxx'
      rw [hJ_def] at hxx'
      obtain ⟨K, lam, hlam0, hbcn_le, hKx, hKx', hKlam⟩ := hp γ h hγ hh0 hγh x_s x_s' hxx'
      refine ⟨K, lam, hlam0, hbcn_le, hKx, hKx', fun w hw => ?_⟩
      have hmono (k : Site d) : linkFactor g (α / 2) γ h k ≤ linkFactor g β γ h k := by
        unfold linkFactor
        have hwn : 0 ≤ Kac.weight false g.J (γ * h) (-k) / h ^ d := by
          unfold Kac.weight
          have hed : 0 ≤ edge false g.J (γ * h) (-k) :=
            (edge_bounds (mul_pos hγ hh0) false (-k) (a := 0) (b := g.long.bounded.choose)
              fun z _ => ⟨g.long.nonneg z, g.long.bounded.choose_spec z⟩).1
          positivity
        exact mul_le_mul_of_nonneg_right hβ_lo hwn
      exact ⟨(hKlam w hw).1.trans (mul_le_mul_of_nonneg_left (hmono _) (by positivity)),
        (hKlam w hw).2.trans (mul_le_mul_of_nonneg_left (hmono _) (by positivity))⟩
    -- Define the BM helpers for labelMean
    have hbm_td (b : Block d ν) : BM (fun y : Position d n => torDensity h b y) := torDensity_bm h b
    have hbm_pay (b : Block d ν) : BM (fun y : Position d n => torPay g β γ h l r c (fun a => torDensity h a y) b) := by
      unfold torPay
      have hmin : BM (fun y : Position d n => min ((torDensity h b y - l) ^ 2) ((torDensity h b y - r) ^ 2)) := by
        have h1' : BM (fun y : Position d n => (torDensity h b y - l) ^ 2) := by
          simpa only [sq] using ((hbm_td b).sub (BM.const l)).mul ((hbm_td b).sub (BM.const l))
        have h2' : BM (fun y : Position d n => (torDensity h b y - r) ^ 2) := by
          simpa only [sq] using ((hbm_td b).sub (BM.const r)).mul ((hbm_td b).sub (BM.const r))
        obtain ⟨hm1, C1, hC1⟩ := h1'; obtain ⟨hm2, C2, hC2⟩ := h2'
        refine ⟨hm1.min hm2, max C1 C2, fun y => ?_⟩
        rcases le_total ((torDensity h b y - l) ^ 2) ((torDensity h b y - r) ^ 2) with hle | hle
        · rw [min_eq_left hle]; exact (hC1 y).trans (le_max_left _ _)
        · rw [min_eq_right hle]; exact (hC2 y).trans (le_max_right _ _)
      refine ((BM.const c).mul hmin).add ((BM.const (1 / 4 : ℝ)).mul (BM.sum Finset.univ fun k _ =>
        (BM.const (h ^ d * torLowKac g β γ h k)).mul ?_))
      simpa only [sq] using ((hbm_td b).sub (hbm_td (b + k))).mul ((hbm_td b).sub (hbm_td (b + k)))
    have hbm_fΓ (lbl : Block d ν → Fin 3) :
        BM (fun y : Position d n => ((Finset.univ.filter fun b : Block d ν =>
          (∃ c_b ∈ torVisWall lbl R_w N, torDist b c_b ≤ R_w) ∧
            IsFalseLabel ζ l r (torSmooth R_sm h b y) (lbl b)).card : ℝ)) := by
      have heq : (fun y : Position d n => ((Finset.univ.filter fun b : Block d ν =>
          (∃ c_b ∈ torVisWall lbl R_w N, torDist b c_b ≤ R_w) ∧
            IsFalseLabel ζ l r (torSmooth R_sm h b y) (lbl b)).card : ℝ)) =
          fun y => ∑ b : Block d ν, if (∃ c_b ∈ torVisWall lbl R_w N, torDist b c_b ≤ R_w) ∧
            IsFalseLabel ζ l r (torSmooth R_sm h b y) (lbl b) then (1 : ℝ) else 0 := by
        funext y; simp
      rw [heq]
      refine BM.sum Finset.univ fun b _ => ?_
      refine ⟨Measurable.ite ?_ measurable_const measurable_const, 1, fun y => by split_ifs <;> norm_num⟩
      have hcont : Continuous (fun y : Position d n => torSmooth R_sm h b y) := (torSmooth_smooth R_sm h b).continuous
      have hms : MeasurableSet {y : Position d n | IsFalseLabel ζ l r (torSmooth R_sm h b y) (lbl b)} := by
        unfold IsFalseLabel
        refine (MeasurableSet.inter (MeasurableSet.const _)
            (isOpen_lt continuous_const ((hcont.sub continuous_const).abs) |>.measurableSet)).union
          ((MeasurableSet.inter (MeasurableSet.const _)
            (isOpen_lt continuous_const ((hcont.sub continuous_const).abs) |>.measurableSet)).union
          (MeasurableSet.inter (MeasurableSet.const _)
            ((isOpen_lt ((hcont.sub continuous_const).abs) continuous_const |>.measurableSet).union
              (isOpen_lt ((hcont.sub continuous_const).abs) continuous_const |>.measurableSet))))
      exact MeasurableSet.inter (MeasurableSet.const _) hms
    -- Define layer expectations W, v i, E_deep, E_fΓ, and E_seam j
    let Deep (lbl : Block d ν → Fin 3) := (torVisWall lbl R_w N).filter fun z => (5 * M + 1) * D0_n < wallDepth (torVisWall lbl R_w N) z
    let Band (i : ℕ) (lbl : Block d ν → Fin 3) := (torVisWall lbl R_w N).filter fun z =>
      (5 * (M - i) - 4) * D0_n < wallDepth (torVisWall lbl R_w N) z ∧ wallDepth (torVisWall lbl R_w N) z ≤ 5 * (M - i) * D0_n
    let fΓ_fn (y : Position d n) (lbl : Block d ν → Fin 3) : ℝ :=
      ((Finset.univ.filter fun b : Block d ν =>
        (∃ c_b ∈ torVisWall lbl R_w N, torDist b c_b ≤ R_w) ∧
          IsFalseLabel ζ l r (torSmooth R_sm h b y) (lbl b)).card : ℝ)
    let v : ℕ → ℝ := fun i => labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ
      (fun y lbl => ∑ z ∈ Band i lbl, torPay g β γ h l r c (fun a => torDensity h a y) z)
    let E_deep : ℝ := labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ
      (fun y lbl => ∑ z ∈ Deep lbl, torPay g β γ h l r c (fun a => torDensity h a y) z)
    let E_fΓ : ℝ := labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ fΓ_fn
    let seam_fn (j : ℕ) (y : Position d n) (lbl : Block d ν → Fin 3) : ℝ :=
      let P_j := buildPartition hd lbl hRw N ((5 * (M - j) - 2) * D0_n)
      ∑ b ∈ P_j.A1, ∑ c_b ∈ P_j.A0, (h ^ d * torLowKac g β γ h (c_b - b)) *
        (((torDensity h b y - l) ^ 2 + (torDensity h c_b y - l) ^ 2) / 2) +
      ∑ b ∈ P_j.A2, ∑ c_b ∈ P_j.A0, (h ^ d * torLowKac g β γ h (c_b - b)) *
        (((torDensity h b y - r) ^ 2 + (torDensity h c_b y - r) ^ 2) / 2)
    let E_seam : ℕ → ℝ := fun j => labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ (seam_fn j)
    have hbm_seam (j : ℕ) (lbl : Block d ν → Fin 3) : BM (fun y => seam_fn j y lbl) := by
      unfold seam_fn
      let P_j := buildPartition hd lbl hRw N ((5 * (M - j) - 2) * D0_n)
      have h1' : BM (fun y => ∑ b ∈ P_j.A1, ∑ c_b ∈ P_j.A0, (h ^ d * torLowKac g β γ h (c_b - b)) *
          (((torDensity h b y - l) ^ 2 + (torDensity h c_b y - l) ^ 2) / 2)) :=
        (BM.sum P_j.A1 fun b _ => BM.sum P_j.A0 fun c_b _ => (BM.const (h ^ d * torLowKac g β γ h (c_b - b))).mul
          ((((((hbm_td b).sub (BM.const l)).mul ((hbm_td b).sub (BM.const l))).add
            (((hbm_td c_b).sub (BM.const l)).mul ((hbm_td c_b).sub (BM.const l)))).mul (BM.const (1 / 2 : ℝ))))).congr
          (fun y => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c_b _ => by ring)
      have h2' : BM (fun y => ∑ b ∈ P_j.A2, ∑ c_b ∈ P_j.A0, (h ^ d * torLowKac g β γ h (c_b - b)) *
          (((torDensity h b y - r) ^ 2 + (torDensity h c_b y - r) ^ 2) / 2)) :=
        (BM.sum P_j.A2 fun b _ => BM.sum P_j.A0 fun c_b _ => (BM.const (h ^ d * torLowKac g β γ h (c_b - b))).mul
          ((((((hbm_td b).sub (BM.const r)).mul ((hbm_td b).sub (BM.const r))).add
            (((hbm_td c_b).sub (BM.const r)).mul ((hbm_td c_b).sub (BM.const r)))).mul (BM.const (1 / 2 : ℝ))))).congr
          (fun y => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c_b _ => by ring)
      exact h1'.add h2'
    -- Apply pointwise_layers_and_seam and integrate via labelMean_mono_ae!
    have hW_nn : 0 ≤ W := by
      have h0 := labelMean_mono_ae (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) hψ hζ0 u
        (fun _ => BM.const 0) (fun lbl => BM.const ((torVisWall lbl R_w N).card : ℝ))
        (fun _ _ _ _ => Nat.cast_nonneg _)
      rwa [labelMean_const] at h0
    have hv_nn (i : ℕ) : 0 ≤ v i := by
      have h0 := labelMean_mono_ae (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) hψ hζ0 u
        (fun _ => BM.const 0) (fun lbl => BM.sum (Band i lbl) fun z _ => hbm_pay z)
        (fun y _ _ lbl => Finset.sum_nonneg fun z _ => torPay_nonneg g hβ_pos hγ hh0 hc.le _ z)
      rwa [labelMean_const] at h0
    have hv_sum : ∑ i ∈ Finset.range M, v i ≤ C_pay * W := by
      rw [← labelMean_finset_sum hψ hζ0 u (Finset.range M)
        (fun i y lbl => ∑ z ∈ Band i lbl, torPay g β γ h l r c (fun a => torDensity h a y) z)
        (fun i _ lbl => BM.sum (Band i lbl) fun z _ => hbm_pay z)]
      have hle := labelMean_mono_ae (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) hψ hζ0 u
        (fun lbl => BM.sum (Finset.range M) fun i _ => BM.sum (Band i lbl) fun z _ => hbm_pay z)
        (fun lbl => BM.const (C_pay * ((torVisWall lbl R_w N).card : ℝ)))
        (fun y hy_sep hy_cube lbl => by
          have hpt := (pointwise_layers_and_seam hd g hβ_pos hγ hh h1 hγh hR hlr rfl hc hbcn hKb
            hM hD0 hR_range hRJ hs1 hsJ hν_big h2R_lip hsm_lip_bd hpatch_β y hy_sep hy_cube lbl (N := N)).2.1
          have hC_le : c * Cap ^ 2 + 1 / 4 * β * (2 * M₀) ^ 2 ≤ C_pay := by
            unfold C_pay; nlinarith [sq_nonneg (2 * M₀)]
          have hB_eq : ∀ i, Band i lbl = (torVisWall lbl R_w N).filter fun z =>
              (5 * (M - i) - 4) * D0_n < wallDepth (torVisWall lbl R_w N) z ∧
              wallDepth (torVisWall lbl R_w N) z ≤ 5 * (M - i) * D0_n := fun i => by ext z; simp [Band]
          simp_rw [hB_eq]
          exact hpt.trans (mul_le_mul_of_nonneg_right hC_le (Nat.cast_nonneg _)))
      rwa [labelMean_const_mul] at hle
    let C_f_deep : ℝ := (c_mid / 2) * ((2 * s_lip + 1 : ℕ) : ℝ) ^ d
    have hdeep_le : b_deep / (M : ℝ) ^ d * W ≤ E_deep + C_f_deep * E_fΓ := by
      have h1_ratio : b_deep / (M : ℝ) ^ d ≤
          (c_mid / 2) * ((2 * s_lip + 1 : ℕ) : ℝ) ^ d / ((2 * (R_w + D0_n) + 1 : ℕ) : ℝ) ^ d := by
        have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
        have hpow : (r_lip t_box / (16 * (M : ℝ))) ^ d * (c_mid / 2) = b_deep / (M : ℝ) ^ d := by
          unfold b_deep; rw [div_pow, div_pow, mul_pow]; field_simp [hM_pos.ne']
        rw [← hpow]; exact hratio
      have h2_ratio : (c_mid / 2) * ((2 * s_lip + 1 : ℕ) : ℝ) ^ d * ((2 * R_w + 1 : ℕ) : ℝ) ^ d /
          ((2 * (R_w + D0_n) + 1 : ℕ) : ℝ) ^ d ≤ C_f_deep := by
        unfold C_f_deep
        have hden : (0 : ℝ) < ((2 * (R_w + D0_n) + 1 : ℕ) : ℝ) ^ d := by positivity
        rw [div_le_iff₀ hden]
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ d) (by positivity)
        exact_mod_cast (show 2 * R_w + 1 ≤ 2 * (R_w + D0_n) + 1 by omega)
      have hle := labelMean_mono_ae (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) hψ hζ0 u
        (fun lbl => BM.const ((b_deep / (M : ℝ) ^ d) * ((torVisWall lbl R_w N).card : ℝ)))
        (fun lbl => (BM.sum (Deep lbl) fun z _ => hbm_pay z).add ((BM.const C_f_deep).mul (hbm_fΓ lbl)))
        (fun y hy_sep hy_cube lbl => by
          have hpt := (pointwise_layers_and_seam hd g hβ_pos hγ hh h1 hγh hR hlr rfl hc hbcn hKb
            hM hD0 hR_range hRJ hs1 hsJ hν_big h2R_lip hsm_lip_bd hpatch_β y hy_sep hy_cube lbl (N := N)).2.2.1
          have hD_eq : Deep lbl = (torVisWall lbl R_w N).filter fun z =>
              (5 * M + 1) * D0_n < wallDepth (torVisWall lbl R_w N) z := by ext z; simp [Deep]
          have hf_eq : ((@Finset.filter (Block d ν) (fun b =>
              (∃ c_b ∈ torVisWall lbl R_w N, torDist b c_b ≤ R_w) ∧
                IsFalseLabel ζ l r (torSmooth R_sm h b y) (lbl b)) (Classical.decPred _) Finset.univ).card : ℝ) =
              ((Finset.univ.filter fun b : Block d ν =>
                (∃ c_b ∈ torVisWall lbl R_w N, torDist b c_b ≤ R_w) ∧
                  IsFalseLabel ζ l r (torSmooth R_sm h b y) (lbl b)).card : ℝ) := by
            congr 1; congr 1; ext b; simp
          rw [hD_eq, ← hf_eq]
          have hW1 := mul_le_mul_of_nonneg_right h1_ratio (Nat.cast_nonneg (α := ℝ) (torVisWall lbl R_w N).card)
          have hf1 := mul_le_mul_of_nonneg_right h2_ratio
            (Nat.cast_nonneg (α := ℝ) (@Finset.filter (Block d ν) (fun b =>
              (∃ c_b ∈ torVisWall lbl R_w N, torDist b c_b ≤ R_w) ∧
                IsFalseLabel ζ l r (torSmooth R_sm h b y) (lbl b)) (Classical.decPred _) Finset.univ).card)
          change (c_mid / 2) * ((2 * s_lip + 1 : ℕ) : ℝ) ^ d / ((2 * (R_w + D0_n) + 1 : ℕ) : ℝ) ^ d *
              ((torVisWall lbl R_w N).card : ℝ) -
            (c_mid / 2) * ((2 * s_lip + 1 : ℕ) : ℝ) ^ d * ((2 * R_w + 1 : ℕ) : ℝ) ^ d /
              ((2 * (R_w + D0_n) + 1 : ℕ) : ℝ) ^ d *
              ((@Finset.filter (Block d ν) (fun b =>
                (∃ c_b ∈ torVisWall lbl R_w N, torDist b c_b ≤ R_w) ∧
                  IsFalseLabel ζ l r (torSmooth R_sm h b y) (lbl b)) (Classical.decPred _) Finset.univ).card : ℝ) ≤
            ∑ z ∈ (torVisWall lbl R_w N).filter (fun z => (5 * M + 1) * D0_n < wallDepth (torVisWall lbl R_w N) z),
              torPay g β γ h l r c (fun a => torDensity h a y) z at hpt
          linarith)
      rw [labelMean_const_mul, labelMean_add hψ hζ0 u (fun lbl => BM.sum (Deep lbl) fun z _ => hbm_pay z)
        (fun lbl => (BM.const C_f_deep).mul (hbm_fΓ lbl)), labelMean_const_mul] at hle
      exact hle
    have hseam_le (j : ℕ) (hj : j < M) : E_seam j - β * Cap ^ 2 * E_fΓ ≤ (2 * α * C₂) * v j := by
      have hle := labelMean_mono_ae (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) hψ hζ0 u
        (hbm_seam j)
        (fun lbl => ((BM.const (2 * α * C₂)).mul (BM.sum (Band j lbl) fun z _ => hbm_pay z)).add
          ((BM.const (β * Cap ^ 2)).mul (hbm_fΓ lbl)))
        (fun y hy_sep hy_cube lbl => by
          have hpt := (pointwise_layers_and_seam hd g hβ_pos hγ hh h1 hγh hR hlr rfl hc hbcn hKb
            hM hD0 hR_range hRJ hs1 hsJ hν_big h2R_lip hsm_lip_bd hpatch_β y hy_sep hy_cube lbl (N := N)).2.2.2 j hj
          have hB_eq : Band j lbl = (torVisWall lbl R_w N).filter fun z =>
              (5 * (M - j) - 4) * D0_n < wallDepth (torVisWall lbl R_w N) z ∧
              wallDepth (torVisWall lbl R_w N) z ≤ 5 * (M - j) * D0_n := by ext z; simp [Band]
          have hf_eq : ((@Finset.filter (Block d ν) (fun b =>
              (∃ c_b ∈ torVisWall lbl R_w N, torDist b c_b ≤ R_w) ∧
                IsFalseLabel ζ l r (torSmooth R_sm h b y) (lbl b)) (Classical.decPred _) Finset.univ).card : ℝ) =
              ((Finset.univ.filter fun b : Block d ν =>
                (∃ c_b ∈ torVisWall lbl R_w N, torDist b c_b ≤ R_w) ∧
                  IsFalseLabel ζ l r (torSmooth R_sm h b y) (lbl b)).card : ℝ) := by
            congr 1; congr 1; ext b; simp
          rw [hB_eq, ← hf_eq]
          dsimp only [seam_fn]
          have hsum_nn : 0 ≤ ∑ z ∈ (torVisWall lbl R_w N).filter (fun z =>
              (5 * (M - j) - 4) * D0_n < wallDepth (torVisWall lbl R_w N) z ∧
              wallDepth (torVisWall lbl R_w N) z ≤ 5 * (M - j) * D0_n),
              torPay g β γ h l r c (fun a => torDensity h a y) z :=
            Finset.sum_nonneg fun z _ => torPay_nonneg g hβ_pos hγ hh0 hc.le _ z
          have hβC2 : β * C₂ ≤ 2 * α * C₂ := mul_le_mul_of_nonneg_right hβ_hi hC2.le
          have := mul_le_mul_of_nonneg_right hβC2 hsum_nn
          linarith)
      rw [labelMean_add hψ hζ0 u (fun lbl => (BM.const (2 * α * C₂)).mul (BM.sum (Band j lbl) fun z _ => hbm_pay z))
        (fun lbl => (BM.const (β * Cap ^ 2)).mul (hbm_fΓ lbl)), labelMean_const_mul, labelMean_const_mul] at hle
      linarith
    -- Invoke WallLayer.choose_cut to pick ONE global j₀ < M!
    obtain ⟨j₀, hj₀, hcut_win⟩ := hchoose W hW_nn v
      (fun j => E_deep + C_f_deep * E_fΓ + ∑ i ∈ Finset.range j, v i)
      (fun j => E_seam j - β * Cap ^ 2 * E_fΓ)
      hv_nn hv_sum
      (fun j _ => by linarith [hdeep_le])
      (fun j hj => hseam_le j hj)
    -- Now fix cutD, Q, D, hQ, sys for this j₀!
    let cutD : ℕ := (5 * (M - j₀) - 2) * D0_n
    let Q := torPartProb (ν := ν) (n := n) hd ψ B ζ l r R_sm h hRw N cutD
    obtain ⟨D, hD, hQ⟩ := torPartProb_outcome (ν := ν) (n := n) hd hψ hB hζ0 hR hh1 h2R hRw N cutD
    obtain ⟨sys⟩ := hsys cutD D hD hQ
    obtain ⟨β', hβ'_nn, hβ'_sum, hβ'_supp, hβ'_bd⟩ :=
      tor_pair_approx g hβ_pos hγ hh h1 hν_kac u Q hQ
    -- Add torSpread 0 at k = 0 to satisfy hsp0!
    let sp0 : ℝ := torSpread (ν := ν) g β γ h 0 * (((d : ℝ) + 3) ^ d) ^ 2 * h ^ d
    have hsp0_nn : 0 ≤ sp0 := mul_nonneg (mul_nonneg (torSpread_nonneg g hβ_pos hγ hh0 0) (sq_nonneg _)) hhd_pos.le
    have hsp0_le : sp0 ≤ β * (((d : ℝ) + 3) ^ d) ^ 2 * Glue.oscillation g (γ * h) := by
      have h1s : torSpread (ν := ν) g β γ h 0 ≤ ∑ k : Block d ν, torSpread (ν := ν) g β γ h k :=
        Finset.single_le_sum (fun k _ => torSpread_nonneg g hβ_pos hγ hh0 k) (Finset.mem_univ 0)
      have h2s := torSpread_sum_le g hβ_pos hγ hh0 h1 (ν := ν)
      have h3s : torSpread (ν := ν) g β γ h 0 * h ^ d ≤ β * Glue.oscillation g (γ * h) := by
        have h1' := mul_le_mul_of_nonneg_right h1s hhd_pos.le
        have h2' := mul_le_mul_of_nonneg_right h2s hhd_pos.le
        rw [mul_assoc, div_mul_cancel₀ _ hhd_pos.ne'] at h2'
        exact h1'.trans h2'
      unfold sp0
      calc torSpread (ν := ν) g β γ h 0 * (((d : ℝ) + 3) ^ d) ^ 2 * h ^ d
          = (torSpread (ν := ν) g β γ h 0 * h ^ d) * (((d : ℝ) + 3) ^ d) ^ 2 := by ring
        _ ≤ (β * Glue.oscillation g (γ * h)) * (((d : ℝ) + 3) ^ d) ^ 2 := mul_le_mul_of_nonneg_right h3s (sq_nonneg _)
        _ = _ := by ring
    let β'' : Block d ν → ℝ := fun k => β' k + if k = 0 then sp0 else 0
    let ε_pair : ℝ := (3 : ℝ) ^ d * phiInterC g / h + 2 * β * (((d : ℝ) + 3) ^ d) ^ 2 * Glue.oscillation g (γ * h)
    have hβ''_nn (k : Block d ν) : 0 ≤ β'' k := add_nonneg (hβ'_nn k) (by split_ifs <;> linarith)
    have hβ''_sum : ∑ k : Block d ν, β'' k ≤ ε_pair := by
      unfold β'' ε_pair
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ 0]
      simp only [Finset.mem_univ, ite_true]
      linarith
    have hβ''_supp (k : Block d ν) (hk_far : ⌈1 / (γ * h)⌉₊ + 2 < torDist k 0) : β'' k = 0 := by
      unfold β''
      have hne0 : k ≠ 0 := by rintro rfl; rw [torDist_self] at hk_far; omega
      rw [hβ'_supp k hk_far, ite_eq_right hne0, add_zero]
    have hβ''_bd (P_part : TorPartition d ν) (hP : 0 < measProb u Q P_part) (b c_b : Block d ν) (hne : b ≠ c_b) :
        |-measPair (β := β) (γ := γ) u Q P_part b c_b -
          h ^ d * (h ^ d * torLowKac g β γ h (c_b - b)) *
            measMean u Q P_part (fun y => torDensity h b y * torDensity h c_b y)| ≤ β'' (c_b - b) * h ^ d := by
      have hle : β' (c_b - b) ≤ β'' (c_b - b) := by unfold β''; split_ifs <;> linarith
      exact (hβ'_bd P_part hP b c_b hne).trans (mul_le_mul_of_nonneg_right hle hhd_pos.le)
    have hsp0'' : torSpread (ν := ν) g β γ h 0 * (((d : ℝ) + 3) ^ d) ^ 2 * h ^ d ≤ β'' 0 := by
      unfold β'' sp0; simp only [ite_true]; linarith [hβ'_nn 0]
    -- Apply payoff_partition_lower!
    have hpart_valid (P_part : TorPartition d ν) (hP : 0 < measProb u Q P_part) :
        Disjoint P_part.A0 P_part.A1 ∧ Disjoint P_part.A0 P_part.A2 ∧ Disjoint P_part.A1 P_part.A2 ∧
        P_part.A0 ∪ P_part.A1 ∪ P_part.A2 = Finset.univ ∧
        ∀ b ∈ P_part.A1, ∀ c_b ∈ P_part.A2, ⌈1 / (γ * h)⌉₊ + 2 < torDist b c_b := by
      -- Since measProb u Q P_part > 0, Q P_part is not identically 0, so P_part is in the image of buildPartition!
      have hex_lbl : ∃ lbl : Block d ν → Fin 3, buildPartition hd lbl hRw N cutD = P_part := by
        by_contra hnone
        push Not at hnone
        have hQ0 : ∀ y, Q P_part y = 0 := fun y => by
          unfold Q torPartProb partitionProb
          exact Finset.sum_eq_zero fun lbl hlbl => (hnone lbl (Finset.mem_filter.mp hlbl).2).elim
        have hm0 : measProb u Q P_part = 0 := by
          unfold measProb Slice.meanPotential; simp [hQ0]
        linarith
      obtain ⟨lbl, rfl⟩ := hex_lbl
      have hd_all := buildPartition_disjoint hd lbl hRw N cutD
      have hRν : R_w ≤ ν := by omega
      have hcut_2 : 2 * cutD + D0_n ≤ 2 * R_w := by
        have : 2 * (5 * (M - j₀) - 2) + 1 ≤ 2 * (5 * M + 2) := by omega
        have := Nat.mul_le_mul_right D0_n this
        unfold cutD R_w; linarith
      have hcut_R : cutD ≤ R_w := by
        have : 5 * (M - j₀) - 2 ≤ 5 * M + 2 := by omega
        have := Nat.mul_le_mul_right D0_n this
        unfold cutD R_w; linarith
      have hap := buildPartition_apart hd lbl hRw N cutD D0_n hRν hcut_2 hcut_R
      exact ⟨hd_all.1, hd_all.2.1, hd_all.2.2.1, hd_all.2.2.2,
        fun b hb c_b hc_b => lt_of_le_of_lt hR_range (hap b hb c_b hc_b)⟩
    have hsb_Q := hsb_all (ν := ν) (n := n) (Z := TorPartition d ν) u Q hD hQ sys hh hCcor hxτ hβs
    have hpl := payoff_partition_lower hβ_pos hγ hh h1 hν_kac u Q hD hQ
      (torPartProb_sum hd ψ B ζ l r R_sm h hRw N cutD) sys hsb_Q
      hβ''_nn hβ''_sum hβ''_supp hβ''_bd hsp0'' id hpart_valid
    dsimp only [id_eq] at hpl
    -- Now bound the 4 terms in hpl!
    -- (1) E[|A0|] ≤ W (since buildPartition.A0 ⊆ Γ)!
    have hA0_le_W : ∑ P_part : TorPartition d ν, measProb u Q P_part * (P_part.A0.card : ℝ) ≤ W := by
      have heq_A0 : ∑ P_part : TorPartition d ν, measProb u Q P_part * (P_part.A0.card : ℝ) =
          labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ
            (fun _ lbl => ((buildPartition hd lbl hRw N cutD).A0.card : ℝ)) := by
        have h := expected_partition_eq_labelMean hd u hRw N cutD hQ
          (fun P_part _ => (P_part.A0.card : ℝ)) (fun P_part => BM.const _)
        rw [← h]
        refine Finset.sum_congr rfl fun P_part _ => ?_
        rcases (measProb_nonneg hQ P_part).eq_or_lt with hz0 | hz
        · rw [← hz0]; simp
        · rw [measMean_const hz]
      rw [heq_A0]
      refine labelMean_mono_ae (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) hψ hζ0 u
        (fun lbl => BM.const _) (fun lbl => BM.const _) fun _ _ _ lbl => ?_
      have hsub : (buildPartition hd lbl hRw N cutD).A0 ⊆ torVisWall lbl R_w N := fun b hb => by
        by_contra hnot
        have hspec := (tor_domain_types hd lbl hRw N).2.choose_spec
        have h12 : torType hd lbl hRw N b = 1 ∨ torType hd lbl hRw N b = 2 := by
          rw [torType_eq_choose hd lbl hRw N hnot]; exact hspec.1 b hnot
        simp only [buildPartition, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_filter, not_or] at hb
        rcases h12 with h1' | h2'
        · exact hb.1.1 ⟨hnot, h1'⟩
        · exact hb.2.1 ⟨hnot, h2'⟩
      exact_mod_cast Finset.card_le_card hsub
    -- (2) Payment - seamLoss ≥ h^d * (2 * c₃ * W - C_fΓ * E_fΓ)!
    let paySeam (P_part : TorPartition d ν) (y : Position d n) : ℝ :=
      c * ∑ b ∈ P_part.A0, min ((torDensity h b y - l) ^ 2) ((torDensity h b y - r) ^ 2) +
      (1 / 4) * ∑ b ∈ P_part.A0, ∑ c_b ∈ P_part.A0, (h ^ d * torLowKac g β γ h (c_b - b)) *
        (torDensity h b y - torDensity h c_b y) ^ 2 -
      (∑ b ∈ P_part.A1, ∑ c_b ∈ P_part.A0, (h ^ d * torLowKac g β γ h (c_b - b)) *
        (((torDensity h b y - l) ^ 2 + (torDensity h c_b y - l) ^ 2) / 2) +
       ∑ b ∈ P_part.A2, ∑ c_b ∈ P_part.A0, (h ^ d * torLowKac g β γ h (c_b - b)) *
        (((torDensity h b y - r) ^ 2 + (torDensity h c_b y - r) ^ 2) / 2))
    have hbm_min (b : Block d ν) : BM (fun y : Position d n => min ((torDensity h b y - l) ^ 2) ((torDensity h b y - r) ^ 2)) := by
      have h1' : BM (fun y : Position d n => (torDensity h b y - l) ^ 2) := by
        simpa only [sq] using ((hbm_td b).sub (BM.const l)).mul ((hbm_td b).sub (BM.const l))
      have h2' : BM (fun y : Position d n => (torDensity h b y - r) ^ 2) := by
        simpa only [sq] using ((hbm_td b).sub (BM.const r)).mul ((hbm_td b).sub (BM.const r))
      obtain ⟨hm1, C1, hC1⟩ := h1'; obtain ⟨hm2, C2, hC2⟩ := h2'
      refine ⟨hm1.min hm2, max C1 C2, fun y => ?_⟩
      rcases le_total ((torDensity h b y - l) ^ 2) ((torDensity h b y - r) ^ 2) with hle | hle
      · rw [min_eq_left hle]; exact (hC1 y).trans (le_max_left _ _)
      · rw [min_eq_right hle]; exact (hC2 y).trans (le_max_right _ _)
    have hbm_paySeam (P_part : TorPartition d ν) : BM (paySeam P_part) := by
      unfold paySeam
      have hA : BM (fun y => c * ∑ b ∈ P_part.A0, min ((torDensity h b y - l) ^ 2) ((torDensity h b y - r) ^ 2)) :=
        (BM.const c).mul (BM.sum P_part.A0 fun b _ => hbm_min b)
      have hB' : BM (fun y => (1 / 4 : ℝ) * ∑ b ∈ P_part.A0, ∑ c_b ∈ P_part.A0,
          (h ^ d * torLowKac g β γ h (c_b - b)) * (torDensity h b y - torDensity h c_b y) ^ 2) :=
        (BM.const _).mul (BM.sum P_part.A0 fun b _ => BM.sum P_part.A0 fun c_b _ => (BM.const _).mul
          (by simpa only [sq] using ((hbm_td b).sub (hbm_td c_b)).mul ((hbm_td b).sub (hbm_td c_b))))
      have hC1 : BM (fun y => ∑ b ∈ P_part.A1, ∑ c_b ∈ P_part.A0, (h ^ d * torLowKac g β γ h (c_b - b)) *
          (((torDensity h b y - l) ^ 2 + (torDensity h c_b y - l) ^ 2) / 2)) :=
        (BM.sum P_part.A1 fun b _ => BM.sum P_part.A0 fun c_b _ =>
          (BM.const (h ^ d * torLowKac g β γ h (c_b - b))).mul
          ((((((hbm_td b).sub (BM.const l)).mul ((hbm_td b).sub (BM.const l))).add
            (((hbm_td c_b).sub (BM.const l)).mul ((hbm_td c_b).sub (BM.const l)))).mul (BM.const (1 / 2 : ℝ))))).congr
          (fun y => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
      have hC2' : BM (fun y => ∑ b ∈ P_part.A2, ∑ c_b ∈ P_part.A0, (h ^ d * torLowKac g β γ h (c_b - b)) *
          (((torDensity h b y - r) ^ 2 + (torDensity h c_b y - r) ^ 2) / 2)) :=
        (BM.sum P_part.A2 fun b _ => BM.sum P_part.A0 fun c_b _ =>
          (BM.const (h ^ d * torLowKac g β γ h (c_b - b))).mul
          ((((((hbm_td b).sub (BM.const r)).mul ((hbm_td b).sub (BM.const r))).add
            (((hbm_td c_b).sub (BM.const r)).mul ((hbm_td c_b).sub (BM.const r)))).mul (BM.const (1 / 2 : ℝ))))).congr
          (fun y => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
      exact (hA.add hB').sub (hC1.add hC2')
    have hps_eq :
        ∑ P_part : TorPartition d ν, measProb u Q P_part * (
          c * h ^ d * ∑ b ∈ P_part.A0, measMean u Q P_part (fun y => min ((torDensity h b y - l) ^ 2) ((torDensity h b y - r) ^ 2)) +
          (1 / 4) * h ^ d * ∑ b ∈ P_part.A0, ∑ c_b ∈ P_part.A0, (h ^ d * torLowKac g β γ h (c_b - b)) *
            measMean u Q P_part (fun y => (torDensity h b y - torDensity h c_b y) ^ 2) -
          seamLoss (β := β) (γ := γ) u Q l r P_part P_part) =
        h ^ d * labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ
          (fun y lbl => paySeam (buildPartition hd lbl hRw N cutD) y) := by
      rw [← expected_partition_eq_labelMean hd u hRw N cutD hQ paySeam hbm_paySeam, Finset.mul_sum]
      refine Finset.sum_congr rfl fun P_part _ => ?_
      rw [mul_left_comm (h ^ d)]; congr 1
      unfold seamLoss paySeam
      have hM1 : measMean u Q P_part (fun y => c * ∑ b ∈ P_part.A0, min ((torDensity h b y - l) ^ 2) ((torDensity h b y - r) ^ 2)) =
          c * ∑ b ∈ P_part.A0, measMean u Q P_part (fun y => min ((torDensity h b y - l) ^ 2) ((torDensity h b y - r) ^ 2)) := by
        rw [measMean_const_mul, measMean_finset_sum (hQ P_part) _ _ fun b _ => hbm_min b]
      have hM2 : measMean u Q P_part (fun y => (1 / 4 : ℝ) * ∑ b ∈ P_part.A0, ∑ c_b ∈ P_part.A0,
            (h ^ d * torLowKac g β γ h (c_b - b)) * (torDensity h b y - torDensity h c_b y) ^ 2) =
          (1 / 4 : ℝ) * ∑ b ∈ P_part.A0, ∑ c_b ∈ P_part.A0, (h ^ d * torLowKac g β γ h (c_b - b)) *
            measMean u Q P_part (fun y => (torDensity h b y - torDensity h c_b y) ^ 2) := by
        rw [measMean_const_mul, measMean_finset_sum (hQ P_part) _ _ fun b _ =>
          BM.sum _ fun c_b _ => (BM.const _).mul (by simpa only [sq] using ((hbm_td b).sub (hbm_td c_b)).mul ((hbm_td b).sub (hbm_td c_b)))]
        congr 1; refine Finset.sum_congr rfl fun b _ => ?_
        rw [measMean_finset_sum (hQ P_part) _ _ fun c_b _ =>
          (BM.const _).mul (by simpa only [sq] using ((hbm_td b).sub (hbm_td c_b)).mul ((hbm_td b).sub (hbm_td c_b)))]
        refine Finset.sum_congr rfl fun c_b _ => measMean_const_mul _ _
      have hM3 (S : Finset (Block d ν)) (ρ : ℝ) :
          measMean u Q P_part (fun y => ∑ b ∈ S, ∑ c_b ∈ P_part.A0, (h ^ d * torLowKac g β γ h (c_b - b)) *
            (((torDensity h b y - ρ) ^ 2 + (torDensity h c_b y - ρ) ^ 2) / 2)) =
          ∑ b ∈ S, ∑ c_b ∈ P_part.A0, (h ^ d * torLowKac g β γ h (c_b - b)) *
            ((measMean u Q P_part (fun y => (torDensity h b y - ρ) ^ 2) +
              measMean u Q P_part (fun y => (torDensity h c_b y - ρ) ^ 2)) / 2) := by
        have hsq (a : Block d ν) : BM (fun y : Position d n => (torDensity h a y - ρ) ^ 2) := by
          simpa only [sq] using ((hbm_td a).sub (BM.const ρ)).mul ((hbm_td a).sub (BM.const ρ))
        have hbm_t (b c_b : Block d ν) : BM (fun y => (h ^ d * torLowKac g β γ h (c_b - b)) *
            (((torDensity h b y - ρ) ^ 2 + (torDensity h c_b y - ρ) ^ 2) / 2)) :=
          ((BM.const (h ^ d * torLowKac g β γ h (c_b - b))).mul (((hsq b).add (hsq c_b)).mul (BM.const (1 / 2 : ℝ)))).congr
            (fun y => by ring)
        rw [measMean_finset_sum (hQ P_part) _ _ fun b _ => BM.sum _ fun c_b _ => hbm_t b c_b]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [measMean_finset_sum (hQ P_part) _ _ fun c_b _ => hbm_t b c_b]
        refine Finset.sum_congr rfl fun c_b _ => ?_
        rw [measMean_const_mul]
        congr 1
        have hdiv : (fun y : Position d n => ((torDensity h b y - ρ) ^ 2 + (torDensity h c_b y - ρ) ^ 2) / 2) =
            fun y : Position d n => (1 / 2 : ℝ) * ((torDensity h b y - ρ) ^ 2 + (torDensity h c_b y - ρ) ^ 2) := by funext y; ring
        rw [hdiv, measMean_const_mul, measMean_add (hQ P_part) (hsq b) (hsq c_b)]; ring
      have hA : BM (fun y => c * ∑ b ∈ P_part.A0, min ((torDensity h b y - l) ^ 2) ((torDensity h b y - r) ^ 2)) :=
        (BM.const c).mul (BM.sum P_part.A0 fun b _ => hbm_min b)
      have hB' : BM (fun y => (1 / 4 : ℝ) * ∑ b ∈ P_part.A0, ∑ c_b ∈ P_part.A0,
          (h ^ d * torLowKac g β γ h (c_b - b)) * (torDensity h b y - torDensity h c_b y) ^ 2) :=
        (BM.const _).mul (BM.sum P_part.A0 fun b _ => BM.sum P_part.A0 fun c_b _ => (BM.const _).mul
          (by simpa only [sq] using ((hbm_td b).sub (hbm_td c_b)).mul ((hbm_td b).sub (hbm_td c_b))))
      have hC1 : BM (fun y => ∑ b ∈ P_part.A1, ∑ c_b ∈ P_part.A0, (h ^ d * torLowKac g β γ h (c_b - b)) *
          (((torDensity h b y - l) ^ 2 + (torDensity h c_b y - l) ^ 2) / 2)) :=
        (BM.sum P_part.A1 fun b _ => BM.sum P_part.A0 fun c_b _ =>
          (BM.const (h ^ d * torLowKac g β γ h (c_b - b))).mul
          ((((((hbm_td b).sub (BM.const l)).mul ((hbm_td b).sub (BM.const l))).add
            (((hbm_td c_b).sub (BM.const l)).mul ((hbm_td c_b).sub (BM.const l)))).mul (BM.const (1 / 2 : ℝ))))).congr
          (fun y => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
      have hC2' : BM (fun y => ∑ b ∈ P_part.A2, ∑ c_b ∈ P_part.A0, (h ^ d * torLowKac g β γ h (c_b - b)) *
          (((torDensity h b y - r) ^ 2 + (torDensity h c_b y - r) ^ 2) / 2)) :=
        (BM.sum P_part.A2 fun b _ => BM.sum P_part.A0 fun c_b _ =>
          (BM.const (h ^ d * torLowKac g β γ h (c_b - b))).mul
          ((((((hbm_td b).sub (BM.const r)).mul ((hbm_td b).sub (BM.const r))).add
            (((hbm_td c_b).sub (BM.const r)).mul ((hbm_td c_b).sub (BM.const r)))).mul (BM.const (1 / 2 : ℝ))))).congr
          (fun y => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
      rw [measMean_sub (hQ P_part) (hA.add hB') (hC1.add hC2'),
        measMean_add (hQ P_part) hA hB', measMean_add (hQ P_part) hC1 hC2',
        hM1, hM2, hM3 P_part.A1 l, hM3 P_part.A2 r]
      ring
    have hps_ge : 2 * c₃ * W - (C_f_deep + β * Cap ^ 2) * E_fΓ ≤
        labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ
          (fun y lbl => paySeam (buildPartition hd lbl hRw N cutD) y) := by
      have hpt_le : ∀ y, separated y → (∀ k, y k ∈ cube d ((ν : ℝ) * h)) → ∀ lbl : Block d ν → Fin 3,
          (∑ z ∈ Deep lbl, torPay g β γ h l r c (fun a => torDensity h a y) z +
            ∑ i ∈ Finset.range j₀, ∑ z ∈ Band i lbl, torPay g β γ h l r c (fun a => torDensity h a y) z) -
            seam_fn j₀ y lbl ≤
          paySeam (buildPartition hd lbl hRw N cutD) y := by
        intro y hy_sep hy_cube lbl
        have hpt := (pointwise_layers_and_seam (N := N) hd g hβ_pos hγ hh h1 hγh hR hlr rfl hc hbcn hKb
          hM hD0 hR_range hRJ hs1 hsJ hν_big h2R_lip hsm_lip_bd hpatch_β y hy_sep hy_cube lbl).1 j₀ hj₀
        change ∑ z ∈ Deep lbl, torPay g β γ h l r c (fun a => torDensity h a y) z +
            ∑ i ∈ Finset.range j₀, ∑ z ∈ Band i lbl, torPay g β γ h l r c (fun a => torDensity h a y) z ≤
          c * ∑ b ∈ (buildPartition hd lbl hRw N cutD).A0, min ((torDensity h b y - l) ^ 2) ((torDensity h b y - r) ^ 2) +
          1 / 4 * ∑ b ∈ (buildPartition hd lbl hRw N cutD).A0, ∑ c_b ∈ (buildPartition hd lbl hRw N cutD).A0,
            h ^ d * torLowKac g β γ h (c_b - b) * (torDensity h b y - torDensity h c_b y) ^ 2 at hpt
        have hse : seam_fn j₀ y lbl =
            ∑ b ∈ (buildPartition hd lbl hRw N cutD).A1,
                ∑ c_b ∈ (buildPartition hd lbl hRw N cutD).A0,
                  h ^ d * torLowKac g β γ h (c_b - b) * (((torDensity h b y - l) ^ 2 + (torDensity h c_b y - l) ^ 2) / 2) +
              ∑ b ∈ (buildPartition hd lbl hRw N cutD).A2,
                ∑ c_b ∈ (buildPartition hd lbl hRw N cutD).A0,
                  h ^ d * torLowKac g β γ h (c_b - b) * (((torDensity h b y - r) ^ 2 + (torDensity h c_b y - r) ^ 2) / 2) := rfl
        dsimp only [paySeam]
        rw [hse]
        exact sub_le_sub_right hpt _
      have hge := labelMean_mono_ae (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) hψ hζ0 u
        (fun lbl => ((BM.sum (Deep lbl) fun z _ => hbm_pay z).add
          (BM.sum (Finset.range j₀) fun i _ => BM.sum (Band i lbl) fun z _ => hbm_pay z)).sub (hbm_seam j₀ lbl))
        (fun lbl => hbm_paySeam (buildPartition hd lbl hRw N cutD))
        hpt_le
      rw [labelMean_sub hψ hζ0 u
        (fun lbl => (BM.sum (Deep lbl) fun z _ => hbm_pay z).add (BM.sum (Finset.range j₀) fun i _ => BM.sum (Band i lbl) fun z _ => hbm_pay z))
        (hbm_seam j₀),
        labelMean_add hψ hζ0 u (fun lbl => BM.sum (Deep lbl) fun z _ => hbm_pay z)
          (fun lbl => BM.sum (Finset.range j₀) fun i _ => BM.sum (Band i lbl) fun z _ => hbm_pay z),
        labelMean_finset_sum hψ hζ0 u (Finset.range j₀)
          (fun i y lbl => ∑ z ∈ Band i lbl, torPay g β γ h l r c (fun a => torDensity h a y) z)
          (fun i _ lbl => BM.sum (Band i lbl) fun z _ => hbm_pay z)] at hge
      linarith [hcut_win, hge]
    -- (3) False label bound via tor_false_labels_pointwise!
    let tail_f : ℝ := (ν : ℝ) ^ d * ∑ k ∈ Finset.Icc (N + 1) (ν ^ d),
      ((9 : ℝ) ^ d) ^ k * (((2 * R_w + 1 : ℕ) : ℝ) ^ d * (k : ℝ)) *
        ((2 : ℝ) ^ ((2 * R_w + 1) ^ d)) ^ k * Real.exp (-(η * B / 4) * (k : ℝ))
    have hEfΓ_le : E_fΓ ≤ (η / 2) * W + tail_f := by
      have hρ_gap : 4 * ζ ≤ |l - r| := by
        unfold ζ; rw [abs_of_neg (by linarith)]; linarith
      unfold E_fΓ W
      have hRHS_eq : (η / 2) * labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ
            (fun _ lbl => ((torVisWall lbl R_w N).card : ℝ)) + tail_f =
          ∑ i, u.p i * ∑ σ, ∫ y,
            ((η / 2) * (∑ lbl : Block d ν → Fin 3,
              familyProb (labelProb ψ B ζ l r) (fun b => torSmooth R_sm h b y) lbl *
                ((torVisWall lbl R_w N).card : ℝ)) + tail_f) * ‖(u.wave i).val σ y‖ ^ 2 := by
        have hc := labelMean_const (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ tail_f
        have hm := labelMean_const_mul (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ (η / 2)
          (fun _ lbl => ((torVisWall lbl R_w N).card : ℝ))
        have ha := labelMean_add (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) hψ hζ0 u
          (fun lbl => BM.const ((η / 2) * ((torVisWall lbl R_w N).card : ℝ))) (fun _ => BM.const tail_f)
        calc (η / 2) * labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ
                (fun _ lbl => ((torVisWall lbl R_w N).card : ℝ)) + tail_f
            = labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ
                (fun _ lbl => (η / 2) * ((torVisWall lbl R_w N).card : ℝ)) +
              labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ (fun _ _ => tail_f) :=
              congrArg₂ (· + ·) hm.symm hc.symm
          _ = labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ
                (fun _ lbl => (η / 2) * ((torVisWall lbl R_w N).card : ℝ) + tail_f) := ha.symm
          _ = _ := by
              unfold labelMean
              refine Finset.sum_congr rfl fun i _ => congrArg (u.p i * ·) (Finset.sum_congr rfl fun σ _ =>
                integral_congr_ae (.of_forall fun y => ?_))
              dsimp only
              have h1' : ∑ lbl : Block d ν → Fin 3,
                  familyProb (labelProb ψ B ζ l r) (fun b => torSmooth R_sm h b y) lbl *
                    ((η / 2) * ((torVisWall lbl R_w N).card : ℝ) + tail_f) =
                  (η / 2) * (∑ lbl : Block d ν → Fin 3,
                    familyProb (labelProb ψ B ζ l r) (fun b => torSmooth R_sm h b y) lbl *
                      ((torVisWall lbl R_w N).card : ℝ)) + tail_f := by
                simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, familyProb_sum_one, one_mul]
                congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun lbl _ => by ring
              rw [h1']
      rw [hRHS_eq]
      unfold labelMean
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => ?_) (u.nonneg i)
      have hint1 := Tensor.integrable_bm (u.wave i)
        (BM.sum Finset.univ fun lbl _ => (familyProb_torSmooth_bm (B := B) (R_sm := R_sm) (h := h) (l := l) (r := r) hψ hζ0 lbl).mul (hbm_fΓ lbl)) σ
      have hint2 := Tensor.integrable_bm (u.wave i)
        (((BM.const (η / 2)).mul (BM.sum (Finset.univ : Finset (Block d ν → Fin 3)) fun lbl _ =>
          (familyProb_torSmooth_bm (B := B) (R_sm := R_sm) (h := h) (l := l) (r := r) hψ hζ0 lbl).mul (BM.const ((torVisWall lbl R_w N).card : ℝ)))).add (BM.const tail_f)) σ
      refine integral_mono_ae hint1 hint2 (.of_forall fun y => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      have hfl := tor_false_labels_pointwise hd hψ hB hζ0 hρ_gap hη hRw hNν (fun b => torSmooth R_sm h b y)
      refine le_trans (le_of_eq ?_) hfl
      refine Finset.sum_congr rfl fun lbl _ => congrArg _ ?_
      exact congrArg (fun s : Finset (Block d ν) => (s.card : ℝ)) (by ext b; simp [Finset.mem_filter, and_assoc])
    -- (4) Measurement Fisher cost bound via tor_measurement_cost_pointwise!
    let C_fish : ℝ := g.K * (32 * (d : ℝ) * ((radiusSet d 1).card : ℝ) ^ 2 * (4 : ℝ) ^ (2 * d) *
      (5 * (R_sm / h)) ^ d * (5 * ((d : ℝ) + 3)) ^ d * (2 * (R_w : ℝ) + 3) ^ d *
      (Kψ / ζ) ^ 2 * Kb ^ 2 * (B ^ 2 / R_sm ^ (d + 2)))
    have hfish_le :
        g.K * (∑ i, u.p i * ∑ σ, ∑ j : Fin n, ∑ a : Fin d,
          ∫ y, (∑ P_part : TorPartition d ν, fderiv ℝ (Q P_part) y (dir j a) ^ 2 / (4 * Q P_part y)) *
            ‖(u.wave i).val σ y‖ ^ 2) ≤ C_fish * W := by
      have hKψ0 : 0 ≤ Kψ := (abs_nonneg _).trans (hKψ 0)
      have hKb0 : 0 ≤ Kb := (abs_nonneg _).trans (hKb 0)
      have hC_eq : C_fish * W = g.K * (∑ i, u.p i * ∑ σ, ∫ y,
          (32 * (d : ℝ) * ((radiusSet d 1).card : ℝ) ^ 2 * (4 : ℝ) ^ (2 * d) *
            (5 * (R_sm / h)) ^ d * (5 * ((d : ℝ) + 3)) ^ d * (2 * (R_w : ℝ) + 3) ^ d *
            (Kψ / ζ) ^ 2 * Kb ^ 2 * (B ^ 2 / R_sm ^ (d + 2)) *
            ∑ lbl : Block d ν → Fin 3,
              familyProb (labelProb ψ B ζ l r) (fun b => torSmooth R_sm h b y) lbl *
                ((torVisWall lbl R_w N).card : ℝ)) * ‖(u.wave i).val σ y‖ ^ 2) := by
        unfold C_fish W
        rw [mul_assoc, ← labelMean_const_mul]
        unfold labelMean
        congr 1; refine Finset.sum_congr rfl fun i _ => congrArg (u.p i * ·)
          (Finset.sum_congr rfl fun σ _ => integral_congr_ae (.of_forall fun y => ?_))
        dsimp only; rw [hζ_eq, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun lbl _ => by ring
      rw [hC_eq]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => ?_) (u.nonneg i)) g.kinetic_pos.le
      have hint_ja (j : Fin n) (a : Fin d) :
          Integrable (fun y => (∑ P_part : TorPartition d ν,
            fderiv ℝ (Q P_part) y (dir j a) ^ 2 / (4 * Q P_part y)) * ‖(u.wave i).val σ y‖ ^ 2) := by
        have heq : (fun y => (∑ P_part : TorPartition d ν,
            fderiv ℝ (Q P_part) y (dir j a) ^ 2 / (4 * Q P_part y)) * ‖(u.wave i).val σ y‖ ^ 2) =
            fun y => ∑ P_part : TorPartition d ν,
              (fderiv ℝ (fun x => Real.sqrt (Q P_part x)) y (dir j a)) ^ 2 * ‖(u.wave i).val σ y‖ ^ 2 := by
          funext y; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun P_part _ => ?_
          rw [(hQ P_part).partial_sqrt_sq]
        rw [heq]
        refine integrable_finsetSum Finset.univ fun P_part _ => ?_
        have hmult := (hQ P_part).multiplier hD
        have hbm_df : BM (fun y => fderiv ℝ (fun x => Real.sqrt (Q P_part x)) y (dir j a) ^ 2) := by
          refine ⟨?_, (D / 2) ^ 2, fun y => ?_⟩
          · exact (((hmult.smooth.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2).measurable
          · rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
            refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
            have h1' : |fderiv ℝ (fun x => Real.sqrt (Q P_part x)) y (dir j a)| ≤
                ‖fderiv ℝ (fun x => Real.sqrt (Q P_part x)) y‖ * ‖dir (d := d) (n := n) j a‖ := by
              rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _
            have hdir1 : ‖dir (d := d) (n := n) j a‖ ≤ 1 := by
              rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro k
              rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro b
              unfold dir; by_cases hjk : k = j <;> by_cases hab : b = a <;> simp [hjk, hab]
            have h2' := hmult.slope y
            nlinarith [norm_nonneg (fderiv ℝ (fun x => Real.sqrt (Q P_part x)) y)]
        exact Tensor.integrable_bm (u.wave i) hbm_df σ
      have hsum_int : ∑ j : Fin n, ∑ a : Fin d,
          ∫ y, (∑ P_part : TorPartition d ν, fderiv ℝ (Q P_part) y (dir j a) ^ 2 / (4 * Q P_part y)) *
            ‖(u.wave i).val σ y‖ ^ 2 =
          ∫ y, (∑ j : Fin n, ∑ a : Fin d, ∑ P_part : TorPartition d ν,
            fderiv ℝ (Q P_part) y (dir j a) ^ 2 / (4 * Q P_part y)) * ‖(u.wave i).val σ y‖ ^ 2 := by
        simp_rw [← integral_finsetSum Finset.univ fun a _ => hint_ja _ a]
        rw [← integral_finsetSum Finset.univ fun j _ => integrable_finsetSum Finset.univ fun a _ => hint_ja j a]
        refine integral_congr_ae (.of_forall fun y => ?_)
        simp only [← Finset.sum_mul]
      rw [hsum_int]
      have hint_L : Integrable (fun y => (∑ j : Fin n, ∑ a : Fin d, ∑ P_part : TorPartition d ν,
            fderiv ℝ (Q P_part) y (dir j a) ^ 2 / (4 * Q P_part y)) * ‖(u.wave i).val σ y‖ ^ 2) := by
        refine (integrable_finsetSum Finset.univ fun j _ => integrable_finsetSum Finset.univ fun a _ => hint_ja j a).congr
          (.of_forall fun y => by simp only [← Finset.sum_mul])
      have hint_R := Tensor.integrable_bm (u.wave i)
        ((BM.const (32 * (d : ℝ) * ((radiusSet d 1).card : ℝ) ^ 2 * (4 : ℝ) ^ (2 * d) *
            (5 * (R_sm / h)) ^ d * (5 * ((d : ℝ) + 3)) ^ d * (2 * (R_w : ℝ) + 3) ^ d *
            (Kψ / ζ) ^ 2 * Kb ^ 2 * (B ^ 2 / R_sm ^ (d + 2)))).mul
          (BM.sum (Finset.univ : Finset (Block d ν → Fin 3)) fun lbl _ =>
            (familyProb_torSmooth_bm (B := B) (R_sm := R_sm) (h := h) (l := l) (r := r) hψ hζ0 lbl).mul
              (BM.const ((torVisWall lbl R_w N).card : ℝ)))) σ
      refine integral_mono_ae hint_L hint_R ?_
      filter_upwards [(u.unit i).2.1 σ] with y hy
      by_cases h0 : (u.wave i).val σ y = 0
      · simp [h0]
      · obtain ⟨hy_sep, hy_cube⟩ := hy h0
        obtain ⟨_, _, hmc⟩ := tor_measurement_cost_pointwise hd hψ hB hζ0 hR hh1 h2R hRw hν_charge hy_sep hy_cube
        exact mul_le_mul_of_nonneg_right (hmc Kψ Kb hKψ hKb) (sq_nonneg _)
    -- (5) Partition entropy bound via tor_partition_entropy!
    let tail_H : ℝ := (ν : ℝ) ^ d * ∑ k ∈ Finset.Icc (N + 1) (ν ^ d),
      ((9 : ℝ) ^ d) ^ k * (1 + C_k * (k : ℝ)) * Real.exp (-C_k * (k : ℝ))
    have hent_P : ∑ P_part : TorPartition d ν, Real.negMulLog (measProb u Q P_part) ≤
        (C_k + 1 + (3 : ℝ) ^ d * Real.log 2) * W + Real.log 2 + tail_H := by
      let w_lbl : (Block d ν → Fin 3) → ℝ := fun lbl =>
        ∑ i, u.p i * Slice.meanPotential (u.wave i)
          (fun y => familyProb (labelProb ψ B ζ l r) (fun b => torSmooth R_sm h b y) lbl)
      have hw_nn (lbl : Block d ν → Fin 3) : 0 ≤ w_lbl lbl :=
        Finset.sum_nonneg fun i _ => mul_nonneg (u.nonneg i) (Finset.sum_nonneg fun σ _ =>
          integral_nonneg fun y => mul_nonneg (Finset.prod_nonneg fun _ _ => (labelProb_pos _ _ _ _ _ _ _).le) (sq_nonneg _))
      have hw_tot : ∑ lbl : Block d ν → Fin 3, w_lbl lbl = 1 := by
        unfold w_lbl Slice.meanPotential
        rw [Finset.sum_comm]
        have hi (i : u.Index) : ∑ lbl : Block d ν → Fin 3, u.p i * ∑ σ,
            ∫ y, familyProb (labelProb ψ B ζ l r) (fun b => torSmooth R_sm h b y) lbl * ‖(u.wave i).val σ y‖ ^ 2 = u.p i := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          have hσ (σ) : ∑ lbl : Block d ν → Fin 3,
              ∫ y, familyProb (labelProb ψ B ζ l r) (fun b => torSmooth R_sm h b y) lbl * ‖(u.wave i).val σ y‖ ^ 2 =
              ∫ y, ‖(u.wave i).val σ y‖ ^ 2 := by
            rw [← integral_finsetSum _ fun lbl _ => Tensor.integrable_bm (u.wave i) (familyProb_torSmooth_bm (B := B) (R_sm := R_sm) (h := h) (l := l) (r := r) hψ hζ0 lbl) σ]
            refine integral_congr_ae (.of_forall fun y => ?_)
            dsimp only; rw [← Finset.sum_mul, familyProb_sum_one, one_mul]
          simp_rw [hσ]
          have hm : ∑ σ, ∫ y, ‖(u.wave i).val σ y‖ ^ 2 = 1 := (u.unit i).1
          rw [hm, mul_one]
        simp_rw [hi]; exact u.trace
      have hP_eq (P_part : TorPartition d ν) :
          measProb u Q P_part =
          ∑ lbl ∈ Finset.univ.filter (fun lbl => buildPartition hd lbl hRw N cutD = P_part), w_lbl lbl := by
        unfold measProb w_lbl Slice.meanPotential Q torPartProb partitionProb
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum]; congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [← integral_finsetSum _ fun lbl _ => Tensor.integrable_bm (u.wave i) (familyProb_torSmooth_bm (B := B) (R_sm := R_sm) (h := h) (l := l) (r := r) hψ hζ0 lbl) σ]
        refine integral_congr_ae (.of_forall fun y => ?_)
        dsimp only; rw [← Finset.sum_mul]
      have hW_eq : ∑ lbl : Block d ν → Fin 3, w_lbl lbl * ((torVisWall lbl R_w N).card : ℝ) = W := by
        unfold w_lbl Slice.meanPotential W labelMean
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1' : ∑ lbl : Block d ν → Fin 3, (u.p i * ∑ σ,
              ∫ y, familyProb (labelProb ψ B ζ l r) (fun b => torSmooth R_sm h b y) lbl * ‖(u.wave i).val σ y‖ ^ 2) *
              ((torVisWall lbl R_w N).card : ℝ) =
            u.p i * ∑ σ, ∑ lbl : Block d ν → Fin 3,
              ∫ y, (familyProb (labelProb ψ B ζ l r) (fun b => torSmooth R_sm h b y) lbl *
                ((torVisWall lbl R_w N).card : ℝ)) * ‖(u.wave i).val σ y‖ ^ 2 := by
          have ha (lbl : Block d ν → Fin 3) : (u.p i * ∑ σ,
              ∫ y, familyProb (labelProb ψ B ζ l r) (fun b => torSmooth R_sm h b y) lbl * ‖(u.wave i).val σ y‖ ^ 2) *
              ((torVisWall lbl R_w N).card : ℝ) =
              u.p i * ∑ σ, ∫ y, (familyProb (labelProb ψ B ζ l r) (fun b => torSmooth R_sm h b y) lbl *
                ((torVisWall lbl R_w N).card : ℝ)) * ‖(u.wave i).val σ y‖ ^ 2 := by
            rw [mul_assoc, Finset.sum_mul]; congr 1
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [← integral_mul_const]
            refine integral_congr_ae (.of_forall fun y => by ring)
          simp_rw [ha, ← Finset.mul_sum]; congr 1; exact Finset.sum_comm
        rw [h1']; congr 1
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [← integral_finsetSum _ fun lbl _ => Tensor.integrable_bm (u.wave i)
          ((familyProb_torSmooth_bm (B := B) (R_sm := R_sm) (h := h) (l := l) (r := r) hψ hζ0 lbl).mul (BM.const _)) σ]
      have hte := tor_partition_entropy hd hRw hNν w_lbl hw_nn hw_tot hCk (cutD := cutD)
      rw [hW_eq] at hte
      simpa only [← hP_eq] using hte
    -- Assemble all 5 pieces into the final conclusion!
    refine ⟨j₀, hj₀, D, hD, hQ, sys, ?_⟩
    have hτ0 : 0 ≤ τ := (abs_nonneg _).trans hxτ
    have hs0 : 0 ≤ s := (abs_nonneg _).trans hβs
    have hCφ := phiInterC_nonneg g
    have hosc_nn : 0 ≤ Glue.oscillation g (γ * h) :=
      sub_nonneg.mpr (integral_mono (step_int g.long (mul_pos hγ hh0) h1 false)
        (step_int g.long (mul_pos hγ hh0) h1 true) (step_le g (mul_pos hγ hh0)))
    have herr_nn : 0 ≤ C_blk * (τ + s + 1 / h) + C_cor * (1 + Lc) / h + ε_pair := by
      unfold ε_pair; positivity
    have hA0_err : (C_blk * (τ + s + 1 / h) + C_cor * (1 + Lc) / h + ε_pair) * h ^ d *
        (∑ P_part, measProb u Q P_part * (P_part.A0.card : ℝ)) ≤
        (C_blk * (τ + s + 1 / h) + C_cor * (1 + Lc) / h + ε_pair) * h ^ d * W :=
      mul_le_mul_of_nonneg_left hA0_le_W (mul_nonneg herr_nn hhd_pos.le)
    have hps_final : h ^ d * (2 * c₃ * W - (C_f_deep + β * Cap ^ 2) * ((η / 2) * W + tail_f)) ≤
        ∑ P_part : TorPartition d ν, measProb u Q P_part * (
          c * h ^ d * ∑ b ∈ P_part.A0, measMean u Q P_part (fun y => min ((torDensity h b y - l) ^ 2) ((torDensity h b y - r) ^ 2)) +
          (1 / 4) * h ^ d * ∑ b ∈ P_part.A0, ∑ c_b ∈ P_part.A0, (h ^ d * torLowKac g β γ h (c_b - b)) *
            measMean u Q P_part (fun y => (torDensity h b y - torDensity h c_b y) ^ 2) -
          seamLoss (β := β) (γ := γ) u Q l r P_part P_part) := by
      rw [hps_eq]
      refine mul_le_mul_of_nonneg_left ?_ hhd_pos.le
      have hCf_nn : 0 ≤ C_f_deep + β * Cap ^ 2 := by unfold C_f_deep; positivity
      have := mul_le_mul_of_nonneg_left hEfΓ_le hCf_nn
      linarith [hps_ge]
    have hT_ent : g.T * ∑ P_part : TorPartition d ν, Real.negMulLog (measProb u Q P_part) ≤
        g.T * (C_k + 1 + (3 : ℝ) ^ d * Real.log 2) * W + g.T * Real.log 2 + g.T * tail_H := by
      have := mul_le_mul_of_nonneg_left hent_P g.temp_nonneg
      linarith
    have hdiv_cancel1 : (C_fish / h ^ d) * h ^ d * W = C_fish * W := by field_simp [hhd_pos.ne']
    have hdiv_cancel2 : (g.T * (C_k + 1 + (3 : ℝ) ^ d * Real.log 2) / h ^ d) * h ^ d * W =
        g.T * (C_k + 1 + (3 : ℝ) ^ d * Real.log 2) * W := by field_simp [hhd_pos.ne']
    have hcoeff_dist :
        (2 * c₃ - (C_f_deep + β * Cap ^ 2) * (η / 2) - (C_blk * (τ + s + 1 / h) + C_cor * (1 + Lc) / h + ε_pair) -
          C_fish / h ^ d - g.T * (C_k + 1 + (3 : ℝ) ^ d * Real.log 2) / h ^ d) * h ^ d * W -
        (C_f_deep + β * Cap ^ 2) * h ^ d * tail_f =
        h ^ d * (2 * c₃ * W - (C_f_deep + β * Cap ^ 2) * ((η / 2) * W + tail_f)) -
        (C_blk * (τ + s + 1 / h) + C_cor * (1 + Lc) / h + ε_pair) * h ^ d * W -
        (C_fish / h ^ d) * h ^ d * W -
        (g.T * (C_k + 1 + (3 : ℝ) ^ d * Real.log 2) / h ^ d) * h ^ d * W := by ring
    change phaseFreeEnergy (β := β) (γ := γ) (x := x) u Q hD hQ sys.S (fun P_part => P_part.A1) l +
      phaseFreeEnergy (β := β) (γ := γ) (x := x) u Q hD hQ sys.S (fun P_part => P_part.A2) r -
      pv g.reference α μ * h ^ d * (∑ P_part, measProb u Q P_part * (P_part.A0.card : ℝ)) +
      (2 * c₃ - (C_f_deep + β * Cap ^ 2) * (η / 2) - (C_blk * (τ + s + 1 / h) + C_cor * (1 + Lc) / h + ε_pair) -
        C_fish / h ^ d - g.T * (C_k + 1 + (3 : ℝ) ^ d * Real.log 2) / h ^ d) * h ^ d * W -
      (C_f_deep + β * Cap ^ 2) * h ^ d * tail_f - g.T * Real.log 2 - g.T * tail_H ≤
      -u.payoff (wrapPot g β γ ((ν : ℝ) * h)) x
    linarith [hpl, hA0_err, hps_final, hfish_le, hT_ent, hdiv_cancel1, hdiv_cancel2, hcoeff_dist]

end QuantumVDW.TwoPhase
