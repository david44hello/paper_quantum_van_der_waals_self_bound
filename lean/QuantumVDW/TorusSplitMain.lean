module

public import QuantumVDW.TorusSplit

/-!
# Proposition 5.1 (Splitting): Single-block lower bound, pair decomposition, and cut selection
## version 0.10 — 20261226. Combines `TorusSplit`, `clamped_quadratic_floor`, `tor_pair_approx`, `WallLayer.choose_cut`, `tor_wall_price`, `tor_false_labels_pointwise`, `tor_partition_entropy`, and `tor_measurement_cost_pointwise` to prove Proposition 5.1 on any `TorMeasuredSystem`.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section

namespace QuantumVDW.TwoPhase
open Torus Glue Corridor Kac GridCut Packing _root_.QuantumVDW.Localization

variable {d ν n : ℕ}

/-! ## Step 1: Single-block lower bound from `sys.single_block` + `clamped_quadratic_floor` -/

set_option maxHeartbeats 400000 in
/-- Comparing `V = (h + g.r)^d` with `h^d`, `μ` with `x`, and `α` with `β` on a single block `b`
of a measured state, yielding the exact `c * h^d * E[min((n_b - l)^2, (n_b - r)^2)]` penalty
minus `O((τ + s + 1/h) * h^d)`. -/
theorem single_block_lower (g : Gas d) (lim : Published.ThermalLimit g)
    (ref : Published.ThermalReference g) {α μ l r : ℝ} (hα : 0 < α)
    (hk : NondegKink g.reference α μ l r) :
    ∃ c > 0, ∃ C_blk ≥ 0, ∃ Lc ≥ 0,
      ∀ {β γ h x D C_cor τ s : ℝ} {ν n : ℕ} [NeZero ν] {Z : Type} [Fintype Z]
        (u : Canonical g (cube d ((ν : ℝ) * h)) n) (Q : Z → Position d n → ℝ)
        (hD : 0 ≤ D) (hQ : ∀ z, Outcome (Q z) D)
        (sys : TorMeasuredSystem g β γ h x D u Q hD hQ C_cor),
        g.r + 5 ≤ h → 0 ≤ C_cor → |x - μ| ≤ τ → |β - α| ≤ s →
        ∀ z, 0 < measProb u Q z → ∀ b : Block d ν,
          -pv g.reference α μ * h ^ d +
            c * h ^ d * measMean u Q z (fun y => min ((torDensity h b y - l) ^ 2) ((torDensity h b y - r) ^ 2)) -
            (C_blk * (τ + s + 1 / h) + C_cor * (1 + Lc) / h) * h ^ d ≤
          measKin u hD hQ z b + measPhi u Q z b / 2 - g.T * sys.S z {b} -
            x * measNum u Q z b - (β / 2) * h ^ d * measMean u Q z (fun y => (torDensity h b y) ^ 2) := by
  obtain ⟨c, hc, Lc, hLc, hfloor⟩ := clamped_quadratic_floor g lim ref hα hk
  let M₀ : ℝ := ((d : ℝ) + 3) ^ d
  let B_vol : ℝ := (2 : ℝ) ^ d * g.r
  let C_blk : ℝ :=
    M₀ + M₀ ^ 2 / 2 +
    (α / 2 * M₀ ^ 2 + |pv g.reference α μ| + c * (2 * (M₀ + max |l| |r|) * M₀ + (M₀ + max |l| |r|) ^ 2)) * B_vol
  have hr0 : 0 ≤ g.r := zero_le_one.trans g.short.one_le
  have hM0_nn : 0 ≤ M₀ := by unfold M₀; positivity
  have hBv_nn : 0 ≤ B_vol := by unfold B_vol; positivity
  have hCblk_nn : 0 ≤ C_blk := by unfold C_blk; positivity
  refine ⟨c, hc, C_blk, hCblk_nn, Lc, hLc, ?_⟩
  intro β γ h x D C_cor τ s ν n _ Z _ u Q hD hQ sys hh hCcor hxτ hβs z hz b
  have hh1 : 1 ≤ h := by linarith
  have hh0 : 0 < h := zero_lt_one.trans_le hh1
  have hhd_pos : 0 < h ^ d := pow_pos hh0 d
  obtain ⟨c_floor, hcf_eq, hcf_pay, hcf_lip⟩ := hfloor h hh1
  set V : ℝ := (h + g.r) ^ d
  have hV_ge : h ^ d ≤ V := pow_le_pow_left₀ hh0.le (by linarith) d
  have hV_pos : 0 < V := lt_of_lt_of_le hhd_pos hV_ge
  -- Bound V - h^d ≤ B_vol * h^(d-1) = (B_vol / h) * h^d
  have hV_diff : V - h ^ d ≤ (B_vol / h) * h ^ d := by
    have hpow_le : (1 + g.r / h) ^ d - 1 ≤ (2 : ℝ) ^ d * (g.r / h) := by
      have hratio : 0 ≤ g.r / h ∧ g.r / h ≤ 1 := ⟨div_nonneg hr0 hh0.le, (div_le_one hh0).mpr (by linarith)⟩
      -- By induction on d: (1 + t)^k - 1 ≤ 2^k * t for 0 ≤ t ≤ 1!
      have hind : ∀ k : ℕ, (1 + g.r / h) ^ k - 1 ≤ (2 : ℝ) ^ k * (g.r / h) := fun k => by
        induction k with
        | zero => simp [hratio.1]
        | succ k ih =>
          rw [pow_succ, pow_succ]
          have h1 : (1 + g.r / h) ^ k ≤ (2 : ℝ) ^ k :=
            pow_le_pow_left₀ (by linarith) (by linarith) k
          nlinarith [hratio.1, hratio.2]
      exact hind d
    have hV_eq : V = h ^ d * (1 + g.r / h) ^ d := by
      unfold V; rw [← mul_pow]; congr 1; field_simp [hh0.ne']
    rw [hV_eq]
    have hmul := mul_le_mul_of_nonneg_left hpow_le hhd_pos.le
    calc h ^ d * (1 + g.r / h) ^ d - h ^ d = h ^ d * ((1 + g.r / h) ^ d - 1) := by ring
      _ ≤ h ^ d * ((2 : ℝ) ^ d * (g.r / h)) := hmul
      _ = (B_vol / h) * h ^ d := by unfold B_vol; ring
  have h1_ratio : 1 - h ^ d / V ≤ B_vol / h := by
    have h1 : 1 - h ^ d / V = (V - h ^ d) / V := by field_simp [hV_pos.ne']
    rw [h1]
    calc (V - h ^ d) / V ≤ (V - h ^ d) / h ^ d :=
          div_le_div_of_nonneg_left (sub_nonneg.mpr hV_ge) hhd_pos hV_ge
      _ ≤ ((B_vol / h) * h ^ d) / h ^ d := div_le_div_of_nonneg_right hV_diff hhd_pos.le
      _ = B_vol / h := by field_simp [hhd_pos.ne']
  -- Apply sys.single_block!
  have hsb := sys.single_block z hz b c_floor Lc hLc hcf_pay hcf_lip
  -- Compare pointwise inside measMean u Q z!
  have hbm_cf : BM (fun y : Position d n => c_floor (occupants h (torLift b) y).card) := by
    have hcard_le (y : Position d n) : ((occupants h (torLift b) y).card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    refine ⟨?_, |c_floor 0| + Lc * (n : ℝ), fun y => ?_⟩
    · have heq : (fun y : Position d n => c_floor (occupants h (torLift b) y).card) =
          fun y => ∑ k ∈ Finset.range (n + 1), if (occupants h (torLift b) y).card = k then c_floor k else 0 := by
        funext y
        rw [Finset.sum_eq_single (occupants h (torLift b) y).card]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro hnot
          exfalso; apply hnot; rw [Finset.mem_range]
          have : (occupants h (torLift b) y).card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
          omega
      rw [heq]
      refine Finset.measurable_sum _ fun k _ => Measurable.ite ?_ measurable_const measurable_const
      have hmeas_n : Measurable (number (n := n) h (torLift b)) := (number_bm h (torLift b)).meas
      have hset : {y : Position d n | (occupants h (torLift b) y).card = k} =
          number (n := n) h (torLift b) ⁻¹' {(k : ℝ)} := by
        ext y; simp [number]
      rw [hset]; exact hmeas_n (measurableSet_singleton _)
    · have hlip := hcf_lip (occupants h (torLift b) y).card 0
      simp only [Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] at hlip
      have htri := abs_sub_le (c_floor (occupants h (torLift b) y).card) (c_floor 0) 0
      rw [sub_zero, sub_zero] at htri
      have hmul := mul_le_mul_of_nonneg_left (hcard_le y) hLc
      linarith
  have hbm_td := torDensity_bm (ν := ν) (n := n) h b
  have hbm_td2 : BM (fun y : Position d n => (torDensity h b y) ^ 2) := by
    simpa only [sq] using hbm_td.mul hbm_td
  have hbm_min : BM (fun y : Position d n => min ((torDensity h b y - l) ^ 2) ((torDensity h b y - r) ^ 2)) := by
    have h1 : BM (fun y : Position d n => (torDensity h b y - l) ^ 2) := by
      simpa only [sq] using (hbm_td.sub (BM.const l)).mul (hbm_td.sub (BM.const l))
    have h2 : BM (fun y : Position d n => (torDensity h b y - r) ^ 2) := by
      simpa only [sq] using (hbm_td.sub (BM.const r)).mul (hbm_td.sub (BM.const r))
    obtain ⟨hm1, C1, hC1⟩ := h1; obtain ⟨hm2, C2, hC2⟩ := h2
    refine ⟨hm1.min hm2, max C1 C2, fun y => ?_⟩
    rcases le_total ((torDensity h b y - l) ^ 2) ((torDensity h b y - r) ^ 2) with hle | hle
    · rw [min_eq_left hle]; exact (hC1 y).trans (le_max_left _ _)
    · rw [min_eq_right hle]; exact (hC2 y).trans (le_max_right _ _)
  -- Pointwise inequality on separated configurations y
  have hpt (y : Position d n) (hs : separated y) (_hc : ∀ k, y k ∈ cube d ((ν : ℝ) * h)) :
      -pv g.reference α μ * h ^ d +
        c * h ^ d * min ((torDensity h b y - l) ^ 2) ((torDensity h b y - r) ^ 2) -
        C_blk * (τ + s + 1 / h) * h ^ d ≤
      c_floor (occupants h (torLift b) y).card - x * number h (torLift b) y -
        (β / 2) * h ^ d * (torDensity h b y) ^ 2 := by
    have hocc : ((occupants h (torLift b) y).card : ℝ) ≤ cellCount d h :=
      card_le_cellCount hs _ (fun a => h * ((torLift b a : ℤ) : ℝ)) hh0.le fun i hi a => by
        have := (mem_selected.mp hi) a (mem_univ _); exact ⟨this.1, this.2.le⟩
    rw [hcf_eq _ hocc]
    set nb : ℝ := torDensity h b y
    have hnb_nn : 0 ≤ nb := div_nonneg (Nat.cast_nonneg _) hhd_pos.le
    have hnb_le : nb ≤ M₀ := by
      unfold nb torDensity
      rw [div_le_iff₀ hhd_pos]
      have hc1 : cellCount d h ≤ M₀ * h ^ d := by
        unfold cellCount M₀; rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) d
      exact hocc.trans hc1
    have hnum_eq : ((occupants h (torLift b) y).card : ℝ) = nb * h ^ d := by
      unfold nb torDensity number; field_simp [hhd_pos.ne']
    set nbV : ℝ := ((occupants h (torLift b) y).card : ℝ) / V
    have hnbV_nn : 0 ≤ nbV := div_nonneg (Nat.cast_nonneg _) hV_pos.le
    have hnbV_le : nbV ≤ nb := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hhd_pos hV_ge
    have hnbV_diff : |nbV - nb| ≤ M₀ * (B_vol / h) := by
      have heq : nbV - nb = -nb * (1 - h ^ d / V) := by
        unfold nbV; rw [hnum_eq]; field_simp [hV_pos.ne']; ring
      rw [heq, abs_mul, abs_neg, abs_of_nonneg hnb_nn,
        abs_of_nonneg (sub_nonneg.mpr ((div_le_one hV_pos).mpr hV_ge))]
      exact mul_le_mul hnb_le h1_ratio (sub_nonneg.mpr ((div_le_one hV_pos).mpr hV_ge)) hM0_nn
    -- 1. |(μ - x) * N_b| ≤ τ * M₀ * h^d
    have h1 : -τ * M₀ * h ^ d ≤ (μ - x) * (nb * h ^ d) := by
      have hμx : -τ ≤ μ - x := by have := abs_le.mp hxτ; linarith
      have hmul := mul_le_mul_of_nonneg_right hμx (mul_nonneg hnb_nn hhd_pos.le)
      have hτ0 : 0 ≤ τ := (abs_nonneg _).trans hxτ
      nlinarith [mul_le_mul_of_nonneg_right hnb_le hhd_pos.le]
    -- 2. (α/(2V)) * N_b^2 - (β/2) * h^d * nb^2 ≥ -(s/2 * M₀^2 + α/2 * M₀^2 * (B_vol / h)) * h^d
    have h2 : -(s / 2 * M₀ ^ 2 + α / 2 * M₀ ^ 2 * (B_vol / h)) * h ^ d ≤
        α / (2 * V) * (nb * h ^ d) ^ 2 - (β / 2) * h ^ d * nb ^ 2 := by
      have heq : α / (2 * V) * (nb * h ^ d) ^ 2 - (β / 2) * h ^ d * nb ^ 2 =
          ((α - β) / 2 - (α / 2) * (1 - h ^ d / V)) * nb ^ 2 * h ^ d := by
        field_simp [hV_pos.ne']; ring
      rw [heq]
      have hαβ : -s ≤ α - β := by have := abs_le.mp hβs; linarith
      have hs0 : 0 ≤ s := (abs_nonneg _).trans hβs
      have hnb2 : nb ^ 2 ≤ M₀ ^ 2 := pow_le_pow_left₀ hnb_nn hnb_le 2
      have hcoeff : -(s / 2 + α / 2 * (B_vol / h)) ≤ (α - β) / 2 - α / 2 * (1 - h ^ d / V) := by
        have := mul_le_mul_of_nonneg_left h1_ratio (by positivity : 0 ≤ α / 2)
        linarith
      have hstep := mul_le_mul_of_nonneg_right hcoeff (mul_nonneg (sq_nonneg nb) hhd_pos.le)
      have hstep2 : -(s / 2 + α / 2 * (B_vol / h)) * M₀ ^ 2 * h ^ d ≤
          -(s / 2 + α / 2 * (B_vol / h)) * nb ^ 2 * h ^ d := by
        have hnn : 0 ≤ (s / 2 + α / 2 * (B_vol / h)) * h ^ d := by positivity
        nlinarith
      linarith
    -- 3. -V * pv ≥ -h^d * pv - |pv| * (B_vol / h) * h^d
    have h3 : -pv g.reference α μ * h ^ d - |pv g.reference α μ| * (B_vol / h) * h ^ d ≤
        -V * pv g.reference α μ := by
      have hle : (V - h ^ d) * pv g.reference α μ ≤ |pv g.reference α μ| * ((B_vol / h) * h ^ d) :=
        (mul_le_mul_of_nonneg_left (le_abs_self _) (sub_nonneg.mpr hV_ge)).trans
          (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hV_diff (abs_nonneg _))
      linarith
    -- 4. V * c * min((nbV - l)^2, (nbV - r)^2) ≥ h^d * c * min((nb - l)^2, (nb - r)^2) - c * ... * (B_vol/h) * h^d
    have h4 : c * h ^ d * min ((nb - l) ^ 2) ((nb - r) ^ 2) -
        c * (2 * (M₀ + max |l| |r|) * M₀ + (M₀ + max |l| |r|) ^ 2) * (B_vol / h) * h ^ d ≤
        V * (c * min ((nbV - l) ^ 2) ((nbV - r) ^ 2)) := by
      have hsq_diff (ρ : ℝ) (hρ : |ρ| ≤ max |l| |r|) :
          |(nbV - ρ) ^ 2 - (nb - ρ) ^ 2| ≤ 2 * (M₀ + max |l| |r|) * M₀ * (B_vol / h) := by
        have heq : (nbV - ρ) ^ 2 - (nb - ρ) ^ 2 = ((nbV - ρ) + (nb - ρ)) * (nbV - nb) := by ring
        rw [heq, abs_mul]
        have ha1 : |nbV - ρ| ≤ M₀ + max |l| |r| :=
          (abs_sub _ _).trans (add_le_add (by rw [abs_of_nonneg hnbV_nn]; exact hnbV_le.trans hnb_le) hρ)
        have ha2 : |nb - ρ| ≤ M₀ + max |l| |r| :=
          (abs_sub _ _).trans (add_le_add (by rw [abs_of_nonneg hnb_nn]; exact hnb_le) hρ)
        calc |(nbV - ρ) + (nb - ρ)| * |nbV - nb|
            ≤ (2 * (M₀ + max |l| |r|)) * (M₀ * (B_vol / h)) :=
              mul_le_mul ((abs_add_le _ _).trans (by linarith)) hnbV_diff (abs_nonneg _) (by positivity)
          _ = _ := by ring
      have hmin_ge : min ((nb - l) ^ 2) ((nb - r) ^ 2) - 2 * (M₀ + max |l| |r|) * M₀ * (B_vol / h) ≤
          min ((nbV - l) ^ 2) ((nbV - r) ^ 2) := by
        refine le_min ?_ ?_
        · have := (abs_le.mp (hsq_diff l (le_max_left _ _))).1
          linarith [min_le_left ((nb - l) ^ 2) ((nb - r) ^ 2)]
        · have := (abs_le.mp (hsq_diff r (le_max_right _ _))).1
          linarith [min_le_right ((nb - l) ^ 2) ((nb - r) ^ 2)]
      have hV_min : h ^ d * (c * min ((nbV - l) ^ 2) ((nbV - r) ^ 2)) ≤
          V * (c * min ((nbV - l) ^ 2) ((nbV - r) ^ 2)) :=
        mul_le_mul_of_nonneg_right hV_ge (mul_nonneg hc.le (le_min (sq_nonneg _) (sq_nonneg _)))
      have hstep := mul_le_mul_of_nonneg_left hmin_ge (mul_nonneg hc.le hhd_pos.le)
      have hnn_extra : 0 ≤ c * (M₀ + max |l| |r|) ^ 2 * (B_vol / h) * h ^ d := by positivity
      linarith
    have hτ0 : 0 ≤ τ := (abs_nonneg _).trans hxτ
    have hs0 : 0 ≤ s := (abs_nonneg _).trans hβs
    have hnum_eq' : number h (torLift b) y = nb * h ^ d := hnum_eq
    rw [hnum_eq', hnum_eq]
    have hC_ge : (τ * M₀ + (s / 2 * M₀ ^ 2 + α / 2 * M₀ ^ 2 * (B_vol / h)) +
        |pv g.reference α μ| * (B_vol / h) +
        c * (2 * (M₀ + max |l| |r|) * M₀ + (M₀ + max |l| |r|) ^ 2) * (B_vol / h)) * h ^ d ≤
        C_blk * (τ + s + 1 / h) * h ^ d := by
      refine mul_le_mul_of_nonneg_right ?_ hhd_pos.le
      unfold C_blk
      set A_v : ℝ := α / 2 * M₀ ^ 2 + |pv g.reference α μ| +
        c * (2 * (M₀ + max |l| |r|) * M₀ + (M₀ + max |l| |r|) ^ 2)
      have hAv : 0 ≤ A_v := by unfold A_v; positivity
      have h1h : 0 ≤ 1 / h := by positivity
      have hBv_h : B_vol / h = B_vol * (1 / h) := by ring
      have hlhs : τ * M₀ + (s / 2 * M₀ ^ 2 + α / 2 * M₀ ^ 2 * (B_vol / h)) +
          |pv g.reference α μ| * (B_vol / h) +
          c * (2 * (M₀ + max |l| |r|) * M₀ + (M₀ + max |l| |r|) ^ 2) * (B_vol / h) =
          τ * M₀ + s * (M₀ ^ 2 / 2) + (1 / h) * (A_v * B_vol) := by unfold A_v; rw [hBv_h]; ring
      rw [hlhs]
      have hAB : 0 ≤ A_v * B_vol := mul_nonneg hAv hBv_nn
      nlinarith [mul_nonneg hM0_nn hs0, mul_nonneg hM0_nn h1h, mul_nonneg (sq_nonneg M₀) hτ0,
        mul_nonneg (sq_nonneg M₀) h1h, mul_nonneg hAB hτ0, mul_nonneg hAB hs0]
    have hmul_V : V * (c * min ((nbV - l) ^ 2) ((nbV - r) ^ 2) - pv g.reference α μ) =
        V * (c * min ((nbV - l) ^ 2) ((nbV - r) ^ 2)) - V * pv g.reference α μ := by ring
    rw [hmul_V]
    linarith only [h1, h2, h3, h4, hC_ge]
  -- Integrate hpt via measMean_mono_ae!
  have hmono := measMean_mono_ae (u := u) (Q := Q) (hQ z) hz.le
    (((BM.const (-pv g.reference α μ * h ^ d)).add ((BM.const (c * h ^ d)).mul hbm_min)).sub
      (BM.const (C_blk * (τ + s + 1 / h) * h ^ d)))
    ((hbm_cf.sub ((BM.const x).mul (number_bm h (torLift b)))).sub ((BM.const ((β / 2) * h ^ d)).mul hbm_td2))
    hpt
  rw [measMean_sub (hQ z) ((BM.const _).add ((BM.const _).mul hbm_min)) (BM.const _),
    measMean_add (hQ z) (BM.const _) ((BM.const _).mul hbm_min),
    measMean_const hz, measMean_const hz, measMean_const_mul,
    measMean_sub (hQ z) (hbm_cf.sub ((BM.const x).mul (number_bm h (torLift b)))) ((BM.const _).mul hbm_td2),
    measMean_sub (hQ z) hbm_cf ((BM.const x).mul (number_bm h (torLift b))),
    measMean_const_mul, measMean_const_mul] at hmono
  have hcor_eq : C_cor * (1 + Lc) * h ^ (d - 1) = (C_cor * (1 + Lc) / h) * h ^ d := by
    have hd1 : 1 ≤ d := by have := g.dim; omega
    have hpow : h ^ d = h ^ (d - 1) * h := by rw [← pow_succ, Nat.sub_add_cancel hd1]
    rw [hpow]; field_simp [hh0.ne']
  change _ ≤ measMean u Q z (fun y => c_floor (occupants h (torLift b) y).card) -
    x * measNum u Q z b - β / 2 * h ^ d * measMean u Q z (fun y => (torDensity h b y) ^ 2) at hmono
  linarith [hsb, hcor_eq, hmono]

/-! ## Step 2: Per-outcome pair energy decomposition into `G₁`, `G₂`, `A0`, gradient, and seam -/

/-- Seam cross-term loss between `A1`/`A2` and `A0` for a single outcome `z` and partition `P`. -/
def seamLoss {g : Gas d} {β γ h : ℝ} [NeZero ν] {Z : Type*} [Fintype Z]
    (u : Canonical g (cube d ((ν : ℝ) * h)) n) (Q : Z → Position d n → ℝ)
    (l r : ℝ) (z : Z) (P : TorPartition d ν) : ℝ :=
  h ^ d * (
    ∑ b ∈ P.A1, ∑ c ∈ P.A0, (h ^ d * torLowKac g β γ h (c - b)) *
      ((measMean u Q z (fun y => (torDensity h b y - l) ^ 2) +
        measMean u Q z (fun y => (torDensity h c y - l) ^ 2)) / 2) +
    ∑ b ∈ P.A2, ∑ c ∈ P.A0, (h ^ d * torLowKac g β γ h (c - b)) *
      ((measMean u Q z (fun y => (torDensity h b y - r) ^ 2) +
        measMean u Q z (fun y => (torDensity h c y - r) ^ 2)) / 2))

lemma pair_decomp_z {g : Gas d} {β γ h D l r ε_pair : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hh : g.r + 5 ≤ h) (h1 : γ * h ≤ 1)
    [NeZero ν] (hν : 2 * (⌈1 / (γ * h)⌉₊ + 4) < ν)
    {Z : Type*} [Fintype Z] (u : Canonical g (cube d ((ν : ℝ) * h)) n)
    (Q : Z → Position d n → ℝ) (hQ : ∀ z, Outcome (Q z) D)
    {β' : Block d ν → ℝ} (hβ'_nn : ∀ k, 0 ≤ β' k) (hβ'_sum : ∑ k, β' k ≤ ε_pair)
    (hβ'_supp : ∀ k, ⌈1 / (γ * h)⌉₊ + 2 < torDist k 0 → β' k = 0)
    (hβ'_bd : ∀ z, 0 < measProb u Q z → ∀ b c : Block d ν, b ≠ c →
      |-measPair (β := β) (γ := γ) u Q z b c -
        h ^ d * (h ^ d * torLowKac g β γ h (c - b)) *
          measMean u Q z (fun y => torDensity h b y * torDensity h c y)| ≤ β' (c - b) * h ^ d)
    (hsp0 : torSpread (ν := ν) g β γ h 0 * (((d : ℝ) + 3) ^ d) ^ 2 * h ^ d ≤ β' 0)
    {z : Z} (hz : 0 < measProb u Q z) (P : TorPartition d ν)
    (hdisj01 : Disjoint P.A0 P.A1) (hdisj02 : Disjoint P.A0 P.A2) (hdisj12 : Disjoint P.A1 P.A2)
    (hcov : P.A0 ∪ P.A1 ∪ P.A2 = Finset.univ)
    (hapart : ∀ b ∈ P.A1, ∀ c ∈ P.A2, ⌈1 / (γ * h)⌉₊ + 2 < torDist b c) :
    (∑ b ∈ P.A1, ∑ c ∈ P.A1, measPair (β := β) (γ := γ) u Q z b c) / 2 -
      h ^ d * ∑ b ∈ P.A1, ∑ c ∈ (P.A1)ᶜ, (h ^ d * torLowKac g β γ h (c - b)) *
        (l * (measNum u Q z b / h ^ d) - l ^ 2 / 2) +
    ((∑ b ∈ P.A2, ∑ c ∈ P.A2, measPair (β := β) (γ := γ) u Q z b c) / 2 -
      h ^ d * ∑ b ∈ P.A2, ∑ c ∈ (P.A2)ᶜ, (h ^ d * torLowKac g β γ h (c - b)) *
        (r * (measNum u Q z b / h ^ d) - r ^ 2 / 2)) +
    (∑ b ∈ P.A0, (measPhi u Q z b / 2 - (β / 2) * h ^ d * measMean u Q z (fun y => (torDensity h b y) ^ 2))) +
    (1 / 4) * h ^ d * (∑ b ∈ P.A0, ∑ c ∈ P.A0, (h ^ d * torLowKac g β γ h (c - b)) *
      measMean u Q z (fun y => (torDensity h b y - torDensity h c y) ^ 2)) -
    seamLoss (β := β) (γ := γ) u Q l r z P -
    ε_pair * h ^ d * (P.A0.card : ℝ) ≤
    (∑ b : Block d ν, ∑ c : Block d ν, measPair (β := β) (γ := γ) u Q z b c) / 2 := by
  have hr0 : 0 ≤ g.r := zero_le_one.trans g.short.one_le
  have hh1 : 1 ≤ h := by linarith
  have hh0 : 0 < h := zero_lt_one.trans_le hh1
  have hhd_pos : 0 < h ^ d := pow_pos hh0 d
  let jK (k : Block d ν) : ℝ := h ^ d * torLowKac g β γ h k
  have hjK_nn (k : Block d ν) : 0 ≤ jK k := mul_nonneg hhd_pos.le (torLowKac_nonneg g hβ hγ hh0 k)
  have hjK_symm (k : Block d ν) : jK (-k) = jK k := by simp [jK, torLowKac_symm g hβ hγ hh0 hν]
  have hjK_sum : ∑ k : Block d ν, jK k ≤ β := torLowKac_sum_le g hβ hγ hh0 h1
  have hdist_sub (b c : Block d ν) : torDist (c - b) 0 = torDist b c := by
    rw [torDist_symm b c]; have := torDist_add_right (c - b) 0 b; simpa using this.symm
  -- 1. Split ∑_{b, c ∈ univ} into the 9 blocks of (A0, A1, A2)^2!
  have hsum_part (f : Block d ν → ℝ) :
      ∑ b : Block d ν, f b = (∑ b ∈ P.A0, f b) + (∑ b ∈ P.A1, f b) + (∑ b ∈ P.A2, f b) := by
    rw [← hcov, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj02, hdisj12⟩),
      Finset.sum_union hdisj01]
  have hpair_split :
      (∑ b : Block d ν, ∑ c : Block d ν, measPair (β := β) (γ := γ) u Q z b c) / 2 =
      (∑ b ∈ P.A1, ∑ c ∈ P.A1, measPair (β := β) (γ := γ) u Q z b c) / 2 +
      (∑ b ∈ P.A2, ∑ c ∈ P.A2, measPair (β := β) (γ := γ) u Q z b c) / 2 +
      (∑ b ∈ P.A0, ∑ c ∈ P.A0, measPair (β := β) (γ := γ) u Q z b c) / 2 +
      (∑ b ∈ P.A1, ∑ c ∈ P.A0, measPair (β := β) (γ := γ) u Q z b c) +
      (∑ b ∈ P.A2, ∑ c ∈ P.A0, measPair (β := β) (γ := γ) u Q z b c) +
      (∑ b ∈ P.A1, ∑ c ∈ P.A2, measPair (β := β) (γ := γ) u Q z b c) := by
    have hsym_sum (S T : Finset (Block d ν)) :
        ∑ b ∈ S, ∑ c ∈ T, measPair (β := β) (γ := γ) u Q z b c =
        ∑ c ∈ T, ∑ b ∈ S, measPair (β := β) (γ := γ) u Q z c b := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ =>
        measPair_symm u Q z b c
    rw [hsum_part]; simp_rw [hsum_part]
    simp only [Finset.sum_add_distrib]
    rw [hsym_sum P.A0 P.A1, hsym_sum P.A0 P.A2, hsym_sum P.A2 P.A1]
    ring
  -- 2. A1 × A2 pairs vanish (since torDist b c > R_range)!
  have h12_zero : ∑ b ∈ P.A1, ∑ c ∈ P.A2, measPair (β := β) (γ := γ) u Q z b c = 0 := by
    refine Finset.sum_eq_zero fun b hb => Finset.sum_eq_zero fun c hc => ?_
    have hfar : ⌈1 / (γ * h)⌉₊ + 2 < torDist (c - b) 0 := by rw [hdist_sub]; exact hapart b hb c hc
    have hne : b ≠ c := fun h => Finset.disjoint_left.mp hdisj12 hb (h ▸ hc)
    have hbd := hβ'_bd z hz b c hne
    rw [hβ'_supp (c - b) hfar, torLowKac_supp g hβ hγ hh0 hν hfar] at hbd
    simp only [mul_zero, zero_mul, sub_zero, abs_neg, abs_nonpos_iff] at hbd
    exact hbd
  -- 3. Complement tangent sums on A1ᶜ and A2ᶜ reduce to A0!
  have hcompl_A1 (b : Block d ν) (hb : b ∈ P.A1) :
      ∑ c ∈ (P.A1)ᶜ, jK (c - b) * (l * (measNum u Q z b / h ^ d) - l ^ 2 / 2) =
      ∑ c ∈ P.A0, jK (c - b) * (l * (measNum u Q z b / h ^ d) - l ^ 2 / 2) := by
    have heq : (P.A1)ᶜ = P.A0 ∪ P.A2 := by
      ext c; simp only [Finset.mem_compl, Finset.mem_union]
      constructor
      · intro hc
        have hmem : c ∈ P.A0 ∪ P.A1 ∪ P.A2 := by rw [hcov]; exact Finset.mem_univ c
        simp only [Finset.mem_union] at hmem; tauto
      · rintro (h0 | h2)
        · exact Finset.disjoint_left.mp hdisj01 h0
        · exact Finset.disjoint_right.mp hdisj12 h2
    rw [heq, Finset.sum_union hdisj02]
    have h0 : ∑ c ∈ P.A2, jK (c - b) * (l * (measNum u Q z b / h ^ d) - l ^ 2 / 2) = 0 :=
      Finset.sum_eq_zero fun c hc => by
        have hfar : ⌈1 / (γ * h)⌉₊ + 2 < torDist (c - b) 0 := by rw [hdist_sub]; exact hapart b hb c hc
        simp [jK, torLowKac_supp g hβ hγ hh0 hν hfar]
    rw [h0, add_zero]
  have hcompl_A2 (b : Block d ν) (hb : b ∈ P.A2) :
      ∑ c ∈ (P.A2)ᶜ, jK (c - b) * (r * (measNum u Q z b / h ^ d) - r ^ 2 / 2) =
      ∑ c ∈ P.A0, jK (c - b) * (r * (measNum u Q z b / h ^ d) - r ^ 2 / 2) := by
    have heq : (P.A2)ᶜ = P.A0 ∪ P.A1 := by
      ext c; simp only [Finset.mem_compl, Finset.mem_union]
      constructor
      · intro hc
        have hmem : c ∈ P.A0 ∪ P.A1 ∪ P.A2 := by rw [hcov]; exact Finset.mem_univ c
        simp only [Finset.mem_union] at hmem; tauto
      · rintro (h0 | h1)
        · exact Finset.disjoint_left.mp hdisj02 h0
        · exact Finset.disjoint_left.mp hdisj12 h1
    rw [heq, Finset.sum_union hdisj01]
    have h0 : ∑ c ∈ P.A1, jK (c - b) * (r * (measNum u Q z b / h ^ d) - r ^ 2 / 2) = 0 :=
      Finset.sum_eq_zero fun c hc => by
        have hfar : ⌈1 / (γ * h)⌉₊ + 2 < torDist (c - b) 0 := by
          rw [hdist_sub, torDist_symm]; exact hapart c hc b hb
        simp [jK, torLowKac_supp g hβ hγ hh0 hν hfar]
    rw [h0, add_zero]
  -- 4. Lower bound for cross pairs (b ∈ A_i, c ∈ A0) with ρ ∈ {l, r}
  have hcross (S : Finset (Block d ν)) (hdisj : Disjoint P.A0 S) (ρ : ℝ) :
      -h ^ d * ∑ b ∈ S, ∑ c ∈ P.A0, jK (c - b) * (ρ * (measNum u Q z b / h ^ d) - ρ ^ 2 / 2) -
      (1 / 2) * h ^ d * ∑ b ∈ S, ∑ c ∈ P.A0, jK (c - b) * measMean u Q z (fun y => (torDensity h c y) ^ 2) -
      h ^ d * ∑ b ∈ S, ∑ c ∈ P.A0, jK (c - b) *
        ((measMean u Q z (fun y => (torDensity h b y - ρ) ^ 2) +
          measMean u Q z (fun y => (torDensity h c y - ρ) ^ 2)) / 2) -
      ∑ b ∈ S, ∑ c ∈ P.A0, β' (c - b) * h ^ d ≤
      ∑ b ∈ S, ∑ c ∈ P.A0, measPair (β := β) (γ := γ) u Q z b c := by
    have hterm (b : Block d ν) (hb : b ∈ S) (c : Block d ν) (hc : c ∈ P.A0) :
        -h ^ d * jK (c - b) * (ρ * (measNum u Q z b / h ^ d) - ρ ^ 2 / 2) -
        (1 / 2) * h ^ d * jK (c - b) * measMean u Q z (fun y => (torDensity h c y) ^ 2) -
        h ^ d * jK (c - b) *
          ((measMean u Q z (fun y => (torDensity h b y - ρ) ^ 2) +
            measMean u Q z (fun y => (torDensity h c y - ρ) ^ 2)) / 2) -
        β' (c - b) * h ^ d ≤
        measPair (β := β) (γ := γ) u Q z b c := by
      have hne : b ≠ c := fun h => Finset.disjoint_left.mp hdisj hc (h ▸ hb)
      have hbd := (abs_le.mp (hβ'_bd z hz b c hne)).2
      have hid := measMean_pair_id (hQ z) hz ρ b c
      have hsq := (abs_le.mp (measMean_pair_sq (hQ z) hz ρ b c)).2
      have hlin_c : ρ * (measNum u Q z c / h ^ d) - ρ ^ 2 / 2 ≤
          (1 / 2) * measMean u Q z (fun y => (torDensity h c y) ^ 2) := by
        have hnn := measMean_nonneg (u := u) (Q := Q) (hQ z) hz.le (f := fun y => (torDensity h c y - ρ) ^ 2)
          fun _ _ _ => sq_nonneg _
        have hbm_c := torDensity_bm (ν := ν) (n := n) h c
        have hbm_c2 : BM (fun y : Position d n => (torDensity h c y) ^ 2) := by
          simpa only [sq] using hbm_c.mul hbm_c
        have hexp : (fun y : Position d n => (torDensity h c y - ρ) ^ 2) =
            fun y => (torDensity h c y) ^ 2 + ((-(2 * ρ)) * torDensity h c y + ρ ^ 2) := by funext y; ring
        rw [hexp, measMean_add (hQ z) hbm_c2 (((BM.const _).mul hbm_c).add (BM.const _)),
          measMean_add (hQ z) ((BM.const _).mul hbm_c) (BM.const _),
          measMean_const_mul, measMean_const hz, measMean_torDensity] at hnn
        linarith
      have hfac : 0 ≤ h ^ d * jK (c - b) := mul_nonneg hhd_pos.le (hjK_nn (c - b))
      have hprod_le : h ^ d * jK (c - b) * measMean u Q z (fun y => torDensity h b y * torDensity h c y) ≤
          h ^ d * jK (c - b) * (ρ * (measNum u Q z b / h ^ d) - ρ ^ 2 / 2) +
          (1 / 2) * h ^ d * jK (c - b) * measMean u Q z (fun y => (torDensity h c y) ^ 2) +
          h ^ d * jK (c - b) *
            ((measMean u Q z (fun y => (torDensity h b y - ρ) ^ 2) +
              measMean u Q z (fun y => (torDensity h c y - ρ) ^ 2)) / 2) := by
        rw [hid]
        have hle1 := mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add (le_refl (ρ * (measNum u Q z b / h ^ d) - ρ ^ 2 / 2)) hlin_c) hsq) hfac
        linarith
      change -measPair (β := β) (γ := γ) u Q z b c -
        h ^ d * jK (c - b) * measMean u Q z (fun y => torDensity h b y * torDensity h c y) ≤ β' (c - b) * h ^ d at hbd
      linarith
    have hsum := Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun c hc => hterm b hb c hc
    have hrew : ∑ b ∈ S, ∑ c ∈ P.A0,
        (-h ^ d * jK (c - b) * (ρ * (measNum u Q z b / h ^ d) - ρ ^ 2 / 2) -
         (1 / 2) * h ^ d * jK (c - b) * measMean u Q z (fun y => (torDensity h c y) ^ 2) -
         h ^ d * jK (c - b) *
           ((measMean u Q z (fun y => (torDensity h b y - ρ) ^ 2) +
             measMean u Q z (fun y => (torDensity h c y - ρ) ^ 2)) / 2) -
         β' (c - b) * h ^ d) =
        -h ^ d * ∑ b ∈ S, ∑ c ∈ P.A0, jK (c - b) * (ρ * (measNum u Q z b / h ^ d) - ρ ^ 2 / 2) -
        (1 / 2) * h ^ d * ∑ b ∈ S, ∑ c ∈ P.A0, jK (c - b) * measMean u Q z (fun y => (torDensity h c y) ^ 2) -
        h ^ d * ∑ b ∈ S, ∑ c ∈ P.A0, jK (c - b) *
          ((measMean u Q z (fun y => (torDensity h b y - ρ) ^ 2) +
            measMean u Q z (fun y => (torDensity h c y - ρ) ^ 2)) / 2) -
        ∑ b ∈ S, ∑ c ∈ P.A0, β' (c - b) * h ^ d := by
      simp only [Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; congr 1; congr 1
      · refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
      · refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
      · refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
    rwa [hrew] at hsum
  -- 5. Lower bound for A0 × A0 pairs: intra-block + off-diagonal gradient identity!
  have hA0_pairs :
      (∑ b ∈ P.A0, measPhi u Q z b / 2) -
      (1 / 2) * h ^ d * (∑ b ∈ P.A0, ∑ c ∈ P.A0, jK (c - b) * measMean u Q z (fun y => (torDensity h b y) ^ 2)) +
      (1 / 4) * h ^ d * (∑ b ∈ P.A0, ∑ c ∈ P.A0, jK (c - b) *
        measMean u Q z (fun y => (torDensity h b y - torDensity h c y) ^ 2)) -
      (1 / 2) * (∑ b ∈ P.A0, ∑ c ∈ P.A0, β' (c - b) * h ^ d) ≤
      (∑ b ∈ P.A0, ∑ c ∈ P.A0, measPair (β := β) (γ := γ) u Q z b c) / 2 := by
    -- Split b = c and b ≠ c!
    have hdiag (b : Block d ν) :
        measPhi u Q z b - h ^ d * jK 0 * measMean u Q z (fun y => (torDensity h b y) ^ 2) - β' 0 * h ^ d ≤
        measPair (β := β) (γ := γ) u Q z b b := by
      have hi := intra_block_wrapJ_le hβ hγ hh0 hν u Q hQ hz b
      have hhi_eq : torHighKac (ν := ν) g β γ h 0 = torLowKac (ν := ν) g β γ h 0 + torSpread (ν := ν) g β γ h 0 := by
        unfold torHighKac torLowKac torSpread spread; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => by ring
      have hnum2_eq : measMean u Q z (fun y => (number h (torLift b) y) ^ 2) =
          (h ^ d) ^ 2 * measMean u Q z (fun y => (torDensity h b y) ^ 2) := by
        rw [← measMean_const_mul]
        congr 1; funext y; unfold torDensity; field_simp [hhd_pos.ne']
      have hnum2_bd : measMean u Q z (fun y => (torDensity h b y) ^ 2) ≤ (((d : ℝ) + 3) ^ d) ^ 2 := by
        have hbm_b := torDensity_bm (ν := ν) (n := n) h b
        have hbm_b2 : BM (fun y : Position d n => (torDensity h b y) ^ 2) := by simpa only [sq] using hbm_b.mul hbm_b
        have h := measMean_mono_ae (u := u) (Q := Q) (hQ z) hz.le hbm_b2 (BM.const ((((d : ℝ) + 3) ^ d) ^ 2))
          fun y hs _ => by
            have hocc : number h (torLift b) y ≤ cellCount d h :=
              card_le_cellCount hs _ (fun a => h * ((torLift b a : ℤ) : ℝ)) hh0.le fun i hi a => by
                have := (mem_selected.mp hi) a (mem_univ _); exact ⟨this.1, this.2.le⟩
            have htd : torDensity h b y ≤ ((d : ℝ) + 3) ^ d := by
              unfold torDensity; rw [div_le_iff₀ hhd_pos]
              have hc : cellCount d h ≤ ((d : ℝ) + 3) ^ d * h ^ d := by
                unfold cellCount; rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) d
              exact hocc.trans hc
            exact pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hhd_pos.le) htd 2
        rwa [measMean_const hz] at h
      have hsp_le : torSpread (ν := ν) g β γ h 0 * ((h ^ d) ^ 2 * measMean u Q z (fun y => (torDensity h b y) ^ 2)) ≤
          β' 0 * h ^ d := by
        have hsp_nn := torSpread_nonneg g hβ hγ hh0 (ν := ν) 0
        calc _ ≤ torSpread (ν := ν) g β γ h 0 * ((h ^ d) ^ 2 * (((d : ℝ) + 3) ^ d) ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnum2_bd (sq_nonneg _)) hsp_nn
          _ = (torSpread (ν := ν) g β γ h 0 * (((d : ℝ) + 3) ^ d) ^ 2 * h ^ d) * h ^ d := by ring
          _ ≤ β' 0 * h ^ d := mul_le_mul_of_nonneg_right hsp0 hhd_pos.le
      rw [hhi_eq, hnum2_eq] at hi
      unfold jK; nlinarith
    have hoff (b c : Block d ν) (hne : b ≠ c) :
        -(1 / 2) * h ^ d * jK (c - b) * measMean u Q z (fun y => (torDensity h b y) ^ 2) -
        (1 / 2) * h ^ d * jK (c - b) * measMean u Q z (fun y => (torDensity h c y) ^ 2) +
        (1 / 2) * h ^ d * jK (c - b) * measMean u Q z (fun y => (torDensity h b y - torDensity h c y) ^ 2) -
        β' (c - b) * h ^ d ≤
        measPair (β := β) (γ := γ) u Q z b c := by
      have hbd := (abs_le.mp (hβ'_bd z hz b c hne)).2
      have hbm_b := torDensity_bm (ν := ν) (n := n) h b
      have hbm_c := torDensity_bm (ν := ν) (n := n) h c
      have hbm_b2 : BM (fun y : Position d n => (torDensity h b y) ^ 2) := by simpa only [sq] using hbm_b.mul hbm_b
      have hbm_c2 : BM (fun y : Position d n => (torDensity h c y) ^ 2) := by simpa only [sq] using hbm_c.mul hbm_c
      have hbm_d2 : BM (fun y : Position d n => (torDensity h b y - torDensity h c y) ^ 2) := by
        simpa only [sq] using (hbm_b.sub hbm_c).mul (hbm_b.sub hbm_c)
      have hid : measMean u Q z (fun y => torDensity h b y * torDensity h c y) =
          (1 / 2) * measMean u Q z (fun y => (torDensity h b y) ^ 2) +
          (1 / 2) * measMean u Q z (fun y => (torDensity h c y) ^ 2) -
          (1 / 2) * measMean u Q z (fun y => (torDensity h b y - torDensity h c y) ^ 2) := by
        have heq : (fun y : Position d n => torDensity h b y * torDensity h c y) =
            fun y => ((1 / 2) * (torDensity h b y) ^ 2 + (1 / 2) * (torDensity h c y) ^ 2) -
              (1 / 2) * (torDensity h b y - torDensity h c y) ^ 2 := by funext y; ring
        rw [heq, measMean_sub (hQ z) (((BM.const _).mul hbm_b2).add ((BM.const _).mul hbm_c2)) ((BM.const _).mul hbm_d2),
          measMean_add (hQ z) ((BM.const _).mul hbm_b2) ((BM.const _).mul hbm_c2),
          measMean_const_mul, measMean_const_mul, measMean_const_mul]
      change -measPair (β := β) (γ := γ) u Q z b c -
        h ^ d * jK (c - b) * measMean u Q z (fun y => torDensity h b y * torDensity h c y) ≤ β' (c - b) * h ^ d at hbd
      rw [hid] at hbd; linarith
    have hsum_A0 :
        ∑ b ∈ P.A0, (measPhi u Q z b -
          h ^ d * jK 0 * measMean u Q z (fun y => (torDensity h b y) ^ 2) - β' 0 * h ^ d) +
        ∑ b ∈ P.A0, ∑ c ∈ (P.A0).erase b,
          (-(1 / 2) * h ^ d * jK (c - b) * measMean u Q z (fun y => (torDensity h b y) ^ 2) -
           (1 / 2) * h ^ d * jK (c - b) * measMean u Q z (fun y => (torDensity h c y) ^ 2) +
           (1 / 2) * h ^ d * jK (c - b) * measMean u Q z (fun y => (torDensity h b y - torDensity h c y) ^ 2) -
           β' (c - b) * h ^ d) ≤
        ∑ b ∈ P.A0, ∑ c ∈ P.A0, measPair (β := β) (γ := γ) u Q z b c := by
      have hsplit : ∑ b ∈ P.A0, ∑ c ∈ P.A0, measPair (β := β) (γ := γ) u Q z b c =
          (∑ b ∈ P.A0, measPair (β := β) (γ := γ) u Q z b b) +
          ∑ b ∈ P.A0, ∑ c ∈ (P.A0).erase b, measPair (β := β) (γ := γ) u Q z b c := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b hb => (Finset.add_sum_erase _ _ hb).symm
      rw [hsplit]
      exact add_le_add (Finset.sum_le_sum fun b _ => hdiag b)
        (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c hc => hoff b c (Finset.mem_erase.mp hc).1.symm)
    -- Recombine diagonal + off-diagonal sums over P.A0 × P.A0!
    have hsym_n2 : ∑ b ∈ P.A0, ∑ c ∈ (P.A0).erase b,
        jK (c - b) * measMean u Q z (fun y => (torDensity h c y) ^ 2) =
        ∑ b ∈ P.A0, ∑ c ∈ (P.A0).erase b,
          jK (c - b) * measMean u Q z (fun y => (torDensity h b y) ^ 2) := by
      have h1 (f : Block d ν → Block d ν → ℝ) :
          ∑ b ∈ P.A0, ∑ c ∈ (P.A0).erase b, f b c = ∑ b ∈ P.A0, ∑ c ∈ P.A0, if c ≠ b then f b c else 0 :=
        Finset.sum_congr rfl fun b _ => by rw [← Finset.sum_filter]; congr 1; ext c; simp [and_comm]
      rw [h1, h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
      by_cases hne : c ≠ b
      · rw [ite_eq_left hne.symm, ite_eq_left hne, ← hjK_symm (c - b), neg_sub]
      · rw [ite_eq_right (fun h => hne h.symm), ite_eq_right hne]
    have hdiag_diff0 (b : Block d ν) :
        measMean u Q z (fun y => (torDensity h b y - torDensity h b y) ^ 2) = 0 := by
      simp [measMean, Slice.meanPotential]
    have hrecomb :
        (∑ b ∈ P.A0, (measPhi u Q z b -
          h ^ d * jK 0 * measMean u Q z (fun y => (torDensity h b y) ^ 2) - β' 0 * h ^ d) +
         ∑ b ∈ P.A0, ∑ c ∈ (P.A0).erase b,
          (-(1 / 2) * h ^ d * jK (c - b) * measMean u Q z (fun y => (torDensity h b y) ^ 2) -
           (1 / 2) * h ^ d * jK (c - b) * measMean u Q z (fun y => (torDensity h c y) ^ 2) +
           (1 / 2) * h ^ d * jK (c - b) * measMean u Q z (fun y => (torDensity h b y - torDensity h c y) ^ 2) -
           β' (c - b) * h ^ d)) / 2 =
        (∑ b ∈ P.A0, measPhi u Q z b / 2) -
        (1 / 2) * h ^ d * (∑ b ∈ P.A0, ∑ c ∈ P.A0, jK (c - b) * measMean u Q z (fun y => (torDensity h b y) ^ 2)) +
        (1 / 4) * h ^ d * (∑ b ∈ P.A0, ∑ c ∈ P.A0, jK (c - b) *
          measMean u Q z (fun y => (torDensity h b y - torDensity h c y) ^ 2)) -
        (1 / 2) * (∑ b ∈ P.A0, ∑ c ∈ P.A0, β' (c - b) * h ^ d) := by
      have hmerge (F : Block d ν → Block d ν → ℝ) :
          (∑ b ∈ P.A0, F b b) + (∑ b ∈ P.A0, ∑ c ∈ (P.A0).erase b, F b c) =
          ∑ b ∈ P.A0, ∑ c ∈ P.A0, F b c := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b hb => Finset.add_sum_erase _ _ hb
      have hA : ∑ b ∈ P.A0, ∑ c ∈ (P.A0).erase b,
          (-(1 / 2) * h ^ d * jK (c - b) * measMean u Q z (fun y => (torDensity h b y) ^ 2) -
           (1 / 2) * h ^ d * jK (c - b) * measMean u Q z (fun y => (torDensity h c y) ^ 2) +
           (1 / 2) * h ^ d * jK (c - b) * measMean u Q z (fun y => (torDensity h b y - torDensity h c y) ^ 2) -
           β' (c - b) * h ^ d) =
          -(1 / 2) * h ^ d * (∑ b ∈ P.A0, ∑ c ∈ (P.A0).erase b, jK (c - b) * measMean u Q z (fun y => (torDensity h b y) ^ 2)) -
          (1 / 2) * h ^ d * (∑ b ∈ P.A0, ∑ c ∈ (P.A0).erase b, jK (c - b) * measMean u Q z (fun y => (torDensity h c y) ^ 2)) +
          (1 / 2) * h ^ d * (∑ b ∈ P.A0, ∑ c ∈ (P.A0).erase b, jK (c - b) * measMean u Q z (fun y => (torDensity h b y - torDensity h c y) ^ 2)) -
          ∑ b ∈ P.A0, ∑ c ∈ (P.A0).erase b, β' (c - b) * h ^ d := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      have hB : ∑ b ∈ P.A0, (measPhi u Q z b -
          h ^ d * jK 0 * measMean u Q z (fun y => (torDensity h b y) ^ 2) - β' 0 * h ^ d) =
          (∑ b ∈ P.A0, measPhi u Q z b) -
          h ^ d * (∑ b ∈ P.A0, jK (b - b) * measMean u Q z (fun y => (torDensity h b y) ^ 2)) -
          ∑ b ∈ P.A0, β' (b - b) * h ^ d := by
        simp only [sub_self, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
      rw [hA, hB, hsym_n2]
      have hm1 := hmerge (fun b c => jK (c - b) * measMean u Q z (fun y => (torDensity h b y) ^ 2))
      have hm2 := hmerge (fun b c => β' (c - b) * h ^ d)
      have hm3 := hmerge (fun b c => jK (c - b) * measMean u Q z (fun y => (torDensity h b y - torDensity h c y) ^ 2))
      have hzd : ∑ b ∈ P.A0, jK (b - b) * measMean u Q z (fun y => (torDensity h b y - torDensity h b y) ^ 2) = 0 :=
        Finset.sum_eq_zero fun b _ => by rw [hdiag_diff0 b, mul_zero]
      rw [hzd, zero_add] at hm3
      have hphi_div : (∑ b ∈ P.A0, measPhi u Q z b) / 2 = ∑ b ∈ P.A0, measPhi u Q z b / 2 := Finset.sum_div ..
      rw [← hm1, ← hm2, ← hm3, ← hphi_div]; ring
    linarith [div_le_div_of_nonneg_right hsum_A0 (by norm_num : (0 : ℝ) ≤ 2), hrecomb]
  -- 6. Combine n_b^2 terms over c ∈ A0 ∪ A1 ∪ A2 = univ (≤ β) and β' error terms (≤ ε_pair * h^d * |A0|)!
  have hsq_tot :
      (1 / 2) * h ^ d * (∑ b ∈ P.A1, ∑ c ∈ P.A0, jK (c - b) * measMean u Q z (fun y => (torDensity h c y) ^ 2)) +
      (1 / 2) * h ^ d * (∑ b ∈ P.A2, ∑ c ∈ P.A0, jK (c - b) * measMean u Q z (fun y => (torDensity h c y) ^ 2)) +
      (1 / 2) * h ^ d * (∑ b ∈ P.A0, ∑ c ∈ P.A0, jK (c - b) * measMean u Q z (fun y => (torDensity h b y) ^ 2)) ≤
      ∑ b ∈ P.A0, (β / 2) * h ^ d * measMean u Q z (fun y => (torDensity h b y) ^ 2) := by
    have hsw (S : Finset (Block d ν)) :
        ∑ b ∈ S, ∑ c ∈ P.A0, jK (c - b) * measMean u Q z (fun y => (torDensity h c y) ^ 2) =
        ∑ c ∈ P.A0, ∑ b ∈ S, jK (b - c) * measMean u Q z (fun y => (torDensity h c y) ^ 2) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by
        rw [← hjK_symm (b - c), neg_sub]
    rw [hsw P.A1, hsw P.A2]
    have hmerge :
        (∑ c ∈ P.A0, ∑ b ∈ P.A1, jK (b - c) * measMean u Q z (fun y => (torDensity h c y) ^ 2)) +
        (∑ c ∈ P.A0, ∑ b ∈ P.A2, jK (b - c) * measMean u Q z (fun y => (torDensity h c y) ^ 2)) +
        (∑ b ∈ P.A0, ∑ c ∈ P.A0, jK (c - b) * measMean u Q z (fun y => (torDensity h b y) ^ 2)) =
        ∑ c ∈ P.A0, (∑ b : Block d ν, jK (b - c)) * measMean u Q z (fun y => (torDensity h c y) ^ 2) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_mul, hsum_part]
      ring
    have hle_b (c : Block d ν) : (∑ b : Block d ν, jK (b - c)) ≤ β := by
      have hre : ∑ b : Block d ν, jK (b - c) = ∑ k : Block d ν, jK k :=
        Finset.sum_equiv (Equiv.subRight c) (fun _ => by simp) (fun _ _ => rfl)
      rw [hre]; exact hjK_sum
    have hnn_n2 (c : Block d ν) : 0 ≤ measMean u Q z (fun y => (torDensity h c y) ^ 2) :=
      measMean_nonneg (u := u) (Q := Q) (hQ z) hz.le fun _ _ _ => sq_nonneg _
    have htot_le : (1 / 2) * h ^ d *
        ∑ c ∈ P.A0, (∑ b : Block d ν, jK (b - c)) * measMean u Q z (fun y => (torDensity h c y) ^ 2) ≤
        ∑ c ∈ P.A0, (β / 2) * h ^ d * measMean u Q z (fun y => (torDensity h c y) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun c _ => ?_
      have := mul_le_mul_of_nonneg_right (hle_b c) (hnn_n2 c)
      have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ (1 / 2) * h ^ d)
      linarith
    have hdist_fac :
        (1 / 2) * h ^ d * (∑ c ∈ P.A0, ∑ b ∈ P.A1, jK (b - c) * measMean u Q z (fun y => (torDensity h c y) ^ 2)) +
        (1 / 2) * h ^ d * (∑ c ∈ P.A0, ∑ b ∈ P.A2, jK (b - c) * measMean u Q z (fun y => (torDensity h c y) ^ 2)) +
        (1 / 2) * h ^ d * (∑ b ∈ P.A0, ∑ c ∈ P.A0, jK (c - b) * measMean u Q z (fun y => (torDensity h b y) ^ 2)) =
        (1 / 2) * h ^ d * ((∑ c ∈ P.A0, ∑ b ∈ P.A1, jK (b - c) * measMean u Q z (fun y => (torDensity h c y) ^ 2)) +
          (∑ c ∈ P.A0, ∑ b ∈ P.A2, jK (b - c) * measMean u Q z (fun y => (torDensity h c y) ^ 2)) +
          (∑ b ∈ P.A0, ∑ c ∈ P.A0, jK (c - b) * measMean u Q z (fun y => (torDensity h b y) ^ 2))) := by ring
    rw [hdist_fac, hmerge]
    exact htot_le
  have hβ'_tot :
      (∑ b ∈ P.A1, ∑ c ∈ P.A0, β' (c - b) * h ^ d) +
      (∑ b ∈ P.A2, ∑ c ∈ P.A0, β' (c - b) * h ^ d) +
      (1 / 2) * (∑ b ∈ P.A0, ∑ c ∈ P.A0, β' (c - b) * h ^ d) ≤
      ε_pair * h ^ d * (P.A0.card : ℝ) := by
    have hhalf : (1 / 2) * (∑ b ∈ P.A0, ∑ c ∈ P.A0, β' (c - b) * h ^ d) ≤
        ∑ b ∈ P.A0, ∑ c ∈ P.A0, β' (c - b) * h ^ d := by
      have hnn : 0 ≤ ∑ b ∈ P.A0, ∑ c ∈ P.A0, β' (c - b) * h ^ d :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (hβ'_nn _) hhd_pos.le
      linarith
    have hmerge :
        (∑ b ∈ P.A1, ∑ c ∈ P.A0, β' (c - b) * h ^ d) +
        (∑ b ∈ P.A2, ∑ c ∈ P.A0, β' (c - b) * h ^ d) +
        (∑ b ∈ P.A0, ∑ c ∈ P.A0, β' (c - b) * h ^ d) =
        ∑ c ∈ P.A0, (∑ b : Block d ν, β' (c - b)) * h ^ d := by
      have hsw (S : Finset (Block d ν)) :
          ∑ b ∈ S, ∑ c ∈ P.A0, β' (c - b) * h ^ d = ∑ c ∈ P.A0, ∑ b ∈ S, β' (c - b) * h ^ d :=
        Finset.sum_comm
      rw [hsw P.A1, hsw P.A2, hsw P.A0, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_mul, hsum_part]; ring
    have hsum_c (c : Block d ν) : ∑ b : Block d ν, β' (c - b) ≤ ε_pair := by
      have hre : ∑ b : Block d ν, β' (c - b) = ∑ k : Block d ν, β' k :=
        Finset.sum_equiv (Equiv.subLeft c) (fun _ => by simp) (fun _ _ => rfl)
      rw [hre]; exact hβ'_sum
    calc _ ≤ ∑ c ∈ P.A0, (∑ b : Block d ν, β' (c - b)) * h ^ d := by linarith
      _ ≤ ∑ _c ∈ P.A0, ε_pair * h ^ d := Finset.sum_le_sum fun c _ =>
          mul_le_mul_of_nonneg_right (hsum_c c) hhd_pos.le
      _ = ε_pair * h ^ d * (P.A0.card : ℝ) := by simp [mul_comm]
  -- Assemble all pieces!
  have h1 := hcross P.A1 hdisj01 l
  have h2 := hcross P.A2 hdisj02 r
  have hcA1 : ∑ b ∈ P.A1, ∑ c ∈ (P.A1)ᶜ, jK (c - b) * (l * (measNum u Q z b / h ^ d) - l ^ 2 / 2) =
      ∑ b ∈ P.A1, ∑ c ∈ P.A0, jK (c - b) * (l * (measNum u Q z b / h ^ d) - l ^ 2 / 2) :=
    Finset.sum_congr rfl fun b hb => hcompl_A1 b hb
  have hcA2 : ∑ b ∈ P.A2, ∑ c ∈ (P.A2)ᶜ, jK (c - b) * (r * (measNum u Q z b / h ^ d) - r ^ 2 / 2) =
      ∑ b ∈ P.A2, ∑ c ∈ P.A0, jK (c - b) * (r * (measNum u Q z b / h ^ d) - r ^ 2 / 2) :=
    Finset.sum_congr rfl fun b hb => hcompl_A2 b hb
  have hseam_eq : seamLoss (β := β) (γ := γ) u Q l r z P =
      h ^ d * ∑ b ∈ P.A1, ∑ c ∈ P.A0, jK (c - b) *
        ((measMean u Q z (fun y => (torDensity h b y - l) ^ 2) +
          measMean u Q z (fun y => (torDensity h c y - l) ^ 2)) / 2) +
      h ^ d * ∑ b ∈ P.A2, ∑ c ∈ P.A0, jK (c - b) *
        ((measMean u Q z (fun y => (torDensity h b y - r) ^ 2) +
          measMean u Q z (fun y => (torDensity h c y - r) ^ 2)) / 2) := by
    unfold seamLoss jK; ring
  have hA0_sub : ∑ b ∈ P.A0, (measPhi u Q z b / 2 - (β / 2) * h ^ d * measMean u Q z (fun y => (torDensity h b y) ^ 2)) =
      (∑ b ∈ P.A0, measPhi u Q z b / 2) -
      ∑ b ∈ P.A0, (β / 2) * h ^ d * measMean u Q z (fun y => (torDensity h b y) ^ 2) :=
    Finset.sum_sub_distrib _ _
  rw [hpair_split, h12_zero, add_zero, hA0_sub]
  change _ ≤ _
  rw [show ∑ b ∈ P.A1, ∑ c ∈ (P.A1)ᶜ, (h ^ d * torLowKac g β γ h (c - b)) * (l * (measNum u Q z b / h ^ d) - l ^ 2 / 2) =
      ∑ b ∈ P.A1, ∑ c ∈ P.A0, jK (c - b) * (l * (measNum u Q z b / h ^ d) - l ^ 2 / 2) from hcA1,
    show ∑ b ∈ P.A2, ∑ c ∈ (P.A2)ᶜ, (h ^ d * torLowKac g β γ h (c - b)) * (r * (measNum u Q z b / h ^ d) - r ^ 2 / 2) =
      ∑ b ∈ P.A2, ∑ c ∈ P.A0, jK (c - b) * (r * (measNum u Q z b / h ^ d) - r ^ 2 / 2) from hcA2,
    hseam_eq]
  linarith [h1, h2, hA0_pairs, hsq_tot, hβ'_tot]

end QuantumVDW.TwoPhase
