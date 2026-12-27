module

public import QuantumVDW.LatticeCut

/-!
# Concrete density sampler and pointwise occupation charges
## version 0.10 — 20261226. Builds the uniform box-average sensor matrix and derives all pointwise wall, shell, particle, and variance bounds in terms of the local payment functional.
-/

@[expose] public section
open Set Finset
noncomputable section
namespace QuantumVDW.Walls
open Kac Corridor Glue Packing

variable {d n : ℕ}

/-! ## Sensor matrix from a finite board and box radius -/

def sensorMatrix (B₀ : Finset (Site d)) (J : ℕ) {r : ℝ} (hr : 0 < r) :
    Matrix d (1 / (r / 16)) :=
  let S_sens := expandFin J B₀
  let S_src := expandFin J S_sens
  let eSens := Fintype.equivFin ↥S_sens
  let eSrc := Fintype.equivFin ↥S_src
  let ζ := r / 16
  let volJ : ℝ := (2 * (J : ℝ) + 1) ^ d
  { sensors := Fintype.card ↥S_sens
    cells := Fintype.card ↥S_src
    loc := fun i => (eSens.symm i).val
    injective := fun _ _ h => eSens.symm.injective (Subtype.ext h)
    source := fun k => (eSrc.symm k).val
    inj := fun _ _ h => eSrc.symm.injective (Subtype.ext h)
    coeff := fun i k =>
      if (eSrc.symm k).val ∈ cube (eSens.symm i).val J then 1 / (ζ * volJ) else 0
    offset := fun _ => -(r - 2 * ζ) / ζ
    row := fun i => by
      have hζ : 0 < ζ := by unfold ζ; positivity
      have hvol : 0 < volJ := by unfold volJ; positivity
      have hpos : 0 ≤ 1 / (ζ * volJ) := by positivity
      have hsum : ∑ k : Fin (Fintype.card ↥S_src),
          |if (eSrc.symm k).val ∈ cube (eSens.symm i).val J then 1 / (ζ * volJ) else 0| =
          ((Finset.univ.filter fun k : Fin (Fintype.card ↥S_src) =>
            (eSrc.symm k).val ∈ cube (eSens.symm i).val J).card : ℝ) * (1 / (ζ * volJ)) := by
        simp only [apply_ite abs, abs_zero, abs_of_nonneg hpos, ← Finset.sum_filter,
          Finset.sum_const, nsmul_eq_mul]
      rw [hsum]
      have hcard : (Finset.univ.filter fun k : Fin (Fintype.card ↥S_src) =>
          (eSrc.symm k).val ∈ cube (eSens.symm i).val J).card ≤ (cube (eSens.symm i).val J).card := by
        refine Finset.card_le_card_of_injOn (fun k => (eSrc.symm k).val) ?_ ?_
        · intro k hk; exact (Finset.mem_filter.mp hk).2
        · intro _ _ _ _ h; exact eSrc.symm.injective (Subtype.ext h)
      have hcr : ((Finset.univ.filter fun k : Fin (Fintype.card ↥S_src) =>
          (eSrc.symm k).val ∈ cube (eSens.symm i).val J).card : ℝ) ≤ volJ := by
        have := (Nat.cast_le (α := ℝ)).mpr hcard
        simpa [volJ, card_cube] using this
      calc _ ≤ volJ * (1 / (ζ * volJ)) := mul_le_mul_of_nonneg_right hcr hpos
        _ = 1 / ζ := by field_simp [hζ.ne', hvol.ne']
    col := fun k => by
      have hζ : 0 < ζ := by unfold ζ; positivity
      have hvol : 0 < volJ := by unfold volJ; positivity
      have hpos : 0 ≤ 1 / (ζ * volJ) := by positivity
      have hsum : ∑ i : Fin (Fintype.card ↥S_sens),
          |if (eSrc.symm k).val ∈ cube (eSens.symm i).val J then 1 / (ζ * volJ) else 0| =
          ((Finset.univ.filter fun i : Fin (Fintype.card ↥S_sens) =>
            (eSrc.symm k).val ∈ cube (eSens.symm i).val J).card : ℝ) * (1 / (ζ * volJ)) := by
        simp only [apply_ite abs, abs_zero, abs_of_nonneg hpos, ← Finset.sum_filter,
          Finset.sum_const, nsmul_eq_mul]
      rw [hsum]
      have hcard : (Finset.univ.filter fun i : Fin (Fintype.card ↥S_sens) =>
          (eSrc.symm k).val ∈ cube (eSens.symm i).val J).card ≤ (cube (eSrc.symm k).val J).card := by
        refine Finset.card_le_card_of_injOn (fun i => (eSens.symm i).val) ?_ ?_
        · intro i hi
          exact mem_cube.mpr (mem_cube.mp (Finset.mem_filter.mp hi).2).symm
        · intro _ _ _ _ h; exact eSens.symm.injective (Subtype.ext h)
      have hcr : ((Finset.univ.filter fun i : Fin (Fintype.card ↥S_sens) =>
          (eSrc.symm k).val ∈ cube (eSens.symm i).val J).card : ℝ) ≤ volJ := by
        have := (Nat.cast_le (α := ℝ)).mpr hcard
        simpa [volJ, card_cube] using this
      calc _ ≤ volJ * (1 / (ζ * volJ)) := mul_le_mul_of_nonneg_right hcr hpos
        _ = 1 / ζ := by field_simp [hζ.ne', hvol.ne'] }

lemma sensorMatrix_mem_loc (B₀ : Finset (Site d)) (J : ℕ) {r : ℝ} (hr : 0 < r) (s : Site d) :
    (∃ i, (sensorMatrix B₀ J hr).loc i = s) ↔ s ∈ expandFin J B₀ := by
  let S_sens := expandFin J B₀
  let eSens := Fintype.equivFin ↥S_sens
  constructor
  · rintro ⟨i, rfl⟩
    exact (eSens.symm i).property
  · intro hs
    refine ⟨eSens ⟨s, hs⟩, ?_⟩
    change (eSens.symm (eSens ⟨s, hs⟩)).val = s
    simp

lemma sensorMatrix_sum (B₀ : Finset (Site d)) (J : ℕ) {r : ℝ} (hr : 0 < r)
    (u : Site d → ℝ) (i : Fin (sensorMatrix B₀ J hr).sensors) :
    (∑ k, (sensorMatrix B₀ J hr).coeff i k * u ((sensorMatrix B₀ J hr).source k)) +
      (sensorMatrix B₀ J hr).offset i =
    (boxAvg J u ((sensorMatrix B₀ J hr).loc i) - (r - 2 * (r / 16))) / (r / 16) := by
  let S_sens := expandFin J B₀
  let S_src := expandFin J S_sens
  let eSens := Fintype.equivFin ↥S_sens
  let eSrc := Fintype.equivFin ↥S_src
  let ζ := r / 16
  let volJ : ℝ := (2 * (J : ℝ) + 1) ^ d
  have hζ : 0 < ζ := by unfold ζ; positivity
  have hvol : 0 < volJ := by unfold volJ; positivity
  let s : Site d := (eSens.symm i).val
  have hsub : cube s J ⊆ S_src := fun y hy =>
    mem_expandFin.mpr ⟨s, (eSens.symm i).property, mem_cube.mp hy⟩
  have hsum : ∑ k : Fin (Fintype.card ↥S_src),
      (if (eSrc.symm k).val ∈ cube s J then 1 / (ζ * volJ) else 0) * u (eSrc.symm k).val =
      (1 / (ζ * volJ)) * ∑ y ∈ cube s J, u y := by
    simp only [ite_mul, zero_mul, ← Finset.sum_filter, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_bij (fun k _ => (eSrc.symm k).val) ?_ ?_ ?_ ?_
    · intro k hk; exact (Finset.mem_filter.mp hk).2
    · intro _ _ _ _ h; exact eSrc.symm.injective (Subtype.ext h)
    · intro y hy
      refine ⟨eSrc ⟨y, hsub hy⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simpa using hy
      · simp
    · intro _ _; rfl
  change (∑ k : Fin (Fintype.card ↥S_src),
      (if (eSrc.symm k).val ∈ cube s J then 1 / (ζ * volJ) else 0) * u (eSrc.symm k).val) +
      (-(r - 2 * ζ) / ζ) = (boxAvg J u s - (r - 2 * ζ)) / ζ
  rw [hsum, boxAvg]
  change (1 / (ζ * volJ)) * (∑ y ∈ cube s J, u y) + -(r - 2 * ζ) / ζ =
    ((∑ y ∈ cube s J, u y) / volJ - (r - 2 * ζ)) / ζ
  field_simp [hζ.ne', hvol.ne']
  ring

lemma sensor_readout_approx {B h r : ℝ} (hB : ProfileBound B) (hd : 2 ≤ d) (hh : 5 ≤ h)
    (hr : 0 < r) (B₀ : Finset (Site d)) (J : ℕ) {x : Position d n} (hx : separated x)
    (i : Fin (sensorMatrix B₀ J hr).sensors) :
    let P := sensorMatrix B₀ J hr
    let M := P.field hB h n
    let u := fun b => number h b x / h ^ d
    |M.value x i - (boxAvg J u (P.loc i) - (r - 2 * (r / 16))) / (r / 16)| ≤
      (1 / (r / 16)) * (cellPrice d 0 / h) := by
  let P := sensorMatrix B₀ J hr
  have h1 := smooth_accuracy hB hd hh P.source P.coeff P.offset i (P.row i) hx
  rw [sensorMatrix_sum B₀ J hr (fun b => number h b x / h ^ d) i] at h1
  exact h1

/-! ## Consequences of positive label probability -/

lemma number_zero_of_not_mem {h : ℝ} (hh : 0 < h) {B₀ : Finset (Site d)} {x : Position d n}
    (hx : ∀ k, x k ∈ region h B₀) {b : Site d} (hb : b ∉ B₀) :
    number h b x = 0 := by
  unfold number occupants
  have he : selected (box h b) x = ∅ := by
    ext k
    simp only [mem_selected, Finset.notMem_empty, iff_false]
    intro hk
    have h1 := (mem_region hh).mp (hx k)
    have h2 := (mem_box hh).mp hk
    rw [h2] at h1
    exact hb h1
  simp [he]

lemma boxAvg_zero_outside {h : ℝ} (hh : 0 < h) {B₀ : Finset (Site d)} {J : ℕ} {x : Position d n}
    (hx : ∀ k, x k ∈ region h B₀) {s : Site d} (hs : s ∉ expandFin J B₀) :
    boxAvg J (fun b => number h b x / h ^ d) s = 0 := by
  unfold boxAvg
  have h0 : ∑ y ∈ cube s J, number h y x / h ^ d = 0 := by
    refine Finset.sum_eq_zero fun y hy => ?_
    have hyB : y ∉ B₀ := fun hyB =>
      hs (mem_expandFin.mpr ⟨y, hyB, (mem_cube.mp hy).symm⟩)
    simp [number_zero_of_not_mem hh hx hyB]
  simp [h0]

lemma label_pos_of_familyProb {I : Type} [Fintype I] [DecidableEq I] {m : I → ℝ}
    {g : I → Fin 2} (hp : 0 < Measurement.familyProb label m g) (i : I) :
    0 < label (g i) (m i) := by
  by_contra! hle
  have h0 : label (g i) (m i) = 0 := le_antisymm hle (label_nn _ _)
  have hprod : Measurement.familyProb label m g = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) h0
  linarith

lemma sensor_label_props {B h r : ℝ} (hB : ProfileBound B) (hd : 2 ≤ d) (hh : 5 ≤ h)
    (hr : 0 < r) (B₀ : Finset (Site d)) (J : ℕ)
    (hacc : (1 / (r / 16)) * (cellPrice d 0 / h) ≤ 1 / 16)
    {x : Position d n} (hx_sep : separated x) (hx_in : ∀ k, x k ∈ region h B₀)
    {g : Fin (sensorMatrix B₀ J hr).sensors → Fin 2}
    (hp : 0 < Measurement.familyProb label (((sensorMatrix B₀ J hr).field hB h n).value x) g) :
    let P := sensorMatrix B₀ J hr
    let M := P.field hB h n
    let u := fun b => number h b x / h ^ d
    (∀ s ∈ M.occupied (M.positive x), r - 17 / 8 * (r / 16) ≤ boxAvg J u s) ∧
    (∀ s ∈ zeros M.loc g, boxAvg J u s ≤ r - 7 / 8 * (r / 16)) ∧
    (∀ s ∉ zeros M.loc g, s ∈ M.occupied (M.positive x) ∧ r - 17 / 8 * (r / 16) ≤ boxAvg J u s) ∧
    (∀ s, boxAvg J u s ≤ 3 / 4 * r → s ∈ zeros M.loc g) ∧
    (∀ s, r - 15 / 8 * (r / 16) ≤ boxAvg J u s → s ∈ M.occupied (M.positive x)) ∧
    ((M.occupied (M.positive x)).card : ℝ) ≤ (2 / r) * ((n : ℝ) / h ^ d) := by
  let P := sensorMatrix B₀ J hr
  let M := P.field hB h n
  let u := fun b => number h b x / h ^ d
  have h0 : 0 < h := by linarith
  have hζ : 0 < r / 16 := by positivity
  have happrox (i : Fin P.sensors) :
      |M.value x i - (boxAvg J u (P.loc i) - (r - 2 * (r / 16))) / (r / 16)| ≤ 1 / 16 :=
    (sensor_readout_approx hB hd hh hr B₀ J hx_sep i).trans hacc
  have hpos_i (i : Fin P.sensors) (hi : i ∈ M.positive x) :
      r - 17 / 8 * (r / 16) ≤ boxAvg J u (P.loc i) := by
    have hmv : 0 < M.value x i := (Finset.mem_filter.mp hi).2
    have ha := (abs_le.mp (happrox i)).2
    have hdiv : -(1 / 16 : ℝ) < (boxAvg J u (P.loc i) - (r - 2 * (r / 16))) / (r / 16) := by
      linarith
    have hm := (lt_div_iff₀ hζ).mp hdiv
    linarith
  have h1 : ∀ s ∈ M.occupied (M.positive x), r - 17 / 8 * (r / 16) ≤ boxAvg J u s := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
    exact hpos_i i hi
  have h2 : ∀ s ∈ zeros M.loc g, boxAvg J u s ≤ r - 7 / 8 * (r / 16) := by
    intro s hs
    by_cases hmem : ∃ i, M.loc i = s
    · obtain ⟨i, rfl⟩ := hmem
      have hgi : g i = 0 := by
        have hne : g i ≠ 1 := fun h1 => hs ⟨i, rfl, h1⟩
        match hgv : g i with
        | 0 => rfl
        | 1 => exact (hne hgv).elim
      have hlp : 0 < label 0 (M.value x i) := by
        have := label_pos_of_familyProb hp i
        rwa [hgi] at this
      have hlt : M.value x i < 1 := by
        by_contra! hge
        have := label_hi hge
        linarith
      have ha := (abs_le.mp (happrox i)).1
      have hdiv : (boxAvg J u (P.loc i) - (r - 2 * (r / 16))) / (r / 16) < 17 / 16 := by
        linarith
      have hm := (div_lt_iff₀ hζ).mp hdiv
      change boxAvg J u (P.loc i) ≤ r - 7 / 8 * (r / 16)
      linarith
    · have hnot : s ∉ expandFin J B₀ := fun hm => hmem ((sensorMatrix_mem_loc B₀ J hr s).mpr hm)
      rw [boxAvg_zero_outside h0 hx_in hnot]
      linarith
  have h3 : ∀ s ∉ zeros M.loc g, s ∈ M.occupied (M.positive x) ∧
      r - 17 / 8 * (r / 16) ≤ boxAvg J u s := by
    intro s hs
    unfold zeros at hs
    simp only [Set.mem_ofPred_eq, not_not] at hs
    obtain ⟨i, rfl, hgi⟩ := hs
    have hlp : 0 < label 1 (M.value x i) := by
      have := label_pos_of_familyProb hp i
      rwa [hgi] at this
    have hgt : 0 < M.value x i := by
      by_contra! hle
      have := label_lo hle
      linarith
    have hi : i ∈ M.positive x := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩
    exact ⟨Finset.mem_image.mpr ⟨i, hi, rfl⟩, hpos_i i hi⟩
  have h4 : ∀ s, boxAvg J u s ≤ 3 / 4 * r → s ∈ zeros M.loc g := by
    intro s hs
    by_contra hnz
    have hge := (h3 s hnz).2
    linarith
  have h5 : ∀ s, r - 15 / 8 * (r / 16) ≤ boxAvg J u s → s ∈ M.occupied (M.positive x) := by
    intro s hs
    have hs_mem : s ∈ expandFin J B₀ := by
      by_contra hnot
      rw [boxAvg_zero_outside h0 hx_in hnot] at hs
      linarith
    obtain ⟨i, hi⟩ := (sensorMatrix_mem_loc B₀ J hr s).mpr hs_mem
    have hdiv : (1 / 8 : ℝ) ≤ (boxAvg J u (P.loc i) - (r - 2 * (r / 16))) / (r / 16) := by
      rw [le_div_iff₀ hζ, hi]
      linarith
    have ha := (abs_le.mp (happrox i)).1
    have hmv : 0 < M.value x i := by linarith
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmv⟩, hi⟩
  have h6 : ((M.occupied (M.positive x)).card : ℝ) ≤ (2 / r) * ((n : ℝ) / h ^ d) := by
    have hu0 : ∀ y, 0 ≤ u y := fun y => div_nonneg (Nat.cast_nonneg _) (by positivity)
    have hlow : (r / 2) * ((M.occupied (M.positive x)).card : ℝ) ≤
        ∑ s ∈ M.occupied (M.positive x), boxAvg J u s := by
      calc (r / 2) * ((M.occupied (M.positive x)).card : ℝ)
          = ∑ _s ∈ M.occupied (M.positive x), (r / 2) := by
            simp only [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ s ∈ M.occupied (M.positive x), boxAvg J u s :=
            Finset.sum_le_sum fun s hs => by linarith [h1 s hs]
    have hmid : ∑ s ∈ M.occupied (M.positive x), boxAvg J u s ≤
        ∑ y ∈ expandFin J (M.occupied (M.positive x)), u y := sum_boxAvg_le hu0 _
    have htop : ∑ y ∈ expandFin J (M.occupied (M.positive x)), u y ≤ (n : ℝ) / h ^ d := by
      have htot : ∑ y ∈ B₀, number h y x = (n : ℝ) := by
        have hs := sum_cells h0 B₀ x (fun _ => (1 : ℝ))
        rw [show selected (region h B₀) x = Finset.univ from
          Finset.eq_univ_of_forall fun k => mem_selected.mpr (hx_in k)] at hs
        simpa [number, occupants] using hs.symm
      have hsub : ∑ y ∈ expandFin J (M.occupied (M.positive x)), u y ≤ ∑ y ∈ B₀, u y := by
        calc ∑ y ∈ expandFin J (M.occupied (M.positive x)), u y
            ≤ ∑ y ∈ expandFin J (M.occupied (M.positive x)) ∪ B₀, u y :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun y _ _ => hu0 y
          _ = ∑ y ∈ B₀, u y := by
              symm
              refine Finset.sum_subset Finset.subset_union_right fun y _ hyB => ?_
              simp [u, number_zero_of_not_mem h0 hx_in hyB]
      refine hsub.trans_eq ?_
      simp only [u, ← Finset.sum_div, htot]
    have hle : (r / 2) * ((M.occupied (M.positive x)).card : ℝ) ≤ (n : ℝ) / h ^ d :=
      hlow.trans (hmid.trans htop)
    calc ((M.occupied (M.positive x)).card : ℝ)
        = (2 / r) * ((r / 2) * ((M.occupied (M.positive x)).card : ℝ)) := by field_simp [hr.ne']
      _ ≤ (2 / r) * ((n : ℝ) / h ^ d) := mul_le_mul_of_nonneg_left hle (by positivity)
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-! ## Pointwise payment functional and common-neighbor bridge -/

def zPay (g : Gas d) (α γ h r c : ℝ) (T : Finset (Site d)) (u : Site d → ℝ) (b : Site d) : ℝ :=
  c * Wide.pay r (u b) + (1 / 4 : ℝ) * ∑ a ∈ T, (h ^ d * linkFactor g α γ h (a - b)) * (u b - u a) ^ 2

lemma zPay_nonneg {g : Gas d} {α γ h r c : ℝ} (hα : 0 < α) (hg : 0 < γ) (hh : 0 < h)
    (hc : 0 ≤ c) {T : Finset (Site d)} {u : Site d → ℝ} (hu : ∀ y, 0 ≤ u y) (b : Site d) :
    0 ≤ zPay g α γ h r c T u b := by
  unfold zPay
  refine add_nonneg (mul_nonneg hc (Wide.pay_nn (hu b) r)) ?_
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ => ?_)
  exact mul_nonneg (mul_nonneg (by positivity) (factors g hα hg hh (a - b)).1) (sq_nonneg _)

lemma zPay_mono_set {g : Gas d} {α γ h r c : ℝ} (hα : 0 < α) (hg : 0 < γ) (hh : 0 < h)
    {T₁ T₂ : Finset (Site d)} (hsub : T₁ ⊆ T₂) (u : Site d → ℝ) (b : Site d) :
    zPay g α γ h r c T₁ u b ≤ zPay g α γ h r c T₂ u b := by
  unfold zPay
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ =>
    mul_nonneg (mul_nonneg (by positivity) (factors g hα hg hh (a - b)).1) (sq_nonneg _)

lemma zPay_sum_eq (g : Gas d) {α γ h r c : ℝ} (hh : 0 < h) (T : Finset (Site d))
    (x : Position d n) :
    h ^ d * ∑ b ∈ T, zPay g α γ h r c T (fun y => number h y x / h ^ d) b =
      (∑ b ∈ T, Wide.localCost (h ^ d) c r (number h b x)) +
      ∑ b ∈ T, ∑ a ∈ T, linkFactor g α γ h (a - b) / 4 * (number h b x - number h a x) ^ 2 := by
  have hhd : h ^ d ≠ 0 := (pow_pos hh d).ne'
  unfold zPay Wide.localCost
  rw [Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun b _ => by ring
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← sub_div, div_pow]
    field_simp [hhd]

lemma zPay_box_avg {g : Gas d} {α γ h δ r c b_cn : ℝ} {J : ℕ} {T : Finset (Site d)}
    {u : Site d → ℝ} {b : Site d}
    (hα : 0 < α) (hg : 0 < γ) (hh : 0 < h) (hc : 0 ≤ c) (hb : 0 ≤ b_cn)
    (hu : ∀ y, 0 ≤ u y)
    (hpatch : ∀ x x' : Site d, Near J x x' →
      ∃ (K : Finset (Site d)) (lam : ℝ), 0 ≤ lam ∧ b_cn ≤ lam * K.card ∧
        K ⊆ cube x (D0 δ) ∧ K ⊆ cube x' (D0 δ) ∧
        ∀ w ∈ K, lam ≤ h ^ d * linkFactor g α γ h (w - x) ∧
          lam ≤ h ^ d * linkFactor g α γ h (w - x'))
    (hbT : cube b (D0 δ) ⊆ T) :
    b_cn * (u b - boxAvg J u b) ^ 2 ≤
      8 * (zPay g α γ h r c T u b + boxAvg J (zPay g α γ h r c T u) b) := by
  rw [mul_add]
  refine box_avg_sq hb fun y hy => ?_
  obtain ⟨K, lam, hlam, hcard, hKb, _, hval⟩ := hpatch b y (mem_cube.mp hy)
  refine common_neighbor_sq (T := T) (K := K)
    (a := fun p q => h ^ d * linkFactor g α γ h (q - p)) (u := u)
    (z := zPay g α γ h r c T u) (hKb.trans hbT) hlam
    (fun p q => mul_nonneg (by positivity) (factors g hα hg hh (q - p)).1)
    ?_ ?_ (fun w hw => (hval w hw).1) (fun w hw => (hval w hw).2) hcard
  · exact le_add_of_nonneg_left (mul_nonneg hc (Wide.pay_nn (hu b) r))
  · exact le_add_of_nonneg_left (mul_nonneg hc (Wide.pay_nn (hu y) r))

/-! ## Pointwise deep-wall double counting and layer charges -/

def bDeep (d : ℕ) (r c b_cn t_q : ℝ) : ℝ :=
  (cMid r c b_cn / 2) * (t_q / 171) ^ d

lemma bDeep_pos (d : ℕ) {r c b_cn t_q : ℝ}
    (hr : 0 < r) (hc : 0 < c) (hb : 0 < b_cn) (htq : 0 < t_q) :
    0 < bDeep d r c b_cn t_q := by
  unfold bDeep
  have := cMid_pos hr hc hb
  positivity

lemma deep_wall_charge {g : Gas d} {I : Type*} {loc : I → Site d} {lbl : I → Fin 2}
    {α γ h δ r c b_cn t_q : ℝ} {J q m N : ℕ}
    {U Inside T_full T_pay : Finset (Site d)} {u : Site d → ℝ}
    (hα : 0 < α) (hg : 0 < γ) (hh : 0 < h) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hr : 0 < r) (hc : 0 < c) (hb : 0 < b_cn) (htq : 0 < t_q)
    (hm : 1 ≤ m) (hqJ : q ≤ J) (hJD0 : J ≤ D0 δ) (htq_card : t_q ≤ (2 * (q : ℝ) + 1) * δ)
    (hu0 : ∀ y, 0 ≤ u y)
    (hlip1 : ∀ x y, Near 1 x y → |boxAvg J u x - boxAvg J u y| ≤ r / 4)
    (hlipq : ∀ x y, Near q x y → |boxAvg J u x - boxAvg J u y| ≤ (r / 16) / 4)
    (hU_hi : ∀ s ∈ U, r - 17 / 8 * (r / 16) ≤ boxAvg J u s)
    (hzero_le : ∀ s ∈ zeros loc lbl, boxAvg J u s ≤ r - 7 / 8 * (r / 16))
    (hlow_zero : ∀ s, boxAvg J u s ≤ 3 / 4 * r → s ∈ zeros loc lbl)
    (hIns : ∀ s, s ∈ Inside ↔ s ∉ visible (wall loc ((3 * m + 7) * D0 δ) lbl) N)
    (hDeep_sub : deepPay (D0 δ) m Inside T_full ⊆ T_pay)
    (hT_hull : ∀ s ∈ U, ∀ w, Near (2 * ((3 * m + 7) * D0 δ) + 1) s w → cube w (3 * D0 δ) ⊆ T_full)
    (hpatch : ∀ x x' : Site d, Near J x x' →
      ∃ (K : Finset (Site d)) (lam : ℝ), 0 ≤ lam ∧ b_cn ≤ lam * K.card ∧
        K ⊆ cube x (D0 δ) ∧ K ⊆ cube x' (D0 δ) ∧
        ∀ w ∈ K, lam ≤ h ^ d * linkFactor g α γ h (w - x) ∧
          lam ≤ h ^ d * linkFactor g α γ h (w - x')) :
    (bDeep d r c b_cn t_q / (m : ℝ) ^ d) *
        ((active (wall loc ((3 * m + 7) * D0 δ) lbl) U ((3 * m + 7) * D0 δ) N).card : ℝ) ≤
      ∑ y ∈ deepPay (D0 δ) m Inside T_full, zPay g α γ h r c T_pay u y := by
  classical
  set R := (3 * m + 7) * D0 δ
  set S_act := active (wall loc R lbl) U R N
  set z := zPay g α γ h r c T_pay u
  set F := fun y => z y + boxAvg J z y
  have hznn : ∀ y, 0 ≤ z y := fun y => zPay_nonneg hα hg hh hc.le hu0 y
  have hFnn : ∀ y, 0 ≤ F y := fun y => add_nonneg (hznn y) (boxAvg_nonneg hznn y)
  have hcenter : ∀ s ∈ S_act, ∃ w ∈ zeros loc lbl, w ∈ visible (wall loc R lbl) N ∧
      Near (2 * R + 1) s w ∧ r / 4 ≤ boxAvg J u w ∧ boxAvg J u w ≤ r - 7 / 8 * (r / 16) := by
    intro s hs
    obtain ⟨hsU, hs_exp⟩ := Finset.mem_filter.mp hs
    exact intermediate_center hr hlip1 hzero_le hlow_zero (hU_hi s hsU) hs_exp
  choose w hw using fun s : ↥S_act => hcenter s.val s.property
  have hcube_deep (s : ↥S_act) : cube (w s) q ⊆ deepMid (D0 δ) m Inside T_full := by
    have hsub1 : cube (w s) q ⊆ cube (w s) (3 * D0 δ) :=
      fun y hy => mem_cube.mpr ((mem_cube.mp hy).mono (by omega))
    have hT := hT_hull s.val (Finset.mem_filter.mp s.property).1 (w s) (hw s).2.2.1
    exact hsub1.trans (zero_cube_sub_deepMid hIns (hw s).1 (hw s).2.1 hT)
  have hF_lower (s : ↥S_act) {y : Site d} (hy : y ∈ cube (w s) q) : cMid r c b_cn ≤ F y := by
    have hwy : Near q (w s) y := mem_cube.mp hy
    have hlip := abs_le.mp (hlipq (w s) y hwy)
    have hm1 : r / 8 ≤ boxAvg J u y := by linarith [(hw s).2.2.2.1, hlip.1]
    have hm2 : boxAvg J u y ≤ r - 5 / 8 * (r / 16) := by linarith [(hw s).2.2.2.2, hlip.2]
    have hT3 := hT_hull s.val (Finset.mem_filter.mp s.property).1 (w s) (hw s).2.2.1
    have hy_mid : y ∈ deepMid (D0 δ) m Inside T_full := hcube_deep s hy
    have hy_pay : y ∈ deepPay (D0 δ) m Inside T_full := deepMid_sub_deepPay _ _ _ _ hy_mid
    have hy_cubeT : cube y (D0 δ) ⊆ T_full := fun v hv =>
      hT3 (mem_cube.mpr ((hwy.trans (mem_cube.mp hv)).mono (by omega)))
    have hy_cube_pay : cube y (D0 δ) ⊆ deepPay (D0 δ) m Inside T_full :=
      deepMid_cube_sub_deepPay le_rfl hy_mid hy_cubeT
    have hcn := zPay_box_avg (r := r) hα hg hh hc.le hb.le hu0 hpatch (hy_cube_pay.trans hDeep_sub)
    have hpay : c * Wide.pay r (u y) ≤ z y :=
      le_add_of_nonneg_right (mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ =>
        mul_nonneg (mul_nonneg (by positivity) (factors g hα hg hh (a - y)).1) (sq_nonneg _)))
    exact mid_avg_lower hr hc hb hm1 hm2 (hznn y) (boxAvg_nonneg hznn y) hpay hcn
  have hlower : (S_act.card : ℝ) * ((2 * (q : ℝ) + 1) ^ d * cMid r c b_cn) ≤
      ∑ s : ↥S_act, ∑ y ∈ cube (w s) q, F y := by
    calc (S_act.card : ℝ) * ((2 * (q : ℝ) + 1) ^ d * cMid r c b_cn)
        = ∑ _s : ↥S_act, ((cube (w _s) q).card : ℝ) * cMid r c b_cn := by
          simp [card_cube]
      _ ≤ ∑ s : ↥S_act, ∑ y ∈ cube (w s) q, F y := by
          refine Finset.sum_le_sum fun s _ => ?_
          calc ((cube (w s) q).card : ℝ) * cMid r c b_cn
              = ∑ _y ∈ cube (w s) q, cMid r c b_cn := by simp
            _ ≤ ∑ y ∈ cube (w s) q, F y := Finset.sum_le_sum fun y hy => hF_lower s hy
  set K_mult := 2 * R + 1 + q
  set M_set : Finset (Site d) := Finset.univ.biUnion fun s : ↥S_act => cube (w s) q
  have hM_sub_mid : M_set ⊆ deepMid (D0 δ) m Inside T_full := by
    intro y hy
    obtain ⟨s, _, hys⟩ := Finset.mem_biUnion.mp hy
    exact hcube_deep s hys
  have hM_expand_pay : expandFin J M_set ⊆ deepPay (D0 δ) m Inside T_full := by
    intro v hv
    obtain ⟨y, hyM, hyv⟩ := mem_expandFin.mp hv
    obtain ⟨s, _, hys⟩ := Finset.mem_biUnion.mp hyM
    have hT3 := hT_hull s.val (Finset.mem_filter.mp s.property).1 (w s) (hw s).2.2.1
    have hwy : Near q (w s) y := mem_cube.mp hys
    have hyT : cube y J ⊆ T_full := fun z hz =>
      hT3 (mem_cube.mpr ((hwy.trans (mem_cube.mp hz)).mono (by omega)))
    exact deepMid_cube_sub_deepPay hJD0 (hcube_deep s hys) hyT (mem_cube.mpr hyv)
  have hupper : ∑ s : ↥S_act, ∑ y ∈ cube (w s) q, F y ≤
      ((2 * (K_mult : ℝ) + 1) ^ d) * ∑ y ∈ M_set, F y := by
    have h1 : ∑ s : ↥S_act, ∑ y ∈ cube (w s) q, F y =
        ∑ s : ↥S_act, ∑ y ∈ M_set, if y ∈ cube (w s) q then F y else 0 := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext y
      simp only [Finset.mem_filter]
      exact ⟨fun hy => ⟨Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, hy⟩, hy⟩, And.right⟩
    rw [h1, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hFnn y)
    have hcard : (Finset.univ.filter fun s : ↥S_act => y ∈ cube (w s) q).card ≤
        (cube y K_mult).card := by
      refine Finset.card_le_card_of_injOn (fun s => s.val) ?_ ?_
      · intro s hs
        have hwy : Near q (w s) y := mem_cube.mp (Finset.mem_filter.mp hs).2
        have hsw : Near (2 * R + 1) s.val (w s) := (hw s).2.2.1
        exact mem_cube.mpr (hsw.trans hwy).symm
      · intro _ _ _ _ h; exact Subtype.ext h
    have := (Nat.cast_le (α := ℝ)).mpr hcard
    simpa [card_cube] using this
  have hsumF : ∑ y ∈ M_set, F y ≤ 2 * ∑ y ∈ deepPay (D0 δ) m Inside T_full, z y := by
    have hsplit : ∑ y ∈ M_set, F y = (∑ y ∈ M_set, z y) + ∑ y ∈ M_set, boxAvg J z y :=
      Finset.sum_add_distrib
    rw [hsplit]
    have h1 : ∑ y ∈ M_set, z y ≤ ∑ y ∈ deepPay (D0 δ) m Inside T_full, z y :=
      Finset.sum_le_sum_of_subset_of_nonneg (hM_sub_mid.trans (deepMid_sub_deepPay _ _ _ _))
        fun y _ _ => hznn y
    have h2 : ∑ y ∈ M_set, boxAvg J z y ≤ ∑ y ∈ deepPay (D0 δ) m Inside T_full, z y :=
      sum_boxAvg_le_of_sub hznn hM_expand_pay
    linarith
  have hD0_le : (D0 δ : ℝ) ≤ 4 / δ := D0_le hδ hδ1
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h1_le : (1 : ℝ) ≤ (m : ℝ) / δ := (le_div_iff₀ hδ).mpr (by nlinarith)
  have hR_le : (R : ℝ) ≤ 40 * (m : ℝ) / δ := by
    have h1 : (R : ℝ) = (3 * (m : ℝ) + 7) * (D0 δ : ℝ) := by
      unfold R; push_cast; ring
    rw [h1]
    have h2 : 3 * (m : ℝ) + 7 ≤ 10 * (m : ℝ) := by linarith
    have h3 : (3 * (m : ℝ) + 7) * (D0 δ : ℝ) ≤ (10 * (m : ℝ)) * (4 / δ) :=
      mul_le_mul h2 hD0_le (Nat.cast_nonneg _) (by positivity)
    linarith [show (10 * (m : ℝ)) * (4 / δ) = 40 * (m : ℝ) / δ by ring]
  have hq_le : (q : ℝ) ≤ 4 * (m : ℝ) / δ := by
    have hqD : (q : ℝ) ≤ (D0 δ : ℝ) := by exact_mod_cast hqJ.trans hJD0
    have h4 : 4 / δ ≤ 4 * (m : ℝ) / δ :=
      div_le_div_of_nonneg_right (by linarith) hδ.le
    exact hqD.trans (hD0_le.trans h4)
  have hK_le : 2 * (K_mult : ℝ) + 1 ≤ 171 * (m : ℝ) / δ := by
    have h1 : 2 * (K_mult : ℝ) + 1 = 4 * (R : ℝ) + 2 * (q : ℝ) + 3 := by
      unfold K_mult; push_cast; ring
    have h2 : 4 * (40 * (m : ℝ) / δ) + 2 * (4 * (m : ℝ) / δ) + 3 * ((m : ℝ) / δ) =
        171 * (m : ℝ) / δ := by ring
    linarith
  have hratio : (t_q / (171 * (m : ℝ))) ^ d * (2 * (K_mult : ℝ) + 1) ^ d ≤
      (2 * (q : ℝ) + 1) ^ d := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ d
    have h1 : t_q / (171 * (m : ℝ)) * (2 * (K_mult : ℝ) + 1) ≤
        t_q / (171 * (m : ℝ)) * (171 * (m : ℝ) / δ) :=
      mul_le_mul_of_nonneg_left hK_le (by positivity)
    have h2 : t_q / (171 * (m : ℝ)) * (171 * (m : ℝ) / δ) = t_q / δ := by
      field_simp [hδ.ne', (show (m : ℝ) ≠ 0 by linarith)]
    exact h1.trans (h2.le.trans ((div_le_iff₀ hδ).mpr htq_card))
  have hchain : (S_act.card : ℝ) * ((2 * (q : ℝ) + 1) ^ d * cMid r c b_cn) ≤
      ((2 * (K_mult : ℝ) + 1) ^ d) * (2 * ∑ y ∈ deepPay (D0 δ) m Inside T_full, z y) :=
    hlower.trans (hupper.trans (mul_le_mul_of_nonneg_left hsumF (by positivity)))
  have hK_pos : (0 : ℝ) < (2 * (K_mult : ℝ) + 1) ^ d := by positivity
  have hcm := cMid_pos hr hc hb
  have hstep : (S_act.card : ℝ) * ((t_q / (171 * (m : ℝ))) ^ d * (2 * (K_mult : ℝ) + 1) ^ d *
      cMid r c b_cn) ≤
      (2 * (K_mult : ℝ) + 1) ^ d * (2 * ∑ y ∈ deepPay (D0 δ) m Inside T_full, z y) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hratio hcm.le) (Nat.cast_nonneg _)).trans
      hchain
  have hcancel : (S_act.card : ℝ) * ((t_q / (171 * (m : ℝ))) ^ d * cMid r c b_cn) ≤
      2 * ∑ y ∈ deepPay (D0 δ) m Inside T_full, z y := by
    refine le_of_mul_le_mul_left ?_ hK_pos
    linarith [show (2 * (K_mult : ℝ) + 1) ^ d * ((S_act.card : ℝ) *
        ((t_q / (171 * (m : ℝ))) ^ d * cMid r c b_cn)) =
        (S_act.card : ℝ) * ((t_q / (171 * (m : ℝ))) ^ d *
          (2 * (K_mult : ℝ) + 1) ^ d * cMid r c b_cn) by ring]
  have hdiv : (t_q / (171 * (m : ℝ))) ^ d = (t_q / 171) ^ d / (m : ℝ) ^ d := by
    rw [show t_q / (171 * (m : ℝ)) = (t_q / 171) / (m : ℝ) by ring, div_pow]
  rw [hdiv] at hcancel
  unfold bDeep
  have halg : (cMid r c b_cn / 2 * (t_q / 171) ^ d / (m : ℝ) ^ d) * (S_act.card : ℝ) =
      ((S_act.card : ℝ) * ((t_q / 171) ^ d / (m : ℝ) ^ d * cMid r c b_cn)) / 2 := by ring
  rw [halg]
  linarith

/-! ## Pointwise shell, absorption, particle, and variance bounds -/

def aShell (r c b_cn Cap : ℝ) : ℝ := 1 / (2 * cHigh r c b_cn Cap)

lemma aShell_pos {r c b_cn Cap : ℝ} (hr : 0 < r) (hc : 0 < c) (hb : 0 < b_cn) (hCap : 0 ≤ Cap) :
    0 < aShell r c b_cn Cap := by
  unfold aShell
  have := cHigh_pos hr hc hb hCap
  positivity

lemma pointwise_shell_charge {g : Gas d} {I : Type*} {loc : I → Site d} {lbl : I → Fin 2}
    {α γ h δ r c b_cn Cap : ℝ} {J m i l N : ℕ}
    {Inside T_full : Finset (Site d)} {u : Site d → ℝ}
    (hα : 0 < α) (hg : 0 < γ) (hh : 0 < h) (hr : 0 < r) (hc : 0 < c) (hb_cn : 0 < b_cn)
    (hCap : 0 ≤ Cap) (hJD0 : J ≤ D0 δ) (hl : l < i) (hi : i < m)
    (hu0 : ∀ y, 0 ≤ u y) (huC : ∀ y, u y ≤ Cap)
    (hnotzero_hi : ∀ s ∉ zeros loc lbl, r - 17 / 8 * (r / 16) ≤ boxAvg J u s)
    (hIns : ∀ s, s ∈ Inside ↔ s ∉ visible (wall loc ((3 * m + 7) * D0 δ) lbl) N)
    (hT : band (D0 δ) (3 * m + 2) Inside ⊆ T_full)
    (hpatch : ∀ x x' : Site d, Near J x x' →
      ∃ (K : Finset (Site d)) (lam : ℝ), 0 ≤ lam ∧ b_cn ≤ lam * K.card ∧
        K ⊆ cube x (D0 δ) ∧ K ⊆ cube x' (D0 δ) ∧
        ∀ w ∈ K, lam ≤ h ^ d * linkFactor g α γ h (w - x) ∧
          lam ≤ h ^ d * linkFactor g α γ h (w - x')) :
    aShell r c b_cn Cap * ∑ b ∈ expLayer (D0 δ) m l Inside, (u b - r) ^ 2 ≤
      ∑ y ∈ stripLayer (D0 δ) m l Inside,
        zPay g α γ h r c (dropLayer (D0 δ) m i Inside T_full) u y := by
  set Drop := dropLayer (D0 δ) m i Inside T_full
  set z := zPay g α γ h r c Drop u
  have hznn : ∀ y, 0 ≤ z y := fun y => zPay_nonneg hα hg hh hc.le hu0 y
  have hlm : l < m := hl.trans hi
  have hexp_sub : expandFin J (expLayer (D0 δ) m l Inside) ⊆ stripLayer (D0 δ) m l Inside :=
    expLayer_expand_sub_stripLayer hlm hJD0
  have hpt : ∀ b ∈ expLayer (D0 δ) m l Inside,
      (u b - r) ^ 2 ≤ cHigh r c b_cn Cap * (z b + boxAvg J z b) := by
    intro b hb
    have hb_band : b ∈ band (D0 δ) (3 * m + 2) Inside :=
      band_mono (D0 δ) (by omega) Inside (Finset.mem_sdiff.mp hb).1
    have hb_notIns : b ∉ Inside := fun hI =>
      (Finset.mem_sdiff.mp hb).2 (by
        rw [← band_zero (D0 δ) Inside] at hI
        exact band_mono (D0 δ) (by omega) Inside hI)
    have hb_nz : b ∉ zeros loc lbl := (band_not_zero hIns hb_band hb_notIns).2
    have hb_strip : b ∈ stripLayer (D0 δ) m l Inside := expLayer_sub_stripLayer _ _ _ _ hb
    have hb_cube : cube b (D0 δ) ⊆ Drop := stripLayer_cube_sub_dropLayer hl hi hT hb_strip
    have hcn := zPay_box_avg (r := r) hα hg hh hc.le hb_cn.le hu0 hpatch hb_cube
    have hpay : c * Wide.pay r (u b) ≤ z b :=
      le_add_of_nonneg_right (mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ =>
        mul_nonneg (mul_nonneg (by positivity) (factors g hα hg hh (a - b)).1) (sq_nonneg _)))
    exact high_avg_dev hr hc hb_cn hCap (hu0 b) (huC b) (hnotzero_hi b hb_nz)
      (hznn b) (boxAvg_nonneg hznn b) hpay hcn
  have hsum : ∑ b ∈ expLayer (D0 δ) m l Inside, (u b - r) ^ 2 ≤
      cHigh r c b_cn Cap * (2 * ∑ y ∈ stripLayer (D0 δ) m l Inside, z y) := by
    calc ∑ b ∈ expLayer (D0 δ) m l Inside, (u b - r) ^ 2
        ≤ ∑ b ∈ expLayer (D0 δ) m l Inside, cHigh r c b_cn Cap * (z b + boxAvg J z b) :=
          Finset.sum_le_sum hpt
      _ = cHigh r c b_cn Cap * ((∑ b ∈ expLayer (D0 δ) m l Inside, z b) +
            ∑ b ∈ expLayer (D0 δ) m l Inside, boxAvg J z b) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ cHigh r c b_cn Cap * (2 * ∑ y ∈ stripLayer (D0 δ) m l Inside, z y) := by
          refine mul_le_mul_of_nonneg_left ?_ (cHigh_pos hr hc hb_cn hCap).le
          have h1 : ∑ b ∈ expLayer (D0 δ) m l Inside, z b ≤
              ∑ y ∈ stripLayer (D0 δ) m l Inside, z y :=
            Finset.sum_le_sum_of_subset_of_nonneg (expLayer_sub_stripLayer _ _ _ _) fun y _ _ => hznn y
          have h2 : ∑ b ∈ expLayer (D0 δ) m l Inside, boxAvg J z b ≤
              ∑ y ∈ stripLayer (D0 δ) m l Inside, z y :=
            sum_boxAvg_le_of_sub hznn hexp_sub
          linarith
  have hcH := cHigh_pos hr hc hb_cn hCap
  unfold aShell
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity : 0 < 2 * cHigh r c b_cn Cap)]
  linarith

def cDrop (r c b_cn Cap : ℝ) : ℝ :=
  1 / (c * min 1 (r / 2)) + 2 * (Cap / cMid r c b_cn) + 2 * (8 * Cap / (b_cn * (r / 4) ^ 2))

lemma cDrop_pos {r c b_cn Cap : ℝ} (hr : 0 < r) (hc : 0 < c) (hb : 0 < b_cn) (hCap : 0 < Cap) :
    0 < cDrop r c b_cn Cap := by
  unfold cDrop
  have h1 : 0 < c * min 1 (r / 2) := mul_pos hc (lt_min one_pos (by positivity))
  have h2 := cMid_pos hr hc hb
  positivity

lemma pointwise_drop_particles {g : Gas d} {I : Type*} {loc : I → Site d} {lbl : I → Fin 2}
    {α γ h δ r c b_cn Cap : ℝ} {J m i N : ℕ}
    {U B₀ Inside T_full T_pay : Finset (Site d)} {u : Site d → ℝ}
    (hα : 0 < α) (hg : 0 < γ) (hh : 0 < h) (hr : 0 < r) (hc : 0 < c) (hb_cn : 0 < b_cn)
    (hCap : 0 < Cap) (hJD0 : J ≤ D0 δ) (_hi : i < m)
    (hu0 : ∀ y, 0 ≤ u y) (huC : ∀ y, u y ≤ Cap)
    (hu_supp : ∀ y, y ∉ B₀ → u y = 0)
    (hnotzero_U : ∀ s ∉ zeros loc lbl, s ∈ U)
    (hhi_U : ∀ s, r - 15 / 8 * (r / 16) ≤ boxAvg J u s → s ∈ U)
    (hIns : ∀ s, s ∈ Inside ↔ s ∉ visible (wall loc ((3 * m + 7) * D0 δ) lbl) N)
    (hDrop_sub : dropLayer (D0 δ) m i Inside T_full ⊆ T_pay)
    (hB₀_hull : ∀ b ∈ B₀, cube b (2 * D0 δ) ⊆ T_full)
    (hpatch : ∀ x x' : Site d, Near J x x' →
      ∃ (K : Finset (Site d)) (lam : ℝ), 0 ≤ lam ∧ b_cn ≤ lam * K.card ∧
        K ⊆ cube x (D0 δ) ∧ K ⊆ cube x' (D0 δ) ∧
        ∀ w ∈ K, lam ≤ h ^ d * linkFactor g α γ h (w - x) ∧
          lam ≤ h ^ d * linkFactor g α γ h (w - x')) :
    ∑ b ∈ dropLayer (D0 δ) m i Inside T_full, u b ≤
      cDrop r c b_cn Cap * ∑ y ∈ T_pay, zPay g α γ h r c T_pay u y +
      Cap * ((active (wall loc ((3 * m + 7) * D0 δ) lbl) U ((3 * m + 7) * D0 δ) N).card : ℝ) := by
  classical
  set R := (3 * m + 7) * D0 δ
  set Drop := dropLayer (D0 δ) m i Inside T_full
  set S_act := active (wall loc R lbl) U R N
  set z := zPay g α γ h r c T_pay u
  have hznn : ∀ y, 0 ≤ z y := fun y => zPay_nonneg hα hg hh hc.le hu0 y
  have hpay_ge (b : Site d) : c * Wide.pay r (u b) ≤ z b :=
    le_add_of_nonneg_right (mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ =>
      mul_nonneg (mul_nonneg (by positivity) (factors g hα hg hh (a - b)).1) (sq_nonneg _)))
  set A1 := Drop.filter fun b => u b ≤ r / 2
  set A2 := (Drop.filter fun b => r / 2 < u b).filter fun b => b ∈ S_act
  set A3 := ((Drop.filter fun b => r / 2 < u b).filter fun b => b ∉ S_act).filter
    fun b => r / 4 ≤ boxAvg J u b
  set A4 := ((Drop.filter fun b => r / 2 < u b).filter fun b => b ∉ S_act).filter
    fun b => boxAvg J u b < r / 4
  have hcover : ∀ b ∈ Drop, u b ≤
      (if b ∈ A1 then u b else 0) + (if b ∈ A2 then u b else 0) +
      (if b ∈ A3 then u b else 0) + (if b ∈ A4 then u b else 0) := by
    intro b hb
    by_cases h1 : u b ≤ r / 2
    · have hm : b ∈ A1 := Finset.mem_filter.mpr ⟨hb, h1⟩
      rw [ite_eq_left hm]
      have : ∀ (P : Prop) [Decidable P], 0 ≤ if P then u b else 0 := fun P _ => by
        split_ifs <;> [exact hu0 b; exact le_rfl]
      linarith [this (b ∈ A2), this (b ∈ A3), this (b ∈ A4)]
    · push Not at h1
      by_cases h2 : b ∈ S_act
      · have hm : b ∈ A2 := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hb, h1⟩, h2⟩
        rw [ite_eq_left hm]
        have : ∀ (P : Prop) [Decidable P], 0 ≤ if P then u b else 0 := fun P _ => by
          split_ifs <;> [exact hu0 b; exact le_rfl]
        linarith [this (b ∈ A1), this (b ∈ A3), this (b ∈ A4)]
      · by_cases h3 : r / 4 ≤ boxAvg J u b
        · have hm : b ∈ A3 := Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hb, h1⟩, h2⟩, h3⟩
          rw [ite_eq_left hm]
          have : ∀ (P : Prop) [Decidable P], 0 ≤ if P then u b else 0 := fun P _ => by
            split_ifs <;> [exact hu0 b; exact le_rfl]
          linarith [this (b ∈ A1), this (b ∈ A2), this (b ∈ A4)]
        · push Not at h3
          have hm : b ∈ A4 := Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hb, h1⟩, h2⟩, h3⟩
          rw [ite_eq_left hm]
          have : ∀ (P : Prop) [Decidable P], 0 ≤ if P then u b else 0 := fun P _ => by
            split_ifs <;> [exact hu0 b; exact le_rfl]
          linarith [this (b ∈ A1), this (b ∈ A2), this (b ∈ A3)]
  have hsum_split : ∑ b ∈ Drop, u b ≤
      (∑ b ∈ A1, u b) + (∑ b ∈ A2, u b) + (∑ b ∈ A3, u b) + (∑ b ∈ A4, u b) := by
    have hle := Finset.sum_le_sum hcover
    simp only [Finset.sum_add_distrib, ← Finset.sum_filter] at hle
    have hf (S : Finset (Site d)) (hS : S ⊆ Drop) : Drop.filter (fun b => b ∈ S) = S := by
      ext b; simp only [Finset.mem_filter]; exact ⟨And.right, fun hb => ⟨hS hb, hb⟩⟩
    have hA1 : A1 ⊆ Drop := Finset.filter_subset _ _
    have hA2 : A2 ⊆ Drop := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hA3 : A3 ⊆ Drop :=
      (Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
    have hA4 : A4 ⊆ Drop :=
      (Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
    rwa [hf A1 hA1, hf A2 hA2, hf A3 hA3, hf A4 hA4] at hle
  -- Bound A1
  have hB1 : ∑ b ∈ A1, u b ≤ (1 / (c * min 1 (r / 2))) * ∑ y ∈ T_pay, z y := by
    have hk : 0 < c * min 1 (r / 2) := mul_pos hc (lt_min one_pos (by positivity))
    calc ∑ b ∈ A1, u b
        ≤ ∑ b ∈ A1, (1 / (c * min 1 (r / 2))) * z b := by
          refine Finset.sum_le_sum fun b hb => ?_
          rw [one_div_mul_eq_div, le_div_iff₀ hk]
          have h1 := pay_low_density hr (hu0 b) (Finset.mem_filter.mp hb).2
          have h2 := mul_le_mul_of_nonneg_left h1 hc.le
          linarith [hpay_ge b]
      _ = (1 / (c * min 1 (r / 2))) * ∑ b ∈ A1, z b := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / (c * min 1 (r / 2))) * ∑ y ∈ T_pay, z y :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg
              ((Finset.filter_subset _ _).trans hDrop_sub) fun y _ _ => hznn y)
            (by positivity)
  -- Bound A2
  have hB2 : ∑ b ∈ A2, u b ≤ Cap * (S_act.card : ℝ) := by
    calc ∑ b ∈ A2, u b ≤ ∑ _b ∈ A2, Cap := Finset.sum_le_sum fun b _ => huC b
      _ = (A2.card : ℝ) * Cap := by simp
      _ ≤ (S_act.card : ℝ) * Cap := by
          refine mul_le_mul_of_nonneg_right ?_ hCap.le
          exact_mod_cast Finset.card_le_card fun b hb => (Finset.mem_filter.mp hb).2
      _ = Cap * (S_act.card : ℝ) := mul_comm _ _
  -- Helper for A3 and A4: if b ∈ Drop, r/2 < u b, b ∉ S_act, then b ∈ deepMid ∩ B₀ and boxAvg < r - 15/8*(r/16)
  have hdeep_props {b : Site d} (hbD : b ∈ Drop) (hbu : r / 2 < u b) (hbna : b ∉ S_act) :
      b ∈ deepMid (D0 δ) m Inside T_full ∧ b ∈ B₀ ∧
      boxAvg J u b < r - 15 / 8 * (r / 16) ∧
      cube b (D0 δ) ⊆ deepPay (D0 δ) m Inside T_full := by
    have hbT : b ∈ T_full := (Finset.mem_sdiff.mp hbD).1
    have hb_notKeep : b ∉ keepLayer (D0 δ) m i Inside := (Finset.mem_sdiff.mp hbD).2
    have hb_notIns : b ∉ Inside := fun hI =>
      hb_notKeep (by
        rw [← band_zero (D0 δ) Inside] at hI
        exact band_mono (D0 δ) (by omega) Inside hI)
    have hb_vis : b ∈ visible (wall loc R lbl) N := by
      by_contra hn; exact hb_notIns ((hIns b).mpr hn)
    have hb_mid : b ∈ deepMid (D0 δ) m Inside T_full := by
      refine Finset.mem_sdiff.mpr ⟨hbT, fun hband => hbna ?_⟩
      have hnz := (band_not_zero hIns hband hb_notIns).2
      exact Finset.mem_filter.mpr ⟨hnotzero_U b hnz, ⟨b, hb_vis, Near.refl _ b⟩⟩
    have hbB₀ : b ∈ B₀ := by
      by_contra hn
      have := hu_supp b hn
      linarith
    have hb_avg : boxAvg J u b < r - 15 / 8 * (r / 16) := by
      by_contra! hge
      exact hbna (Finset.mem_filter.mpr ⟨hhi_U b hge, ⟨b, hb_vis, Near.refl _ b⟩⟩)
    have hb_cT : cube b (D0 δ) ⊆ T_full := fun w hw =>
      hB₀_hull b hbB₀ (mem_cube.mpr ((mem_cube.mp hw).mono (by omega)))
    have hb_cpay : cube b (D0 δ) ⊆ deepPay (D0 δ) m Inside T_full :=
      deepMid_cube_sub_deepPay le_rfl hb_mid hb_cT
    exact ⟨hb_mid, hbB₀, hb_avg, hb_cpay⟩
  -- Bound A3
  have hB3 : ∑ b ∈ A3, u b ≤ 2 * (Cap / cMid r c b_cn) * ∑ y ∈ T_pay, z y := by
    have hcm := cMid_pos hr hc hb_cn
    have hpt : ∀ b ∈ A3, u b ≤ (Cap / cMid r c b_cn) * (z b + boxAvg J z b) := by
      intro b hb
      obtain ⟨hb1, hbm1⟩ := Finset.mem_filter.mp hb
      obtain ⟨hb2, hbna⟩ := Finset.mem_filter.mp hb1
      obtain ⟨hbD, hbu⟩ := Finset.mem_filter.mp hb2
      obtain ⟨_, _, hbm2, hb_cpay⟩ := hdeep_props hbD hbu hbna
      have hcn := zPay_box_avg (r := r) hα hg hh hc.le hb_cn.le hu0 hpatch
        (hb_cpay.trans (deepPay_sub_dropLayer.trans hDrop_sub))
      have hm := mid_avg_lower (m := boxAvg J u b) hr hc hb_cn (by linarith) (by linarith)
        (hznn b) (boxAvg_nonneg hznn b) (hpay_ge b) hcn
      calc u b ≤ Cap := huC b
        _ = (Cap / cMid r c b_cn) * cMid r c b_cn := by field_simp [hcm.ne']
        _ ≤ (Cap / cMid r c b_cn) * (z b + boxAvg J z b) :=
            mul_le_mul_of_nonneg_left hm (by positivity)
    have hexp : expandFin J A3 ⊆ T_pay := by
      intro y hy
      obtain ⟨b, hb, hby⟩ := mem_expandFin.mp hy
      obtain ⟨hb1, _⟩ := Finset.mem_filter.mp hb
      obtain ⟨hb2, hbna⟩ := Finset.mem_filter.mp hb1
      obtain ⟨hbD, hbu⟩ := Finset.mem_filter.mp hb2
      obtain ⟨_, _, _, hb_cpay⟩ := hdeep_props hbD hbu hbna
      exact (deepPay_sub_dropLayer.trans hDrop_sub)
        (hb_cpay (mem_cube.mpr (hby.mono hJD0)))
    calc ∑ b ∈ A3, u b
        ≤ ∑ b ∈ A3, (Cap / cMid r c b_cn) * (z b + boxAvg J z b) := Finset.sum_le_sum hpt
      _ = (Cap / cMid r c b_cn) * ((∑ b ∈ A3, z b) + ∑ b ∈ A3, boxAvg J z b) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ (Cap / cMid r c b_cn) * (2 * ∑ y ∈ T_pay, z y) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1 : ∑ b ∈ A3, z b ≤ ∑ y ∈ T_pay, z y :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)).trans
                ((Finset.filter_subset _ _).trans hDrop_sub)) fun y _ _ => hznn y
          have h2 : ∑ b ∈ A3, boxAvg J z b ≤ ∑ y ∈ T_pay, z y := sum_boxAvg_le_of_sub hznn hexp
          linarith
      _ = 2 * (Cap / cMid r c b_cn) * ∑ y ∈ T_pay, z y := by ring
  -- Bound A4
  have hB4 : ∑ b ∈ A4, u b ≤ 2 * (8 * Cap / (b_cn * (r / 4) ^ 2)) * ∑ y ∈ T_pay, z y := by
    have hpt : ∀ b ∈ A4, u b ≤ (8 * Cap / (b_cn * (r / 4) ^ 2)) * (z b + boxAvg J z b) := by
      intro b hb
      obtain ⟨hb1, hbm⟩ := Finset.mem_filter.mp hb
      obtain ⟨hb2, hbna⟩ := Finset.mem_filter.mp hb1
      obtain ⟨hbD, hbu⟩ := Finset.mem_filter.mp hb2
      obtain ⟨_, _, _, hb_cpay⟩ := hdeep_props hbD hbu hbna
      have hcn := zPay_box_avg (r := r) hα hg hh hc.le hb_cn.le hu0 hpatch
        (hb_cpay.trans (deepPay_sub_dropLayer.trans hDrop_sub))
      exact low_avg_hi_u hr hb_cn hCap.le hbu (huC b) hbm (by linarith)
    have hexp : expandFin J A4 ⊆ T_pay := by
      intro y hy
      obtain ⟨b, hb, hby⟩ := mem_expandFin.mp hy
      obtain ⟨hb1, _⟩ := Finset.mem_filter.mp hb
      obtain ⟨hb2, hbna⟩ := Finset.mem_filter.mp hb1
      obtain ⟨hbD, hbu⟩ := Finset.mem_filter.mp hb2
      obtain ⟨_, _, _, hb_cpay⟩ := hdeep_props hbD hbu hbna
      exact (deepPay_sub_dropLayer.trans hDrop_sub)
        (hb_cpay (mem_cube.mpr (hby.mono hJD0)))
    calc ∑ b ∈ A4, u b
        ≤ ∑ b ∈ A4, (8 * Cap / (b_cn * (r / 4) ^ 2)) * (z b + boxAvg J z b) := Finset.sum_le_sum hpt
      _ = (8 * Cap / (b_cn * (r / 4) ^ 2)) * ((∑ b ∈ A4, z b) + ∑ b ∈ A4, boxAvg J z b) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ (8 * Cap / (b_cn * (r / 4) ^ 2)) * (2 * ∑ y ∈ T_pay, z y) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1 : ∑ b ∈ A4, z b ≤ ∑ y ∈ T_pay, z y :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)).trans
                ((Finset.filter_subset _ _).trans hDrop_sub)) fun y _ _ => hznn y
          have h2 : ∑ b ∈ A4, boxAvg J z b ≤ ∑ y ∈ T_pay, z y := sum_boxAvg_le_of_sub hznn hexp
          linarith
      _ = 2 * (8 * Cap / (b_cn * (r / 4) ^ 2)) * ∑ y ∈ T_pay, z y := by ring
  unfold cDrop
  linarith

lemma pointwise_total_dev {I : Type*} {loc : I → Site d} {lbl : I → Fin 2}
    {r Cap : ℝ} {D0 m N : ℕ} {U Inside : Finset (Site d)} {u : Site d → ℝ}
    (hr : 0 < r) (hu0 : ∀ y, 0 ≤ u y) (huC : ∀ y, u y ≤ Cap)
    (hnotzero_U : ∀ s ∉ zeros loc lbl, s ∈ U)
    (hIns : ∀ s, s ∈ Inside ↔ s ∉ visible (wall loc ((3 * m + 7) * D0) lbl) N) :
    ∑ l ∈ Finset.range m, ∑ b ∈ expLayer D0 m l Inside, (u b - r) ^ 2 ≤
      (Cap + r) ^ 2 *
        ((active (wall loc ((3 * m + 7) * D0) lbl) U ((3 * m + 7) * D0) N).card : ℝ) := by
  classical
  set R := (3 * m + 7) * D0
  set S_act := active (wall loc R lbl) U R N
  have hsub (l : ℕ) (hl : l ∈ Finset.range m) : expLayer D0 m l Inside ⊆ S_act := by
    intro b hb
    have hlm : l < m := Finset.mem_range.mp hl
    have hb_band : b ∈ band D0 (3 * m + 2) Inside :=
      band_mono D0 (by omega) Inside (Finset.mem_sdiff.mp hb).1
    have hb_notIns : b ∉ Inside := fun hI =>
      (Finset.mem_sdiff.mp hb).2 (by
        rw [← band_zero D0 Inside] at hI
        exact band_mono D0 (by omega) Inside hI)
    obtain ⟨hb_vis, hb_nz⟩ := band_not_zero hIns hb_band hb_notIns
    exact Finset.mem_filter.mpr ⟨hnotzero_U b hb_nz, ⟨b, hb_vis, Near.refl _ b⟩⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range m : Set ℕ) fun l => expLayer D0 m l Inside := by
    intro l₁ hl₁ l₂ hl₂ hne
    exact expLayer_disjoint (Finset.mem_range.mp hl₁) (Finset.mem_range.mp hl₂) hne
  have hsq (b : Site d) : (u b - r) ^ 2 ≤ (Cap + r) ^ 2 := by
    have := hu0 b; have := huC b; nlinarith
  calc ∑ l ∈ Finset.range m, ∑ b ∈ expLayer D0 m l Inside, (u b - r) ^ 2
      = ∑ b ∈ (Finset.range m).biUnion (fun l => expLayer D0 m l Inside), (u b - r) ^ 2 :=
        (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ _b ∈ (Finset.range m).biUnion (fun l => expLayer D0 m l Inside), (Cap + r) ^ 2 :=
        Finset.sum_le_sum fun b _ => hsq b
    _ = (((Finset.range m).biUnion (fun l => expLayer D0 m l Inside)).card : ℝ) * (Cap + r) ^ 2 := by
        simp
    _ ≤ (S_act.card : ℝ) * (Cap + r) ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact_mod_cast Finset.card_le_card (Finset.biUnion_subset.mpr hsub)
    _ = (Cap + r) ^ 2 * (S_act.card : ℝ) := mul_comm _ _

lemma pointwise_keep_variance {g : Gas d} {I : Type*} {loc : I → Site d} {lbl : I → Fin 2}
    {α γ h δ r c₀ b_cn Cap : ℝ} {J m i j : ℕ}
    {U Inside T_full : Finset (Site d)} {u : Site d → ℝ}
    (hd : 0 < d) (hα : 0 < α) (hg : 0 < γ) (hh : 0 < h) (hr : 0 < r) (hc₀ : 0 < c₀)
    (hb_cn : 0 < b_cn) (hCap : 0 ≤ Cap) (hJD0 : J ≤ D0 δ) (_hm : 1 ≤ m) (hi : i < m)
    (hu0 : ∀ y, 0 ≤ u y) (huC : ∀ y, u y ≤ Cap)
    (hnotzero_U : ∀ s ∉ zeros loc lbl, s ∈ U)
    (hnotzero_hi : ∀ s ∉ zeros loc lbl, r - 17 / 8 * (r / 16) ≤ boxAvg J u s)
    (hIns : ∀ s, s ∈ Inside ↔ s ∉ visible (wall loc ((3 * m + 7) * D0 δ) lbl) (scale ((3 * m + 7) * D0 δ) ^ j))
    (hT : band (D0 δ) (3 * m + 2) Inside ⊆ T_full)
    (hpatch : ∀ x x' : Site d, Near J x x' →
      ∃ (K : Finset (Site d)) (lam : ℝ), 0 ≤ lam ∧ b_cn ≤ lam * K.card ∧
        K ⊆ cube x (D0 δ) ∧ K ⊆ cube x' (D0 δ) ∧
        ∀ w ∈ K, lam ≤ h ^ d * linkFactor g α γ h (w - x) ∧
          lam ≤ h ^ d * linkFactor g α γ h (w - x')) :
    ∑ b ∈ keepLayer (D0 δ) m i Inside, (u b - r) ^ 2 ≤
      (Cap + r) ^ 2 *
        ((hiddenCells (wall loc ((3 * m + 7) * D0 δ) lbl) U ((3 * m + 7) * D0 δ) j).card : ℝ) +
      2 * cHigh r c₀ b_cn Cap * ∑ y ∈ T_full, zPay g α γ h r c₀ T_full u y := by
  classical
  set R := (3 * m + 7) * D0 δ
  set Keep := keepLayer (D0 δ) m i Inside
  set Hid := hiddenCells (wall loc R lbl) U R j
  set z := zPay g α γ h r c₀ T_full u
  have hznn : ∀ y, 0 ≤ z y := fun y => zPay_nonneg hα hg hh hc₀.le hu0 y
  have hR1 : 1 ≤ R := by
    have := D0_ge_one δ
    unfold R
    nlinarith
  have hu_wall : ∀ v ∉ wall loc R lbl, v ∈ U := fun v hv =>
    hnotzero_U v fun hz => hv ⟨v, hz, Near.refl R v⟩
  have hvis0 : wall loc R lbl ⊆ visible (wall loc R lbl) 1 := visible_base hd hR1 _
  have hmem_hid (b : Site d) :
      b ∈ Hid ↔ b ∈ wall loc R lbl ∧ b ∉ visible (wall loc R lbl) (scale R ^ j) :=
    mem_hidden hd hu_wall hvis0
  set K_hid := Keep.filter fun b => b ∈ Hid
  set K_good := Keep.filter fun b => b ∉ Hid
  have hsplit : ∑ b ∈ Keep, (u b - r) ^ 2 =
      (∑ b ∈ K_hid, (u b - r) ^ 2) + ∑ b ∈ K_good, (u b - r) ^ 2 :=
    (Finset.sum_filter_add_sum_filter_not Keep (fun b => b ∈ Hid) _).symm
  rw [hsplit]
  refine add_le_add ?_ ?_
  · calc ∑ b ∈ K_hid, (u b - r) ^ 2
        ≤ ∑ _b ∈ K_hid, (Cap + r) ^ 2 :=
          Finset.sum_le_sum fun b _ => by have := hu0 b; have := huC b; nlinarith
      _ = (K_hid.card : ℝ) * (Cap + r) ^ 2 := by simp
      _ ≤ (Hid.card : ℝ) * (Cap + r) ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact_mod_cast Finset.card_le_card fun b hb => (Finset.mem_filter.mp hb).2
      _ = (Cap + r) ^ 2 * (Hid.card : ℝ) := mul_comm _ _
  · have hpt : ∀ b ∈ K_good, (u b - r) ^ 2 ≤ cHigh r c₀ b_cn Cap * (z b + boxAvg J z b) := by
      intro b hb
      obtain ⟨hbK, hbnh⟩ := Finset.mem_filter.mp hb
      have hnz : b ∉ zeros loc lbl := by
        rcases keep_not_hidden_not_zero hIns hbK with hhid | hnz
        · exact (hbnh ((hmem_hid b).mpr hhid)).elim
        · exact hnz
      have hb_cT : cube b (D0 δ) ⊆ T_full := fun w hw =>
        hT (band_mono (D0 δ) (by omega) Inside
          (band_step_one hbK (mem_cube.mp hw)))
      have hcn := zPay_box_avg (r := r) hα hg hh hc₀.le hb_cn.le hu0 hpatch hb_cT
      have hpay : c₀ * Wide.pay r (u b) ≤ z b :=
        le_add_of_nonneg_right (mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ =>
          mul_nonneg (mul_nonneg (by positivity) (factors g hα hg hh (a - b)).1) (sq_nonneg _)))
      exact high_avg_dev hr hc₀ hb_cn hCap (hu0 b) (huC b) (hnotzero_hi b hnz)
        (hznn b) (boxAvg_nonneg hznn b) hpay hcn
    have hexp : expandFin J K_good ⊆ T_full := fun y hy => by
      obtain ⟨b, hb, hby⟩ := mem_expandFin.mp hy
      have hbK := (Finset.mem_filter.mp hb).1
      exact hT (band_mono (D0 δ) (by omega) Inside (band_step_one hbK (hby.mono hJD0)))
    calc ∑ b ∈ K_good, (u b - r) ^ 2
        ≤ ∑ b ∈ K_good, cHigh r c₀ b_cn Cap * (z b + boxAvg J z b) := Finset.sum_le_sum hpt
      _ = cHigh r c₀ b_cn Cap * ((∑ b ∈ K_good, z b) + ∑ b ∈ K_good, boxAvg J z b) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ cHigh r c₀ b_cn Cap * (2 * ∑ y ∈ T_full, z y) := by
          refine mul_le_mul_of_nonneg_left ?_ (cHigh_pos hr hc₀ hb_cn hCap).le
          have h1 : ∑ b ∈ K_good, z b ≤ ∑ y ∈ T_full, z y :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun b hb => hT (band_mono (D0 δ) (by omega) Inside (Finset.mem_filter.mp hb).1))
              fun y _ _ => hznn y
          have h2 : ∑ b ∈ K_good, boxAvg J z b ≤ ∑ y ∈ T_full, z y :=
            sum_boxAvg_le_of_sub hznn hexp
          linarith
      _ = 2 * cHigh r c₀ b_cn Cap * ∑ y ∈ T_full, z y := by ring

end QuantumVDW.Walls

