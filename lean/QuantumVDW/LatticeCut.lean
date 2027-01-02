module

public import QuantumVDW.CommonNeighbor

/-!
# Integer lattice cut geometry and concentric wall layers
## version 0.10 — 20261226. The complement of the visible wall lies in a fixed finite box. Concentric shells around it are separated from all zeros, pairwise disjoint, and yield an intermediate-density zero center for every active site.
-/

@[expose] public section
open Set Finset
noncomputable section
namespace QuantumVDW.Walls
open Kac Corridor Glue

variable {d R N : ℕ} {I : Type*}

/-! ## Exterior visibility outside a finite sensor box -/

lemma outside_box_visible (_hd : 0 < d) {loc : I → Site d} {K : ℕ}
    (hloc : ∀ i, loc i ∈ cube 0 K) (g : I → Fin 2) {x : Site d} (hx : x ∉ cube 0 K) :
    x ∈ visible (wall loc R g) N := by
  have hnot (y : Site d) (hy : y ∉ cube 0 K) : y ∈ wall loc R g := by
    refine ⟨y, ?_, Near.refl R y⟩
    rintro ⟨i, rfl, _⟩
    exact hy (hloc i)
  have hx0 : x ∉ cube 0 K := hx
  rw [mem_cube] at hx
  unfold Near at hx
  push Not at hx
  obtain ⟨l, hl⟩ := hx
  simp only [Pi.zero_apply, zero_sub, abs_neg] at hl
  let dir : ℤ := if 0 ≤ x l then 1 else -1
  let ray (t : ℕ) : Site d := Function.update x l (x l + (t : ℤ) * dir)
  have hray_out (t : ℕ) : ray t ∉ cube 0 K := by
    intro hm
    have hi := mem_cube.mp hm l
    simp only [ray, Pi.zero_apply, zero_sub, abs_neg, Function.update_self] at hi
    dsimp only [dir] at hi
    split_ifs at hi with h0
    · rw [abs_of_nonneg h0] at hl
      rw [abs_of_nonneg (by omega)] at hi
      omega
    · rw [abs_of_neg (by omega)] at hl
      rw [abs_of_neg (by omega)] at hi
      omega
  have hconn (t : ℕ) : Conn (wall loc R g) x (ray t) := by
    induction t with
    | zero =>
      have hr0 : ray 0 = x := by
        ext i; by_cases hi : i = l <;> simp [ray, hi]
      rw [hr0]
      exact Conn.refl (hnot x hx0)
    | succ t ih =>
      refine ih.step ⟨?_, ?_⟩ (hnot _ (hray_out (t + 1)))
      · intro heq
        have := congrFun heq l
        simp only [ray, Function.update_self, dir] at this
        split_ifs at this <;> omega
      · intro i
        by_cases hi : i = l
        · subst hi
          simp only [ray, Function.update_self, dir]
          split_ifs <;> push_cast <;> rw [abs_le] <;> omega
        · simp [ray, hi]
  refine ⟨x, ray (N + 1), Conn.refl (hnot x hx0), hconn (N + 1), ?_⟩
  intro hnear
  have hi := hnear l
  simp only [ray, Function.update_self, dir] at hi
  split_ifs at hi <;> push_cast at hi <;> rw [abs_le] at hi <;> omega

/-! ## Lattice geodesics and discrete intermediate value theorem -/

def stepToward (target x : Site d) : Site d :=
  fun i => if x i < target i then x i + 1 else if target i < x i then x i - 1 else x i

def geodesic (u target : Site d) (t : ℕ) : Site d :=
  (stepToward target)^[t] u

lemma near_one_stepToward (target x : Site d) : Near 1 x (stepToward target x) := by
  intro i
  unfold stepToward
  split_ifs <;> rw [abs_le] <;> omega

lemma near_stepToward_sub {k : ℕ} {target x : Site d} (hk : Near k x target) :
    Near (k - 1) (stepToward target x) target := by
  intro i
  have hi := abs_le.mp (hk i)
  unfold stepToward
  split_ifs <;> rw [abs_le] <;> omega

lemma stepToward_between {u target x : Site d} (i : Fin d)
    (h1 : min (u i) (target i) ≤ x i) (h2 : x i ≤ max (u i) (target i)) :
    min (u i) (target i) ≤ stepToward target x i ∧
      stepToward target x i ≤ max (u i) (target i) := by
  unfold stepToward
  split_ifs <;> omega

lemma geodesic_between (u target : Site d) (t : ℕ) (i : Fin d) :
    min (u i) (target i) ≤ geodesic u target t i ∧
      geodesic u target t i ≤ max (u i) (target i) := by
  induction t with
  | zero => simp [geodesic]
  | succ t ih =>
    rw [geodesic, Function.iterate_succ_apply']
    exact stepToward_between i ih.1 ih.2

lemma geodesic_near_target {K : ℕ} {u target : Site d} (h : Near K u target) (t : ℕ) :
    Near (K - t) (geodesic u target t) target := by
  induction t with
  | zero => simpa [geodesic] using h
  | succ t ih =>
    rw [geodesic, Function.iterate_succ_apply', Nat.sub_succ]
    exact near_stepToward_sub ih

lemma geodesic_end {K : ℕ} {u target : Site d} (h : Near K u target) :
    geodesic u target K = target := by
  have h0 := geodesic_near_target h K
  rw [Nat.sub_self] at h0
  ext i
  have hi := h0 i
  simp only [Nat.cast_zero, abs_nonpos_iff, sub_eq_zero] at hi
  exact hi

lemma geodesic_near_start {K : ℕ} {u target : Site d} (h : Near K u target) (t : ℕ) :
    Near K u (geodesic u target t) := by
  intro i
  have hb := geodesic_between u target t i
  have hi := abs_le.mp (h i)
  rw [abs_le]
  omega

lemma geodesic_near_end {K : ℕ} {u target : Site d} (h : Near K u target) (t : ℕ) :
    Near K (geodesic u target t) target :=
  (geodesic_near_target h t).mono (Nat.sub_le K t)

lemma geodesic_step_near (u target : Site d) (t : ℕ) :
    Near 1 (geodesic u target t) (geodesic u target (t + 1)) := by
  rw [geodesic, geodesic, Function.iterate_succ_apply']
  exact near_one_stepToward target _

lemma geodesic_conn {A : Set (Site d)} {u target : Site d} {a b : ℕ} (hab : a ≤ b)
    (hmem : ∀ s, a ≤ s → s ≤ b → geodesic u target s ∈ A) :
    Conn A (geodesic u target a) (geodesic u target b) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k with
  | zero => exact Conn.refl (hmem a le_rfl (by omega))
  | succ k ih =>
    have hc := ih (by omega) (fun s hs1 hs2 => hmem s hs1 (by omega))
    have hstep := geodesic_step_near u target (a + k)
    have hnext : geodesic u target (a + (k + 1)) ∈ A := hmem (a + (k + 1)) (by omega) le_rfl
    by_cases heq : geodesic u target (a + k) = geodesic u target (a + (k + 1))
    · rwa [← heq]
    · exact hc.step ⟨heq, hstep⟩ hnext

/-! ## Fundamental separation from zeros and intermediate center -/

lemma cube_sub_visible {loc : I → Site d} {g : I → Fin 2} {w : Site d}
    (hwz : w ∈ zeros loc g) (hwv : w ∈ visible (wall loc R g) N) {y : Site d} (hy : Near R w y) :
    y ∈ visible (wall loc R g) N := by
  have hc : Conn (wall loc R g) w y := by
    have h1 := geodesic_conn (A := wall loc R g) (u := w) (target := y) (a := 0) (b := R)
      (Nat.zero_le R) (fun s _ _ => ⟨w, hwz, geodesic_near_start hy s⟩)
    rwa [geodesic, Function.iterate_zero_apply, geodesic_end hy] at h1
  exact visible_conn hc hwv

theorem sep_from_zeros {loc : I → Site d} {g : I → Fin 2} {y b : Site d} {s : ℕ}
    (hy : y ∈ visible (wall loc R g) N) (hb : b ∉ visible (wall loc R g) N)
    (hby : Near s b y) (hs : s ≤ R) :
    (∃ p ∉ wall loc R g, Near s p y) ∧ ∀ z₀ ∈ zeros loc g, ¬ Near (R - s) z₀ y := by
  have hex : ∃ t ≤ s, geodesic b y t ∉ wall loc R g := by
    by_contra! hall
    have hc : Conn (wall loc R g) b y := by
      have h1 := geodesic_conn (A := wall loc R g) (u := b) (target := y) (a := 0) (b := s)
        (Nat.zero_le s) (fun t _ ht => hall t ht)
      rwa [geodesic, Function.iterate_zero_apply, geodesic_end hby] at h1
    exact hb (visible_conn hc.symm hy)
  obtain ⟨t, _, ht⟩ := hex
  have hpy : Near s (geodesic b y t) y := geodesic_near_end hby t
  refine ⟨⟨geodesic b y t, ht, hpy⟩, ?_⟩
  intro z₀ hz₀ hzy
  have hz_p : Near R z₀ (geodesic b y t) := by
    have h1 := hzy.trans hpy.symm
    exact h1.mono (by omega)
  exact ht ⟨z₀, hz₀, hz_p⟩

theorem intermediate_center {loc : I → Site d} {g : I → Fin 2} {u : Site d}
    {r : ℝ} (hr : 0 < r) {f : Site d → ℝ}
    (hf_lip : ∀ x y, Near 1 x y → |f x - f y| ≤ r / 4)
    (hf_zero : ∀ z ∈ zeros loc g, f z ≤ r - 7 / 8 * (r / 16))
    (hf_to_zero : ∀ s, f s ≤ 3 / 4 * r → s ∈ zeros loc g)
    (hu_hi : r - 17 / 8 * (r / 16) ≤ f u)
    (hu_near : u ∈ expand (R + 1) (visible (wall loc R g) N)) :
    ∃ w ∈ zeros loc g, w ∈ visible (wall loc R g) N ∧
      Near (2 * R + 1) u w ∧ r / 4 ≤ f w ∧ f w ≤ r - 7 / 8 * (r / 16) := by
  obtain ⟨v, hv_vis, hvu⟩ := hu_near
  have hv_wall : v ∈ wall loc R g := visible_sub _ _ hv_vis
  obtain ⟨z₀, hz₀, hz₀v⟩ := hv_wall
  have huz₀ : Near (2 * R + 1) u z₀ := (hvu.symm.trans hz₀v.symm).mono (by omega)
  have hz₀_vis : z₀ ∈ visible (wall loc R g) N := by
    have hc : Conn (wall loc R g) z₀ v := by
      have h1 := geodesic_conn (A := wall loc R g) (u := z₀) (target := v) (a := 0) (b := R)
        (Nat.zero_le R) (fun t _ _ => ⟨z₀, hz₀, geodesic_near_start hz₀v t⟩)
      rwa [geodesic, Function.iterate_zero_apply, geodesic_end hz₀v] at h1
    exact visible_conn hc.symm hv_vis
  by_cases hcase : r / 4 ≤ f z₀
  · exact ⟨z₀, hz₀, hz₀_vis, huz₀, hcase, hf_zero z₀ hz₀⟩
  · push Not at hcase
    let K := 2 * R + 1
    let S := (Finset.range (K + 1)).filter fun t => 3 / 4 * r < f (geodesic u z₀ t)
    have h0S : 0 ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      simp only [geodesic, Function.iterate_zero_apply]
      linarith
    let k := S.max' ⟨0, h0S⟩
    have hkS : k ∈ S := Finset.max'_mem S ⟨0, h0S⟩
    have hk_le : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hkS).1)
    have hk_hi : 3 / 4 * r < f (geodesic u z₀ k) := (Finset.mem_filter.mp hkS).2
    have hk_lt : k < K := by
      refine lt_of_le_of_ne hk_le ?_
      intro heq
      rw [heq, geodesic_end huz₀] at hk_hi
      linarith
    have hafter : ∀ s, k + 1 ≤ s → s ≤ K → f (geodesic u z₀ s) ≤ 3 / 4 * r := by
      intro s hs1 hs2
      by_contra! hgt
      have hsS : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hgt⟩
      have := Finset.le_max' S s hsS
      omega
    let w := geodesic u z₀ (k + 1)
    have hw_le : f w ≤ 3 / 4 * r := hafter (k + 1) le_rfl (by omega)
    have hw_zero : w ∈ zeros loc g := hf_to_zero w hw_le
    have hw_ge : r / 4 ≤ f w := by
      have hstep := hf_lip (geodesic u z₀ k) w (geodesic_step_near u z₀ k)
      have habs := abs_le.mp hstep
      linarith
    have hw_conn : Conn (wall loc R g) w z₀ := by
      have h1 := geodesic_conn (A := wall loc R g) (u := u) (target := z₀) (a := k + 1) (b := K)
        (by omega) (fun s hs1 hs2 => ⟨geodesic u z₀ s, hf_to_zero _ (hafter s hs1 hs2), Near.refl R _⟩)
      rwa [geodesic_end huz₀] at h1
    refine ⟨w, hw_zero, visible_conn hw_conn.symm hz₀_vis,
      geodesic_near_start huz₀ (k + 1), hw_ge, ?_⟩
    linarith

/-! ## Concentric cut layers around the interior -/

def band (D0 k : ℕ) (Inside : Finset (Site d)) : Finset (Site d) :=
  expandFin (k * D0) Inside

def keepLayer (D0 m i : ℕ) (Inside : Finset (Site d)) : Finset (Site d) :=
  band D0 (3 * (m - i)) Inside

def dropLayer (D0 m i : ℕ) (Inside T_full : Finset (Site d)) : Finset (Site d) :=
  T_full \ keepLayer D0 m i Inside

def expLayer (D0 m i : ℕ) (Inside : Finset (Site d)) : Finset (Site d) :=
  band D0 (3 * (m - i)) Inside \ band D0 (3 * (m - i) - 1) Inside

def stripLayer (D0 m l : ℕ) (Inside : Finset (Site d)) : Finset (Site d) :=
  band D0 (3 * (m - l) + 1) Inside \ band D0 (3 * (m - l) - 2) Inside

def deepPay (D0 m : ℕ) (Inside T_full : Finset (Site d)) : Finset (Site d) :=
  T_full \ band D0 (3 * m + 1) Inside

def deepMid (D0 m : ℕ) (Inside T_full : Finset (Site d)) : Finset (Site d) :=
  T_full \ band D0 (3 * m + 2) Inside

lemma band_zero (D0 : ℕ) (Inside : Finset (Site d)) : band D0 0 Inside = Inside := by
  simp [band, expandFin_zero]

lemma band_mono (D0 : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (Inside : Finset (Site d)) :
    band D0 k₁ Inside ⊆ band D0 k₂ Inside :=
  expandFin_mono Finset.Subset.rfl (Nat.mul_le_mul_right D0 hk)

lemma band_step {D0 k s : ℕ} {Inside : Finset (Site d)} {b y : Site d}
    (hb : b ∈ band D0 k Inside) (hy : Near (s * D0) b y) : y ∈ band D0 (k + s) Inside := by
  obtain ⟨u, hu, hub⟩ := mem_expandFin.mp hb
  refine mem_expandFin.mpr ⟨u, hu, ?_⟩
  have h1 := hub.trans hy
  rwa [← Nat.add_mul] at h1

lemma band_step_one {D0 k : ℕ} {Inside : Finset (Site d)} {b y : Site d}
    (hb : b ∈ band D0 k Inside) (hy : Near D0 b y) : y ∈ band D0 (k + 1) Inside := by
  simpa using band_step (s := 1) hb (by simpa using hy)

lemma exposed_mem_expLayer {D0 m i : ℕ} {Inside : Finset (Site d)} {b k : Site d}
    (hi : i < m) (hb : b ∈ keepLayer D0 m i Inside)
    (hk : Near D0 0 k) (hout : b + k ∉ keepLayer D0 m i Inside) :
    b ∈ expLayer D0 m i Inside := by
  refine Finset.mem_sdiff.mpr ⟨hb, fun hprev => hout ?_⟩
  have hnear : Near D0 b (b + k) := by
    intro l
    have hl := hk l
    simpa only [Pi.zero_apply, zero_sub, abs_neg, Pi.add_apply, sub_add_cancel_left] using hl
  have hstep := band_step_one hprev hnear
  rwa [show 3 * (m - i) - 1 + 1 = 3 * (m - i) by omega] at hstep

lemma boundaryCells_sub_expLayer {D0 m i : ℕ} {Inside : Finset (Site d)}
    (hD : 1 ≤ D0) (hi : i < m) :
    boundaryCells (keepLayer D0 m i Inside) ⊆ expLayer D0 m i Inside := by
  classical
  intro b hb
  obtain ⟨hbK, c, hc_out, hbc⟩ := Finset.mem_filter.mp hb
  have hk : Near D0 0 (c - b) := by
    intro l
    have hl := hbc l
    simp only [Pi.zero_apply, zero_sub, abs_neg, Pi.sub_apply]
    exact hl.trans (by exact_mod_cast hD)
  have hadd : b + (c - b) = c := add_sub_cancel b c
  exact exposed_mem_expLayer hi hbK hk (by rwa [hadd])

lemma expLayer_sub_stripLayer (D0 m l : ℕ) (Inside : Finset (Site d)) :
    expLayer D0 m l Inside ⊆ stripLayer D0 m l Inside := by
  intro b hb
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hb
  exact Finset.mem_sdiff.mpr ⟨band_mono D0 (by omega) Inside h1,
    fun h3 => h2 (band_mono D0 (by omega) Inside h3)⟩

lemma expLayer_expand_sub_stripLayer {D0 m l s : ℕ} {Inside : Finset (Site d)}
    (hl : l < m) (hs : s ≤ D0) :
    expandFin s (expLayer D0 m l Inside) ⊆ stripLayer D0 m l Inside := by
  intro y hy
  obtain ⟨b, hb, hby⟩ := mem_expandFin.mp hy
  obtain ⟨hb1, hb2⟩ := Finset.mem_sdiff.mp hb
  refine Finset.mem_sdiff.mpr ⟨band_step_one hb1 (hby.mono hs), fun hy2 => hb2 ?_⟩
  have hstep := band_step_one hy2 (hby.symm.mono hs)
  rwa [show 3 * (m - l) - 2 + 1 = 3 * (m - l) - 1 by omega] at hstep

lemma stripLayer_disjoint {D0 m l₁ l₂ : ℕ} {Inside : Finset (Site d)}
    (hl₁ : l₁ < m) (hl₂ : l₂ < m) (hne : l₁ ≠ l₂) :
    Disjoint (stripLayer D0 m l₁ Inside) (stripLayer D0 m l₂ Inside) := by
  refine Finset.disjoint_left.mpr fun b hb1 hb2 => ?_
  obtain ⟨ha1, ha2⟩ := Finset.mem_sdiff.mp hb1
  obtain ⟨hc1, hc2⟩ := Finset.mem_sdiff.mp hb2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ha2 (band_mono D0 (by omega) Inside hc1)
  · exact hc2 (band_mono D0 (by omega) Inside ha1)

lemma expLayer_disjoint {D0 m l₁ l₂ : ℕ} {Inside : Finset (Site d)}
    (hl₁ : l₁ < m) (hl₂ : l₂ < m) (hne : l₁ ≠ l₂) :
    Disjoint (expLayer D0 m l₁ Inside) (expLayer D0 m l₂ Inside) :=
  (stripLayer_disjoint hl₁ hl₂ hne).mono
    (expLayer_sub_stripLayer D0 m l₁ Inside) (expLayer_sub_stripLayer D0 m l₂ Inside)

lemma stripLayer_disjoint_deepPay (D0 m l : ℕ) (Inside T_full : Finset (Site d)) :
    Disjoint (stripLayer D0 m l Inside) (deepPay D0 m Inside T_full) := by
  refine Finset.disjoint_left.mpr fun b hb1 hb2 => ?_
  have h1 := (Finset.mem_sdiff.mp hb1).1
  have h2 := (Finset.mem_sdiff.mp hb2).2
  exact h2 (band_mono D0 (by omega) Inside h1)

lemma stripLayer_sub_dropLayer {D0 m i l : ℕ} {Inside T_full : Finset (Site d)}
    (hl : l < i) (hi : i < m) (hT : band D0 (3 * m + 1) Inside ⊆ T_full) :
    stripLayer D0 m l Inside ⊆ dropLayer D0 m i Inside T_full := by
  intro b hb
  obtain ⟨hb1, hb2⟩ := Finset.mem_sdiff.mp hb
  refine Finset.mem_sdiff.mpr ⟨hT (band_mono D0 (by omega) Inside hb1), fun hkeep => hb2 ?_⟩
  exact band_mono D0 (by omega) Inside hkeep

lemma stripLayer_cube_sub_dropLayer {D0 m i l : ℕ} {Inside T_full : Finset (Site d)} {y : Site d}
    (hl : l < i) (hi : i < m) (hT : band D0 (3 * m + 2) Inside ⊆ T_full)
    (hy : y ∈ stripLayer D0 m l Inside) :
    cube y D0 ⊆ dropLayer D0 m i Inside T_full := by
  obtain ⟨hy1, hy2⟩ := Finset.mem_sdiff.mp hy
  intro w hw
  have hyw : Near D0 y w := mem_cube.mp hw
  refine Finset.mem_sdiff.mpr ⟨hT (band_mono D0 (by omega) Inside (band_step_one hy1 hyw)),
    fun hkeep => hy2 ?_⟩
  have hstep := band_step_one hkeep hyw.symm
  exact band_mono D0 (by omega) Inside hstep

lemma deepPay_sub_dropLayer {D0 m i : ℕ} {Inside T_full : Finset (Site d)} :
    deepPay D0 m Inside T_full ⊆ dropLayer D0 m i Inside T_full := by
  intro b hb
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hb
  exact Finset.mem_sdiff.mpr ⟨h1, fun hk => h2 (band_mono D0 (by omega) Inside hk)⟩

lemma deepMid_sub_deepPay (D0 m : ℕ) (Inside T_full : Finset (Site d)) :
    deepMid D0 m Inside T_full ⊆ deepPay D0 m Inside T_full := by
  intro b hb
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hb
  exact Finset.mem_sdiff.mpr ⟨h1, fun hk => h2 (band_mono D0 (by omega) Inside hk)⟩

lemma deepMid_cube_sub_deepPay {D0 m s : ℕ} {Inside T_full : Finset (Site d)} {y : Site d}
    (hs : s ≤ D0) (hy : y ∈ deepMid D0 m Inside T_full) (hT : cube y s ⊆ T_full) :
    cube y s ⊆ deepPay D0 m Inside T_full := by
  obtain ⟨_, hy2⟩ := Finset.mem_sdiff.mp hy
  intro w hw
  refine Finset.mem_sdiff.mpr ⟨hT hw, fun hband => hy2 ?_⟩
  exact band_step_one hband ((mem_cube.mp hw).symm.mono hs)

lemma deepPay_cube_sub_dropLayer {D0 m i s : ℕ} {Inside T_full : Finset (Site d)} {y : Site d}
    (hs : s ≤ D0) (hy : y ∈ deepPay D0 m Inside T_full) (hT : cube y s ⊆ T_full) :
    cube y s ⊆ dropLayer D0 m i Inside T_full := by
  obtain ⟨_, hy2⟩ := Finset.mem_sdiff.mp hy
  intro w hw
  refine Finset.mem_sdiff.mpr ⟨hT hw, fun hkeep => hy2 ?_⟩
  have h1 := band_step_one hkeep ((mem_cube.mp hw).symm.mono hs)
  exact band_mono D0 (by omega) Inside h1

lemma band_not_zero {loc : I → Site d} {g : I → Fin 2} {D0 m : ℕ}
    {Inside : Finset (Site d)}
    (hIns : ∀ x, x ∈ Inside ↔ x ∉ visible (wall loc ((3 * m + 7) * D0) g) N)
    {b : Site d} (hb : b ∈ band D0 (3 * m + 2) Inside) (hb0 : b ∉ Inside) :
    b ∈ visible (wall loc ((3 * m + 7) * D0) g) N ∧ b ∉ zeros loc g := by
  have hb_vis : b ∈ visible (wall loc ((3 * m + 7) * D0) g) N := by
    by_contra hn
    exact hb0 ((hIns b).mpr hn)
  obtain ⟨u, hu, hub⟩ := mem_expandFin.mp hb
  have hu_nvis : u ∉ visible (wall loc ((3 * m + 7) * D0) g) N := (hIns u).mp hu
  have hsep := (sep_from_zeros (R := (3 * m + 7) * D0) hb_vis hu_nvis hub
    (Nat.mul_le_mul_right D0 (by omega))).2
  refine ⟨hb_vis, fun hz => hsep b hz (Near.refl _ b)⟩

lemma zero_cube_sub_deepMid {loc : I → Site d} {g : I → Fin 2} {D0 m : ℕ}
    {Inside T_full : Finset (Site d)}
    (hIns : ∀ x, x ∈ Inside ↔ x ∉ visible (wall loc ((3 * m + 7) * D0) g) N)
    {w : Site d} (hwz : w ∈ zeros loc g)
    (hwv : w ∈ visible (wall loc ((3 * m + 7) * D0) g) N)
    (hT : cube w (3 * D0) ⊆ T_full) :
    cube w (3 * D0) ⊆ deepMid D0 m Inside T_full := by
  intro y hy
  refine Finset.mem_sdiff.mpr ⟨hT hy, fun hband => ?_⟩
  have hwy : Near (3 * D0) w y := mem_cube.mp hy
  have hy_vis : y ∈ visible (wall loc ((3 * m + 7) * D0) g) N :=
    cube_sub_visible hwz hwv (hwy.mono (Nat.mul_le_mul_right D0 (by omega)))
  obtain ⟨u, hu, huy⟩ := mem_expandFin.mp hband
  have hu_nvis : u ∉ visible (wall loc ((3 * m + 7) * D0) g) N := (hIns u).mp hu
  have hsep := (sep_from_zeros (R := (3 * m + 7) * D0) hy_vis hu_nvis huy
    (Nat.mul_le_mul_right D0 (by omega))).2
  refine hsep w hwz (hwy.mono ?_)
  have : 3 * D0 ≤ (3 * m + 7) * D0 - (3 * m + 2) * D0 := by
    rw [← Nat.sub_mul]
    exact Nat.mul_le_mul_right D0 (by omega)
  exact this

lemma keep_not_hidden_not_zero {loc : I → Site d} {g : I → Fin 2} {D0 m i : ℕ}
    {Inside : Finset (Site d)}
    (hIns : ∀ x, x ∈ Inside ↔ x ∉ visible (wall loc ((3 * m + 7) * D0) g) N)
    {b : Site d} (hb : b ∈ keepLayer D0 m i Inside) :
    (b ∈ wall loc ((3 * m + 7) * D0) g ∧ b ∉ visible (wall loc ((3 * m + 7) * D0) g) N) ∨
      b ∉ zeros loc g := by
  by_cases hb0 : b ∈ Inside
  · have hnvis : b ∉ visible (wall loc ((3 * m + 7) * D0) g) N := (hIns b).mp hb0
    by_cases hw : b ∈ wall loc ((3 * m + 7) * D0) g
    · exact Or.inl ⟨hw, hnvis⟩
    · exact Or.inr fun hz => hw ⟨b, hz, Near.refl _ b⟩
  · have hband : b ∈ band D0 (3 * m + 2) Inside := band_mono D0 (by omega) Inside hb
    exact Or.inr (band_not_zero hIns hband hb0).2

end QuantumVDW.Walls
