module

public import QuantumVDW.TorusWalls
public import QuantumVDW.Measurement
public import QuantumVDW.SectorEntropy
public import QuantumVDW.SeamBound

/-!
# Torus animal counting, hidden wall bound, false labels, and partition entropy
## version 0.10 — 20261226. Proves Lemmas 3.5, 3.7, and 3.11 on `Block d ν` from finite walk counting and independent label probabilities.
-/

@[expose] public section
open Set Filter Topology
noncomputable section

namespace QuantumVDW.TwoPhase
open Torus Measurement

variable {d ν : ℕ}

/-! ## Connected sets on `Block d ν` and animal counting -/

/-- Connectivity on the discrete torus `Block d ν`. -/
def TorConn [NeZero ν] (w : Finset (Block d ν)) : Prop :=
  w.Nonempty ∧ ∀ b ∈ w, ∀ c ∈ w, Relation.ReflTransGen (fun x y => TorNb x y ∧ y ∈ w) b c

/-- Blocks visited by a walk on `Block d ν` starting at `b`. -/
def torVisited [NeZero ν] : Block d ν → List (Fin d → Fin 3) → Finset (Block d ν)
  | b, [] => {b}
  | b, s :: l => insert b (torVisited (b + torProj ν (stepVec s)) l)

lemma mem_torVisited [NeZero ν] (b : Block d ν) (l : List (Fin d → Fin 3)) :
    b ∈ torVisited b l := by
  cases l <;> simp [torVisited]

lemma exists_tor_stepVec [NeZero ν] {x y : Block d ν} (h : TorNb x y) :
    ∃ s : Fin d → Fin 3, x + torProj ν (stepVec s) = y := by
  obtain ⟨t, htproj, htdist⟩ := exists_lift_dist (torLift x) y
  have hbd : ∀ i, |t i - torLift x i| ≤ 1 := by
    intro i
    have hi := htdist i; rw [torProj_torLift] at hi
    have hle := torDist_le_iff.mp h.2 i
    have hsym : torCoord (y i - x i) = torCoord (x i - y i) := by rw [← neg_sub, torCoord_neg]
    rw [abs_le]; omega
  obtain ⟨s, hs⟩ := exists_stepVec (t - torLift x) hbd
  refine ⟨s, ?_⟩
  rw [hs]
  funext i
  have hi := congrFun htproj i
  simp only [Pi.add_apply, torProj, Pi.sub_apply, torLift] at hi ⊢
  rw [← hi]; simp

lemma exists_torVisited_insert [NeZero ν] {x y : Block d ν} (hxy : TorNb x y)
    (l : List (Fin d → Fin 3)) :
    ∀ b : Block d ν, x ∈ torVisited b l →
      ∃ l', l'.length = l.length + 2 ∧ torVisited b l' = insert y (torVisited b l) := by
  obtain ⟨s, hs⟩ := exists_tor_stepVec hxy
  obtain ⟨r, hr⟩ := exists_tor_stepVec hxy.symm
  have detour : ∀ l : List (Fin d → Fin 3), torVisited x (s :: r :: l) = insert y (torVisited x l) := by
    intro l
    simp only [torVisited, hs, hr]
    rw [Finset.insert_comm, Finset.insert_eq_of_mem (mem_torVisited x l)]
  induction l with
  | nil =>
    intro b hb
    obtain rfl : x = b := Finset.mem_singleton.mp hb
    exact ⟨[s, r], rfl, detour []⟩
  | cons a l ih =>
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact ⟨s :: r :: a :: l, rfl, detour (a :: l)⟩
    · obtain ⟨l', hl', hv⟩ := ih (b + torProj ν (stepVec a)) hb'
      refine ⟨a :: l', by simp [hl'], ?_⟩
      simp only [torVisited, hv, Finset.insert_comm]

lemma exists_tor_nb_exit [NeZero ν] {w V : Finset (Block d ν)} (hw : TorConn w)
    {b : Block d ν} (hb : b ∈ w) (hbV : b ∈ V) (hV : ¬ w ⊆ V) :
    ∃ x ∈ V, ∃ y ∈ w, y ∉ V ∧ TorNb x y := by
  by_contra! hcon
  refine hV fun z hz => ?_
  have hpath := hw.2 b hb z hz
  clear hz
  induction hpath with
  | refl => exact hbV
  | tail _ hstep ih =>
    by_contra hzV
    exact hcon _ ih _ hstep.2 hzV hstep.1

lemma exists_tor_walk [NeZero ν] {w : Finset (Block d ν)} (hw : TorConn w)
    {b : Block d ν} (hb : b ∈ w) (k : ℕ) :
    k + 1 ≤ w.card →
      ∃ l, l.length = 2 * k ∧ torVisited b l ⊆ w ∧ (torVisited b l).card = k + 1 := by
  induction k with
  | zero =>
    intro _
    exact ⟨[], rfl, Finset.singleton_subset_iff.mpr hb, Finset.card_singleton b⟩
  | succ k ih =>
    intro hk
    obtain ⟨l, hl, hlw, hcard⟩ := ih (by omega)
    have hne : ¬ w ⊆ torVisited b l := fun h => by
      have := Finset.card_le_card h; omega
    obtain ⟨x, hx, y, hy, hyV, hxy⟩ := exists_tor_nb_exit hw hb (mem_torVisited b l) hne
    obtain ⟨l', hl', hv⟩ := exists_torVisited_insert hxy l b hx
    refine ⟨l', by omega, ?_, ?_⟩
    · rw [hv]; exact Finset.insert_subset hy hlw
    · rw [hv, Finset.card_insert_of_notMem hyV, hcard]

open Classical in
/-- **Torus animal count**: there are at most `ν ^ d * (9 ^ d) ^ k` connected subsets of `Block d ν`
with cardinality `k`. -/
theorem tor_animal_count [NeZero ν] (k : ℕ) :
    ((Finset.univ : Finset (Finset (Block d ν))).filter fun w => TorConn w ∧ w.card = k).card ≤
      ν ^ d * (9 ^ d) ^ k := by
  classical
  by_cases hk : k = 0
  · subst hk
    have hemp : ((Finset.univ : Finset (Finset (Block d ν))).filter fun w => TorConn w ∧ w.card = 0) = ∅ := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨⟨hne, _⟩, h0⟩
      exact hne.ne_empty (Finset.card_eq_zero.mp h0)
    rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  let walk : Block d ν × List.Vector (Fin d → Fin 3) (2 * (k - 1)) → Finset (Block d ν) :=
    fun p => torVisited p.1 p.2.toList
  have hsub : ((Finset.univ : Finset (Finset (Block d ν))).filter fun w => TorConn w ∧ w.card = k) ⊆
      Finset.univ.image walk := by
    intro w hw
    obtain ⟨hwc, hcard⟩ := (Finset.mem_filter.mp hw).2
    obtain ⟨b, hb⟩ := hwc.1
    obtain ⟨l, hl, hlw, hlc⟩ := exists_tor_walk hwc hb (k - 1) (by omega)
    have heq : torVisited b l = w := Finset.eq_of_subset_of_card_le hlw (by omega)
    exact Finset.mem_image.mpr ⟨(b, ⟨l, hl⟩), Finset.mem_univ _, heq⟩
  calc ((Finset.univ : Finset (Finset (Block d ν))).filter fun w => TorConn w ∧ w.card = k).card
      ≤ (Finset.univ.image walk).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Block d ν × List.Vector (Fin d → Fin 3) (2 * (k - 1)))).card :=
        Finset.card_image_le
    _ = ν ^ d * (3 ^ d) ^ (2 * (k - 1)) := by
        simp [Fintype.card_prod, Fintype.card_pi, ZMod.card, card_vector]
    _ ≤ ν ^ d * (3 ^ d) ^ (2 * k) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) (by omega))
    _ = ν ^ d * (9 ^ d) ^ k := by
        congr 1
        rw [pow_mul, ← pow_mul 3 d 2, mul_comm d 2, pow_mul 3 2 d]
        norm_num

/-! ## Minimum diameter of a wall and Lemma 3.5 (Hidden walls) -/

/-- Every component of `Z = {siteType lbl R = 0}` has diameter at least `2` when `2 ≤ R` and `1 ≤ d`. -/
lemma wall_min_diam [NeZero ν] (hd : 1 ≤ d) (lbl : Block d ν → Fin 3) {R : ℕ} (hR : 2 ≤ R)
    {w : Set (Site d)} (hw : IsComp {s | siteType lbl R s = 0} w) :
    w ∉ SmallShape d 1 := by
  rintro ⟨_, hdiam⟩
  obtain ⟨s, hsZ, rfl⟩ := hw
  have hst : siteType lbl R s = 0 := hsZ
  have hnot0 : ¬ ∀ b, torDist b (torProj ν s) ≤ R → lbl b = 0 := by
    intro h; unfold siteType at hst; rw [if_pos h] at hst; omega
  have hnot1 : ¬ ∀ b, torDist b (torProj ν s) ≤ R → lbl b = 1 := by
    intro h; unfold siteType at hst; rw [if_neg hnot0, if_pos h] at hst; omega
  push Not at hnot0 hnot1
  obtain ⟨b₀, hb0_d, hb0_ne⟩ := hnot0
  obtain ⟨b₁, hb1_d, hb1_ne⟩ := hnot1
  -- Case 1: lbl (torProj ν s) = 2 → the entire 2-step line s, s+e, s+2e lies in Z!
  by_cases hs2 : lbl (torProj ν s) = 2
  · let e : Site d := Pi.single ⟨0, hd⟩ 1
    let s1 : Site d := s + e
    let s2 : Site d := s1 + e
    have hinZ : ∀ u : Site d, torDist (torProj ν s) (torProj ν u) ≤ R →
        siteType lbl R u = 0 := fun u hu => by
      unfold siteType
      have h0 : ¬ ∀ b, torDist b (torProj ν u) ≤ R → lbl b = 0 := fun h => by
        have := h (torProj ν s) hu; rw [hs2] at this; exact absurd this (by decide)
      have h1 : ¬ ∀ b, torDist b (torProj ν u) ≤ R → lbl b = 1 := fun h => by
        have := h (torProj ν s) hu; rw [hs2] at this; exact absurd this (by decide)
      rw [if_neg h0, if_neg h1]
    have hs1Z : s1 ∈ {x | siteType lbl R x = 0} := hinZ s1 ((torDist_proj_le s s1).trans
      (Finset.sup_le fun i _ => by simp only [s1, e, Pi.add_apply, Pi.single_apply]; split_ifs <;> omega))
    have hs2Z : s2 ∈ {x | siteType lbl R x = 0} := hinZ s2 ((torDist_proj_le s s2).trans
      (Finset.sup_le fun i _ => by simp only [s2, s1, e, Pi.add_apply, Pi.single_apply]; split_ifs <;> omega))
    have hnb1 : Nb s s1 := ⟨fun h => by have := congrFun h ⟨0, hd⟩; simp [s1, e] at this,
      fun i => by simp only [s1, e, Pi.add_apply, Pi.single_apply]; split_ifs <;> norm_num⟩
    have hnb2 : Nb s1 s2 := ⟨fun h => by have := congrFun h ⟨0, hd⟩; simp [s2, e] at this,
      fun i => by simp only [s2, e, Pi.add_apply, Pi.single_apply]; split_ifs <;> norm_num⟩
    have hc2 : Conn {x | siteType lbl R x = 0} s s2 :=
      ((Conn.refl hsZ).step hnb1 hs1Z).step hnb2 hs2Z
    have hle := hdiam s (Conn.refl hsZ) s2 hc2 ⟨0, hd⟩
    simp only [s2, s1, e, Pi.add_apply, Pi.single_eq_same] at hle
    omega
  · -- Case 2: lbl (torProj ν s) ∈ {0, 1}, so pick b ≠ lbl (torProj ν s) with torDist b (torProj ν s) ≤ R!
    have hex_b : ∃ b : Block d ν, torDist b (torProj ν s) ≤ R ∧ lbl b ≠ lbl (torProj ν s) := by
      generalize hlbl : lbl (torProj ν s) = v
      fin_cases v
      · exact ⟨b₀, hb0_d, hb0_ne⟩
      · exact ⟨b₁, hb1_d, hb1_ne⟩
      · exact absurd hlbl hs2
    obtain ⟨b, hb_d, hb_ne⟩ := hex_b
    obtain ⟨t, htproj, htdist⟩ := exists_lift_dist s b
    have hst_ne : s ≠ t := fun h => hb_ne (by rw [← htproj, ← h])
    have hst_bd : ∀ i, (t i - s i).natAbs ≤ R := fun i => by
      rw [htdist i]; exact (torDist_le_iff.mp hb_d i)
    have hboxZ : ∀ u : Site d, (∀ i, min (s i) (t i) ≤ u i ∧ u i ≤ max (s i) (t i)) →
        u ∈ {x | siteType lbl R x = 0} := by
      intro u hu
      have hus : torDist (torProj ν s) (torProj ν u) ≤ R :=
        (torDist_proj_le s u).trans (Finset.sup_le fun i _ => by
          have := hu i; have := hst_bd i; omega)
      have hut : torDist (torProj ν t) (torProj ν u) ≤ R :=
        (torDist_proj_le t u).trans (Finset.sup_le fun i _ => by
          have := hu i; have := hst_bd i; omega)
      change siteType lbl R u = 0
      unfold siteType
      have hnot_all : ∀ f : Fin 3, ¬ ∀ c, torDist c (torProj ν u) ≤ R → lbl c = f := fun f h =>
        hb_ne (by rw [← htproj, h (torProj ν t) hut, h (torProj ν s) hus])
      rw [ite_eq_right (hnot_all 0), ite_eq_right (hnot_all 1)]
    have hconn_st : Conn {x | siteType lbl R x = 0} s t := conn_box' hboxZ
    by_cases hfar : ∃ i : Fin d, 2 ≤ (t i - s i).natAbs
    · obtain ⟨i, hi⟩ := hfar
      have := hdiam s (Conn.refl hsZ) t hconn_st i
      omega
    · push Not at hfar
      let u : Site d := fun i => 2 * s i - t i
      have hu_s : ∀ i, (u i - s i).natAbs ≤ 1 := fun i => by
        have := hfar i; simp only [u]; omega
      have hu_t : ∀ i, (u i - t i).natAbs ≤ 2 := fun i => by
        have := hfar i; simp only [u]; omega
      have huZ : u ∈ {x | siteType lbl R x = 0} := by
        have hus : torDist (torProj ν s) (torProj ν u) ≤ R :=
          (torDist_proj_le s u).trans (Finset.sup_le fun i _ => by have := hu_s i; omega)
        have hut : torDist (torProj ν t) (torProj ν u) ≤ R :=
          (torDist_proj_le t u).trans (Finset.sup_le fun i _ => by have := hu_t i; omega)
        change siteType lbl R u = 0
        unfold siteType
        have hnot_all : ∀ f : Fin 3, ¬ ∀ c, torDist c (torProj ν u) ≤ R → lbl c = f := fun f h =>
          hb_ne (by rw [← htproj, h (torProj ν t) hut, h (torProj ν s) hus])
        rw [ite_eq_right (hnot_all 0), ite_eq_right (hnot_all 1)]
      have hnb_su : Nb s u := ⟨fun h => hst_ne (funext fun i => by
        have := congrFun h i; simp only [u] at this; omega),
        fun i => by have := hu_s i; rw [abs_le]; omega⟩
      have hconn_su : Conn {x | siteType lbl R x = 0} s u := (Conn.refl hsZ).step hnb_su huZ
      obtain ⟨i, hi⟩ : ∃ i : Fin d, s i ≠ t i := by
        by_contra! hall; exact hst_ne (funext hall)
      have hle := hdiam u hconn_su t hconn_st i
      simp only [u] at hle
      omega

/-- **Lemma 3.5 (pointwise hidden-volume bound)**:
`|torHidden lbl R N| ≤ ∑ m ∈ Icc 2 N, (2*m + 1)^d * |torVisWall lbl R (m - 1)|`. -/
theorem tor_hidden_card_le [NeZero ν] (hd : 1 ≤ d) (lbl : Block d ν → Fin 3)
    {R : ℕ} (hR : 2 ≤ R) (N : ℕ) :
    (torHidden lbl R N).card ≤
      ∑ m ∈ Finset.Icc 2 N, (2 * m + 1) ^ d * (torVisWall lbl R (m - 1)).card := by
  classical
  set Z : Set (Site d) := {s | siteType lbl R s = 0}
  let ball (m : ℕ) (c : Block d ν) : Finset (Block d ν) :=
    Finset.univ.filter fun b => torDist b c ≤ m
  have hball_card (m : ℕ) (c : Block d ν) : (ball m c).card ≤ (2 * m + 1) ^ d := by
    let f : Site d → Block d ν := fun s => c + torProj ν s
    have hsub : ball m c ⊆ (Glue.radiusSet d m).image f := by
      intro b hb
      have hdb := (Finset.mem_filter.mp hb).2
      obtain ⟨t, htproj, htdist⟩ := exists_lift_dist (torLift c) b
      refine Finset.mem_image.mpr ⟨t - torLift c, ?_, ?_⟩
      · rw [Glue.mem_radius]
        intro a
        have h1 := htdist a; rw [torProj_torLift] at h1
        have h2 := torDist_le_iff.mp hdb a
        have hsym : torCoord (b a - c a) = torCoord (c a - b a) := by rw [← neg_sub, torCoord_neg]
        simp only [Pi.sub_apply]; rw [abs_le]; omega
      · funext a
        have := congrFun htproj a
        simp only [f, torProj, Pi.add_apply, Pi.sub_apply] at this ⊢
        rw [← this]; simp [torLift]
    calc (ball m c).card ≤ ((Glue.radiusSet d m).image f).card := Finset.card_le_card hsub
      _ ≤ (Glue.radiusSet d m).card := Finset.card_image_le
      _ = (2 * m + 1) ^ d := by
          simp only [Glue.radiusSet, Pi.card_Icc, Int.card_Icc, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin]
          congr 1; omega
  have hcover : torHidden lbl R N ⊆
      (Finset.Icc 2 N).biUnion fun m => (torVisWall lbl R (m - 1)).biUnion (ball m) := by
    intro b hb
    have hbH := (mem_torHidden_iff lbl R N (torLift b)).mp (by rwa [torProj_torLift])
    obtain ⟨w, hw_comp, hw_fin, hw_small, hbh⟩ := hbH
    -- Choose the smallest m ≤ N such that w ∈ SmallShape d m
    have hex : ∃ m, w ∈ SmallShape d m := ⟨N, hw_small⟩
    let m : ℕ := Nat.find hex
    have hm_in : w ∈ SmallShape d m := Nat.find_spec hex
    have hm_le : m ≤ N := Nat.find_min' hex hw_small
    have hm_ge2 : 2 ≤ m := by
      by_contra! hlt
      have hm1 : w ∈ SmallShape d 1 := ⟨hw_fin, fun x hx y hy i => (hm_in.2 x hx y hy i).trans (by omega)⟩
      exact wall_min_diam hd lbl hR hw_comp hm1
    have hm_not : w ∉ SmallShape d (m - 1) := Nat.find_min hex (by omega)
    -- Every x ∈ w has torProj ν x ∈ torVisWall lbl R (m - 1)
    obtain ⟨x, hx⟩ := hw_comp.isConn.1
    have hx_notH : x ∉ hidden Z (SmallShape d (m - 1)) := by
      rintro ⟨v, hv_comp, hv_fin, hv_small, hxv⟩
      have hw_sub : w ⊆ hull v := hv_comp.sub_hull_of_mem hw_comp hx hxv
      -- v ∈ SmallShape d (m - 1) implies w ⊆ hull v has diam ≤ m - 1, contradicting hm_not!
      have hdiam_w : ∀ p ∈ w, ∀ q ∈ w, ∀ i, (p i - q i).natAbs ≤ m - 1 := by
        intro p hp q hq i
        have hex_box : ∀ j : Fin d, ∃ lo hi : ℤ,
            (∀ z ∈ v, lo ≤ z j ∧ z j ≤ hi) ∧ (hi - lo).natAbs ≤ m - 1 := by
          intro j
          obtain ⟨aj, haj, haj_min⟩ := hv_fin.exists_minimalFor (fun z : Site d => z j) v hv_comp.isConn.1
          obtain ⟨bj, hbj, hbj_max⟩ := hv_fin.exists_maximalFor (fun z : Site d => z j) v hv_comp.isConn.1
          refine ⟨aj j, bj j, fun z hz => ⟨?_, ?_⟩, ?_⟩
          · rcases le_total (aj j) (z j) with h | h
            · exact h
            · exact haj_min hz h
          · rcases le_total (z j) (bj j) with h | h
            · exact h
            · exact hbj_max hz h
          · have := hv_small.2 bj hbj aj haj j; omega
        choose lo hi hbox hgap using hex_box
        have hsub_box := hull_sub_Icc (m := lo) (M := hi)
          (fun z hz => ⟨fun j => (hbox j z hz).1, fun j => (hbox j z hz).2⟩)
        have hp_in := hsub_box (hw_sub hp)
        have hq_in := hsub_box (hw_sub hq)
        have h1 : lo i ≤ p i := hp_in.1 i; have h2 : p i ≤ hi i := hp_in.2 i
        have h3 : lo i ≤ q i := hq_in.1 i; have h4 : q i ≤ hi i := hq_in.2 i
        have h5 : (hi i - lo i).natAbs ≤ m - 1 := hgap i
        omega
      exact hm_not ⟨hw_fin, hdiam_w⟩
    have hx_vis : torProj ν x ∈ torVisWall lbl R (m - 1) :=
      (mem_torVisWall_iff lbl R (m - 1) x).mpr ⟨hw_comp.sub hx, hx_notH⟩
    have hdist_bx : torDist b (torProj ν x) ≤ m := by
      rw [← torProj_torLift b]
      refine (torDist_proj_le (torLift b) x).trans (Finset.sup_le fun i _ => ?_)
      have hbox : w ⊆ Set.Icc (fun j => x j - (m : ℤ)) (fun j => x j + (m : ℤ)) :=
        fun z hz => ⟨fun j => by have := hm_in.2 x hx z hz j; dsimp only; omega,
          fun j => by have := hm_in.2 x hx z hz j; dsimp only; omega⟩
      have hb_in := hull_sub_Icc hbox hbh
      have h1 : x i - (m : ℤ) ≤ torLift b i := hb_in.1 i
      have h2 : torLift b i ≤ x i + (m : ℤ) := hb_in.2 i
      omega
    exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm_ge2, hm_le⟩,
      Finset.mem_biUnion.mpr ⟨torProj ν x, hx_vis,
        Finset.mem_filter.mpr ⟨Finset.mem_univ b, hdist_bx⟩⟩⟩
  calc (torHidden lbl R N).card
      ≤ ((Finset.Icc 2 N).biUnion fun m => (torVisWall lbl R (m - 1)).biUnion (ball m)).card :=
        Finset.card_le_card hcover
    _ ≤ ∑ m ∈ Finset.Icc 2 N, ((torVisWall lbl R (m - 1)).biUnion (ball m)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ m ∈ Finset.Icc 2 N, ∑ c ∈ torVisWall lbl R (m - 1), (ball m c).card :=
        Finset.sum_le_sum fun m _ => Finset.card_biUnion_le
    _ ≤ ∑ m ∈ Finset.Icc 2 N, ∑ _c ∈ torVisWall lbl R (m - 1), (2 * m + 1) ^ d :=
        Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun c _ => hball_card m c
    _ = ∑ m ∈ Finset.Icc 2 N, (2 * m + 1) ^ d * (torVisWall lbl R (m - 1)).card := by
        refine Finset.sum_congr rfl fun m _ => by simp [mul_comm]

/-! ## Classical Shannon entropy lemmas for Lemma 3.11 -/

/-- Binary entropy bound: `-p log p - (1-p) log(1-p) ≤ p (1 + log(1/p))` for `p ∈ [0, 1]`. -/
lemma bin_entropy_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Real.negMulLog p + Real.negMulLog (1 - p) ≤
      if p = 0 then 0 else p * (1 + Real.log (1 / p)) := by
  by_cases hz : p = 0
  · simp [hz]
  rw [if_neg hz]
  have hp : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hz)
  have h1 : Real.negMulLog p = p * Real.log (1 / p) := by
    rw [Real.negMulLog, one_div, Real.log_inv]; ring
  have h2 : Real.negMulLog (1 - p) ≤ p := by
    rcases eq_or_lt_of_le hp1 with rfl | hlt
    · simp
    · have hpos : 0 < 1 - p := by linarith
      have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
      rw [Real.log_inv] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
      have heq : (1 - p) * ((1 - p)⁻¹ - 1) = p := by field_simp; ring
      rw [Real.negMulLog]
      linarith
  linarith

/-- Monotonicity of `p ↦ p * (1 + log(1/p))` on `(0, 1]`. -/
lemma entropy_env_mono {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq1 : q ≤ 1) :
    p * (1 + Real.log (1 / p)) ≤ q * (1 + Real.log (1 / q)) := by
  let f : ℝ → ℝ := fun t => t * (1 - Real.log t)
  have hf_eq : ∀ t > 0, t * (1 + Real.log (1 / t)) = f t := fun t _ => by
    simp only [f, one_div, Real.log_inv]; ring
  rw [hf_eq p hp, hf_eq q (hp.trans_le hpq)]
  have hdiff : ∀ t ∈ Icc p q, HasDerivAt f (-Real.log t) t := fun t ht => by
    have ht0 : 0 < t := lt_of_lt_of_le hp ht.1
    have h1 : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
    have h2 : HasDerivAt (fun x : ℝ => 1 - Real.log x) (-(t⁻¹)) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_log ht0.ne') using 1
      ring
    have h3 := h1.mul h2
    have hval : 1 * (1 - Real.log t) + t * -(t⁻¹) = -Real.log t := by
      rw [one_mul, mul_neg, mul_inv_cancel₀ ht0.ne']; ring
    rwa [hval] at h3
  have hmono : MonotoneOn f (Icc p q) := monotoneOn_of_deriv_nonneg (convex_Icc p q)
    (fun t ht => (hdiff t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hdiff t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      have ht' := interior_subset ht
      rw [(hdiff t ht').deriv]
      have ht1 : t ≤ 1 := ht'.2.trans hq1
      have ht0 : 0 < t := lt_of_lt_of_le hp ht'.1
      linarith [Real.log_nonpos ht0.le ht1])
  exact hmono (left_mem_Icc.mpr hpq) (right_mem_Icc.mpr hpq) hpq

/-- Classical subadditivity / chain-rule bound for finite laws:
if `f : α → β` is a deterministic function of `α`, and each fiber `{a | f a = b}` has size
at most `M b` (with `1 ≤ M b`), then
`∑ a, negMulLog (w a) ≤ ∑ b, negMulLog (∑_{f a = b} w a) + ∑ b, (∑_{f a = b} w a) * log (M b)`. -/
lemma entropy_fiber_bound {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (f : α → β) (M : β → ℝ)
    (hM : ∀ b, ((Finset.univ.filter fun a => f a = b).card : ℝ) ≤ M b) (hMpos : ∀ b, 0 < M b) :
    ∑ a, Real.negMulLog (w a) ≤
      ∑ b, Real.negMulLog (∑ a ∈ Finset.univ.filter (fun a => f a = b), w a) +
      ∑ b, (∑ a ∈ Finset.univ.filter (fun a => f a = b), w a) * Real.log (M b) := by
  have hpart : ∑ a : α, Real.negMulLog (w a) =
      ∑ b : β, ∑ a ∈ Finset.univ.filter (fun a => f a = b), Real.negMulLog (w a) := by
    rw [← Finset.sum_biUnion (fun b₁ _ b₂ _ hne => Finset.disjoint_filter.mpr fun _ _ h1 h2 =>
      hne (h1.symm.trans h2))]
    refine Finset.sum_congr (by ext a; simp) fun _ _ => rfl
  rw [hpart, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ => ?_
  set s := Finset.univ.filter (fun a => f a = b)
  set P := ∑ a ∈ s, w a
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun a _ => hw a
  rcases hP0.eq_or_lt with hPz | hPpos
  · have hzero : ∀ a ∈ s, w a = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hw a).mp hPz.symm
    rw [← hPz, Real.negMulLog_zero, zero_mul, add_zero]
    exact le_of_eq (Finset.sum_eq_zero fun a ha => by rw [hzero a ha, Real.negMulLog_zero])
  · -- Normalize q a = w a / P on s; apply Jensen / entropy_term!
    have hterm : ∀ a ∈ s, Real.negMulLog (w a) ≤
        w a * Real.log (M b) + P * ((M b)⁻¹ - w a / P) + (w a / P) * Real.negMulLog P := by
      intro a ha
      rcases (hw a).eq_or_lt with haz | hapos
      · rw [← haz, Real.negMulLog_zero, zero_mul, zero_div, sub_zero, zero_mul, add_zero, zero_add]
        exact mul_nonneg hPpos.le (inv_pos.mpr (hMpos b)).le
      · have hqpos : 0 < w a / P := div_pos hapos hPpos
        have hent := Mixture.entropy_term hqpos (hMpos b)
        have hmul := mul_le_mul_of_nonneg_left hent hPpos.le
        have hident : Real.negMulLog (w a) = P * Real.negMulLog (w a / P) + (w a / P) * Real.negMulLog P := by
          conv_lhs => rw [show w a = P * (w a / P) by field_simp [hPpos.ne']]
          rw [Real.negMulLog_mul]
          ring
        rw [hident]
        have hrew : P * (w a / P * Real.log (M b) + ((M b)⁻¹ - w a / P)) =
            w a * Real.log (M b) + P * ((M b)⁻¹ - w a / P) := by
          field_simp [hPpos.ne']
        linarith
    calc ∑ a ∈ s, Real.negMulLog (w a)
        ≤ ∑ a ∈ s, (w a * Real.log (M b) + P * ((M b)⁻¹ - w a / P) + (w a / P) * Real.negMulLog P) :=
          Finset.sum_le_sum hterm
      _ = P * Real.log (M b) + P * ((s.card : ℝ) * (M b)⁻¹ - 1) + Real.negMulLog P := by
          have hsum_div : ∑ a ∈ s, w a / P = 1 := by
            rw [← Finset.sum_div, div_self hPpos.ne']
          simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
            Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsum_div]
          ring
      _ ≤ Real.negMulLog P + P * Real.log (M b) := by
          have h1 : (s.card : ℝ) * (M b)⁻¹ ≤ 1 := by
            rw [← div_eq_mul_inv, div_le_one (hMpos b)]
            exact hM b
          have h2 : P * ((s.card : ℝ) * (M b)⁻¹ - 1) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hPpos.le (by linarith)
          linarith

/-- Classical subadditivity of Shannon entropy for a finite tuple of binary indicators:
`H(X_1, ..., X_m) ≤ ∑ i, H(X_i)`. -/
lemma entropy_prod_le {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (htot : ∑ a, w a = 1)
    (X : α → ι → Bool) (hinj : Function.Injective X) :
    ∑ a, Real.negMulLog (w a) ≤
      ∑ i : ι, (Real.negMulLog (∑ a ∈ Finset.univ.filter (fun a => X a i = true), w a) +
                Real.negMulLog (∑ a ∈ Finset.univ.filter (fun a => X a i = false), w a)) := by
  classical
  -- Prove by Gibbs inequality: ∑ a, w a * log(∏ i, p_i(X a i) / w a) ≤ 0!
  let p : ι → Bool → ℝ := fun i b => ∑ a ∈ Finset.univ.filter (fun a => X a i = b), w a
  have hp_nn (i : ι) (b : Bool) : 0 ≤ p i b := Finset.sum_nonneg fun a _ => hw a
  have hprod_sum : ∑ f : ι → Bool, ∏ i : ι, p i (f i) = 1 := by
    rw [← Fintype.prod_sum (fun i b => p i b)]
    refine Finset.prod_eq_one fun i _ => ?_
    simp only [Fintype.sum_bool, p]
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by simp [h1] at h2)]
    convert htot
    ext a; simp
  -- Every a with w a > 0 has p i (X a i) ≥ w a > 0
  have hge (a : α) (i : ι) : w a ≤ p i (X a i) :=
    Finset.single_le_sum (fun x _ => hw x) (Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩)
  have hstep (a : α) : Real.negMulLog (w a) - (∏ i : ι, p i (X a i) - w a) ≤
      ∑ i : ι, -(w a * Real.log (p i (X a i))) := by
    rcases (hw a).eq_or_lt with haz | hapos
    · rw [← haz, Real.negMulLog_zero]
      simp only [zero_mul, neg_zero, Finset.sum_const_zero, sub_zero]
      have : 0 ≤ ∏ i : ι, p i (X a i) := Finset.prod_nonneg fun i _ => hp_nn i _
      linarith
    · have hp_pos (i : ι) : 0 < p i (X a i) := hapos.trans_le (hge a i)
      have hprod_pos : 0 < ∏ i : ι, p i (X a i) := Finset.prod_pos fun i _ => hp_pos i
      have hlog := Real.log_le_sub_one_of_pos (div_pos hprod_pos hapos)
      rw [Real.log_div hprod_pos.ne' hapos.ne', Real.log_prod fun i _ => (hp_pos i).ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hapos.le
      have heq : w a * ((∏ i : ι, p i (X a i)) / w a - 1) = (∏ i : ι, p i (X a i)) - w a := by
        field_simp
      rw [heq, mul_sub, Finset.mul_sum] at hmul
      rw [Real.negMulLog, Finset.sum_neg_distrib]
      linarith
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hstep a
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, htot] at hsum
  have hinj_sum : ∑ a : α, ∏ i : ι, p i (X a i) ≤ 1 := by
    rw [← hprod_sum]
    have h1 : ∑ a : α, ∏ i : ι, p i (X a i) = ∑ f ∈ Finset.univ.image X, ∏ i : ι, p i (f i) :=
      (Finset.sum_image (f := fun g : ι → Bool => ∏ i : ι, p i (g i)) (fun x _ y _ h => hinj h)).symm
    rw [h1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun f _ _ =>
      Finset.prod_nonneg fun i _ => hp_nn i (f i)
  have hrhs : (∑ a : α, ∑ i : ι, -(w a * Real.log (p i (X a i)))) =
      ∑ i : ι, (Real.negMulLog (p i true) + Real.negMulLog (p i false)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpart : (Finset.univ : Finset α) =
        (Finset.univ.filter fun a => X a i = true) ∪ (Finset.univ.filter fun a => X a i = false) := by
      ext a; simp
    have hdisj : Disjoint (Finset.univ.filter fun a => X a i = true)
        (Finset.univ.filter fun a => X a i = false) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => by simp [h1] at h2
    rw [hpart, Finset.sum_union hdisj]
    have ht : ∑ a ∈ Finset.univ.filter (fun a => X a i = true), -(w a * Real.log (p i (X a i))) =
        Real.negMulLog (p i true) := by
      rw [Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2],
        Finset.sum_neg_distrib, ← Finset.sum_mul, Real.negMulLog]
      change -(p i true * Real.log (p i true)) = -p i true * Real.log (p i true)
      ring
    have hf : ∑ a ∈ Finset.univ.filter (fun a => X a i = false), -(w a * Real.log (p i (X a i))) =
        Real.negMulLog (p i false) := by
      rw [Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2],
        Finset.sum_neg_distrib, ← Finset.sum_mul, Real.negMulLog]
      change -(p i false * Real.log (p i false)) = -p i false * Real.log (p i false)
      ring
    rw [ht, hf]
  rw [hrhs] at hsum
  linarith

end QuantumVDW.TwoPhase
