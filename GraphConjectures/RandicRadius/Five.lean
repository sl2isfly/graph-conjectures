import GraphConjectures.RandicRadius.Low

/-!
# Step (6): the smallest degree (among vertices of degree at least two) is at least five
-/

open Finset SimpleGraph

namespace RandicRadius

variable {V : Type*} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}

theorem reach_isolated {K : SimpleGraph V} {a z : V} (hz : dg K z = 0) (h : K.Reachable a z) : a = z := by
  by_contra hne
  obtain ⟨w, hw, _⟩ := step h.symm (Ne.symm hne)
  have := dg_pos hw; omega

theorem exists_nbr_reach (hc : Conn G) {w : V} (hw : 0 < dg G w) :
    ∀ (n : ℕ) (a : V), 0 < dg G a → a ≠ w → G.dist a w = n →
      ∃ u, G.Adj w u ∧ (star G w (nb G w)).Reachable a u := by
  intro n
  induction n with
  | zero =>
    intro a ha haw hd
    exact absurd (((hc a w ha hw).dist_eq_zero_iff).1 hd) haw
  | succ n ih =>
    intro a ha haw hd
    obtain ⟨b, hb, hdb⟩ := step (hc a w ha hw) haw
    by_cases hbw : b = w
    · subst hbw; exact ⟨a, hb.symm, Reachable.refl _⟩
    · obtain ⟨u, hu, hr⟩ := ih b (dg_pos hb.symm) hbw (by omega)
      refine ⟨u, hu, Reachable.trans (Adj.reachable ?_) hr⟩
      exact ⟨hb, fun hh => haw hh.1, fun hh => hbw hh.1⟩

namespace Cex
variable {r : ℕ} {x : V}

/-- A vertex with a leaf is not a cut vertex (apart from the leaf). -/
theorem conn_after_leaf (h : Cex G r x) {w z : V} (hz : nb G z = {w}) : Conn (star G w (nb G w)) := by
  classical
  set K := star G w (nb G w) with hK
  set L := star G w {z} with hL
  have hzw := leaf_adj hz
  have hcL : Conn L := conn_leaf hz h.conn
  have hLG : L ≤ G := star_le _ _ _
  have hLadj : ∀ {a b}, L.Adj a b → a ≠ w → b ≠ w → K.Adj a b := fun hab h1 h2 =>
    ⟨hab.1, fun hh => h1 hh.1, fun hh => h2 hh.1⟩
  have hwalk : ∀ {a b : V} (p : L.Walk a b), w ∉ p.support → K.Reachable a b := by
    intro a b p
    induction p with
    | nil => exact fun _ => Reachable.refl _
    | cons ha q ih =>
      intro hw
      rw [Walk.support_cons, List.mem_cons, not_or] at hw
      have h2 : _ ≠ w := fun hh => hw.2 (by rw [← hh]; exact q.start_mem_support)
      exact (hLadj ha (Ne.symm hw.1) h2).reachable.trans (ih hw.2)
  have dist_cut : ∀ P y, 0 < dg L P → 0 < dg L y → y ≠ w → (P = w ∨ ¬ K.Reachable P y) →
      L.dist P w + 1 ≤ L.dist P y := by
    intro P y hP hy hyw hcase
    rcases hcase with rfl | hnr
    · rw [dist_self]
      exact (hcL P y hP hy).pos_dist_of_ne (Ne.symm hyw)
    · obtain ⟨p, hp⟩ := (hcL P y hP hy).exists_walk_length_eq_dist
      have hw : w ∈ p.support := by
        by_contra hcon; exact hnr (hwalk p hcon)
      have h1 : p.length = (p.takeUntil w hw).length + (p.dropUntil w hw).length := by
        rw [← Walk.length_append, Walk.take_spec]
      have h2 := dist_le (p.takeUntil w hw)
      have h3 := dist_le (p.dropUntil w hw)
      have h4 := (p.dropUntil w hw).reachable.pos_dist_of_ne (Ne.symm hyw)
      omega
  have key : ∀ u u', G.Adj w u → G.Adj w u' → u ≠ z → u' ≠ z → K.Reachable u u' := by
    intro u u' hu hu' huz huz'
    by_contra hnr
    have hLb := h.leaf_not_big hz
    unfold Big at hLb
    push Not at hLb
    obtain ⟨P, Q, hPQ, hlt⟩ := hLb
    rw [← hL] at hPQ hlt
    have hPQr : P ≠ w → Q ≠ w → K.Reachable P Q := by
      intro h1 h2
      rcases hPQ with ⟨rfl, _⟩ | hPQ
      · exact Reachable.refl _
      · exact (hLadj hPQ h1 h2).reachable
    have choose : ∃ y, (G.Adj w y ∧ y ≠ z) ∧ (P = w ∨ ¬ K.Reachable P y) ∧ (Q = w ∨ ¬ K.Reachable Q y) := by
      by_cases h1 : (P ≠ w ∧ K.Reachable P u) ∨ (Q ≠ w ∧ K.Reachable Q u)
      · refine ⟨u', ⟨hu', huz'⟩, ?_, ?_⟩
        · by_contra hcon
          push Not at hcon
          rcases h1 with h1 | h1
          · exact hnr (h1.2.symm.trans hcon.2)
          · exact hnr (h1.2.symm.trans ((hPQr hcon.1 h1.1).symm.trans hcon.2))
        · by_contra hcon
          push Not at hcon
          rcases h1 with h1 | h1
          · exact hnr (h1.2.symm.trans ((hPQr h1.1 hcon.1).trans hcon.2))
          · exact hnr (h1.2.symm.trans hcon.2)
      · refine ⟨u, ⟨hu, huz⟩, ?_, ?_⟩
        · by_contra hcon; push Not at hcon; exact h1 (Or.inl hcon)
        · by_contra hcon; push Not at hcon; exact h1 (Or.inr hcon)
    obtain ⟨y, ⟨hy, hyz⟩, hyP, hyQ⟩ := choose
    have hyL : 0 < dg L y := by rw [hL, dg_leaf_other hyz hy.ne']; exact dg_pos hy.symm
    have hwL : 0 < dg L w := by rw [hL, dg_leaf_s hz]; have := h.two_le hz; omega
    have d1 := dist_cut P y hPQ.left hyL hy.ne' hyP
    have d2 := dist_cut Q y hPQ.right hyL hy.ne' hyQ
    have d3 := hlt y hyL
    have d4 : DC L P Q w + 2 ≤ DC L P Q y := by unfold DC; omega
    obtain ⟨y', hy', hr⟩ := h.big P Q (hPQ.mono hLG)
    by_cases hyz' : y' = z
    · subst hyz'
      have h1 := DC_step (a := P) (b := Q) hzw.symm
      have h2 := DC_mono hLG hcL hPQ hwL
      omega
    · have hyL' : 0 < dg L y' := by
        by_cases hyw : y' = w
        · rw [hyw]; exact hwL
        · rw [hL, dg_leaf_other hyz' hyw]; exact hy'
      have h1 := DC_mono hLG hcL hPQ hyL'
      have h2 := hlt y' hyL'
      omega
  intro a b ha hb
  have hw0 : 0 < dg G w := dg_pos hzw.symm
  have hKw : dg K w = 0 := dg_del_v w
  have hKz : dg K z = 0 := by rw [hK, dg_del_nb hzw.symm, leaf_dg hz]
  have hle : K ≤ G := star_le _ _ _
  have side : ∀ a, 0 < dg K a → ∃ u, G.Adj w u ∧ u ≠ z ∧ K.Reachable a u := by
    intro a ha
    have haw : a ≠ w := by rintro rfl; omega
    obtain ⟨u, hu, hr⟩ := exists_nbr_reach h.conn hw0 _ a (ha.trans_le (dg_mono hle a)) haw rfl
    refine ⟨u, hu, ?_, hr⟩
    rintro rfl
    have := reach_isolated hKz hr
    rw [this] at ha; omega
  obtain ⟨u, hu, huz, hau⟩ := side a ha
  obtain ⟨u', hu', huz', hbu⟩ := side b hb
  exact hau.trans ((key u u' hu hu' huz huz').trans hbu.symm)

theorem num_end {δ : ℕ} (hδ : δ = 3 ∨ δ = 4) {g : ℝ} (hg0 : 0 ≤ g) (hg : g ≤ gg δ) :
    1 / 2 ≤ gg δ + ((δ : ℝ) - 2) * (gg δ * g / 2) - (1 - gg δ) * g := by
  rcases hδ with rfl | rfl
  · have h3 : gg 3 ^ 2 = 1 / 3 := by rw [gg_sq]; norm_num
    have h4 := gg_nonneg 3
    have h5 := gg_le_one 3
    have h6 : gg 3 ≤ 2 / 3 := by nlinarith
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.2 hg) (by linarith : (0 : ℝ) ≤ 1 - 3 / 2 * gg 3)]
  · rw [gg4]; push_cast; linarith

/-- Step (6). -/
theorem five_le (h : Cex G r x) {w : V} (hm : MinCore G w) : 5 ≤ dg G w := by
  classical
  obtain ⟨z, hz⟩ := h.mincore_leaf hm
  have h3 := h.three_le_dg hz
  by_contra hcon
  have hδ : dg G w = 3 ∨ dg G w = 4 := by omega
  have hzw := leaf_adj hz
  have hzN : z ∈ nb G w := mem_nb.2 hzw.symm
  have hr3 := h.three_le
  have hr1 : ((r - 1 : ℕ) : ℝ) = r - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ r)]; ring
  have hU : ∀ u, G.Adj w u → u ≠ z → 2 ≤ dg G u := by
    intro u hu huz
    by_contra hcon2
    exact huz (h.one_leaf (leaf_of_dg_one (by have := dg_pos hu.symm; omega) hu) hz)
  have hUmin : ∀ u, G.Adj w u → u ≠ z → dg G w ≤ dg G u := fun u hu huz => hm.2 u (hU u hu huz)
  have hUcard : ((nb G w).erase z).card + 1 = dg G w := Finset.card_erase_add_one hzN
  obtain ⟨u₀, hu₀, humax⟩ := Finset.exists_max_image ((nb G w).erase z) (dg G)
    (Finset.card_pos.1 (by omega))
  rw [Finset.mem_erase, mem_nb] at hu₀
  have hu0d := hUmin u₀ hu₀.2 hu₀.1
  have hK := h.conn_after_leaf hz
  set K := star G w (nb G w) with hKdef
  have hKG : K ≤ G := star_le _ _ _
  have hKpos : ∀ y, 0 < dg G y → y ≠ w → y ≠ z → 0 < dg K y := by
    intro y hy hyw hyz
    by_cases h1 : G.Adj w y
    · rw [hKdef, dg_del_nb h1]; have := hU y h1 hyz; omega
    · rw [hKdef, dg_del_other h1 hyw]; exact hy
  have hlt := h.lt
  by_cases hL : ∃ u₁, G.Adj w u₁ ∧ u₁ ≠ z ∧ ∃ z₁, nb G z₁ = {u₁}
  · -- some neighbour has a leaf: delete `w` and `z`
    obtain ⟨u₁, hu₁, hu₁z, z₁, hz₁⟩ := hL
    have hz1w : z₁ ≠ w := by
      rintro rfl; rw [leaf_dg hz₁] at h3; omega
    have hz1N : ¬ G.Adj w z₁ := fun hh => by
      have : w ∈ nb G z₁ := mem_nb.2 hh.symm
      rw [hz₁, Finset.mem_singleton] at this
      exact hu₁.ne this
    have hzK : nb K z₁ = {u₁} := by
      rw [hKdef, nb_star_other (fun hh => hz1N (mem_nb.1 hh)) hz1w, hz₁]
    have hbig : Big K (r - 1) := by
      refine lemE h.big hKG hK hu₁.symm hzw.symm (fun y hy => ?_) hzK ?_
      · by_cases h1 : y = w
        · exact Or.inr (Or.inl h1)
        · by_cases h2 : y = z
          · exact Or.inr (Or.inr h2)
          · exact Or.inl (hKpos y hy h1 h2)
      · rw [hKdef, dg_del_nb hu₁]; have := hUmin u₁ hu₁ hu₁z; omega
    have hsz : sz K < sz G := sz_lt hKG (v := w) (by rw [hKdef, dg_del_v]; omega)
    have hI := h.ih K hsz hK (r - 1) hbig
    have hR : 1 / 2 + ee (dg G u₀) ≤ R G - R K := by
      rw [hKdef, R_del, ← Finset.add_sum_erase _ _ hzN]
      have hz0 : gg (dg G w) * gg (dg G z) - DD (dg G z) *
          ∑ y ∈ (nb G z).erase w, (gg (dg (star G w (nb G w)) y) + gg (dg G y)) / 2 = gg (dg G w) := by
        rw [hz, leaf_dg hz, gg_one]; simp
      rw [hz0]
      have hcard : ∀ u ∈ (nb G w).erase z,
          (((nb G w).filter fun y => 2 ≤ dg G y).erase u).card ≤ dg G w - 2 := by
        intro u hu
        have h1 : ((nb G w).filter fun y => 2 ≤ dg G y).erase u ⊆ ((nb G w).erase z).erase u := by
          refine Finset.erase_subset_erase _ fun y hy => ?_
          rw [Finset.mem_filter] at hy
          refine Finset.mem_erase.2 ⟨?_, hy.1⟩
          rintro rfl; rw [leaf_dg hz] at hy; omega
        have h2 := Finset.card_le_card h1
        rw [Finset.card_erase_of_mem hu] at h2
        omega
      have term : ∀ u ∈ (nb G w).erase z, gg (dg G w) * ee (dg G u) -
          DD (dg G u) * (lf G u * (1 - gg (dg G w)) + (dg G w - 2 : ℕ) * (DD (dg G w) / 2)) ≤
          gg (dg G w) * gg (dg G u) - DD (dg G u) *
            ∑ y ∈ (nb G u).erase w, (gg (dg (star G w (nb G w)) y) + gg (dg G y)) / 2 := by
        intro u hu
        have hu' := Finset.mem_erase.1 hu
        exact term_ge hm (Finset.Subset.refl _) hu'.2 (hU u (mem_nb.1 hu'.2) hu'.1) (hcard u hu)
      rcases hδ with hδ | hδ
      · have h1 : ∀ u ∈ (nb G w).erase z, ee (dg G u₀) * (√3 / 4 + √2 / 4 - √2 * √3 / 6) ≤
            gg (dg G w) * gg (dg G u) - DD (dg G u) *
              ∑ y ∈ (nb G u).erase w, (gg (dg (star G w (nb G w)) y) + gg (dg G y)) / 2 := by
          intro u hu
          have hu' := Finset.mem_erase.1 hu
          have a1 := term u hu
          have a2 := num_end3 (d := dg G u) (l := lf G u)
            (by have := hUmin u (mem_nb.1 hu'.2) hu'.1; omega) (h.lf_le_one u)
          have a3 := ee_anti (dg_pos (mem_nb.1 hu'.2).symm) (humax u hu)
          have a4 : 0 ≤ √3 / 4 + √2 / 4 - √2 * √3 / 6 := by
            have s2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
            have s3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
            have p2 : 0 < √(2 : ℝ) := by positivity
            have p3 : 0 < √(3 : ℝ) := by positivity
            have b1 : √(2 : ℝ) < 1.5 := by nlinarith
            nlinarith
          rw [hδ] at a1 ⊢
          rw [show 3 - 2 = 1 by rfl] at a1
          exact (mul_le_mul_of_nonneg_right a3 a4).trans (a2.trans a1)
        have h2 := Finset.sum_le_sum h1
        rw [Finset.sum_const, show ((nb G w).erase z).card = 2 by omega, nsmul_eq_mul] at h2
        have h4 := num_end3' (d := dg G u₀) (by omega)
        rw [hδ] at h2 ⊢
        push_cast at h2
        linarith
      · have h1 : ∀ u ∈ (nb G w).erase z, ee (dg G u₀) / 3 ≤
            gg (dg G w) * gg (dg G u) - DD (dg G u) *
              ∑ y ∈ (nb G u).erase w, (gg (dg (star G w (nb G w)) y) + gg (dg G y)) / 2 := by
          intro u hu
          have hu' := Finset.mem_erase.1 hu
          have a1 := term u hu
          have a2 := num_end4 (d := dg G u) (l := lf G u)
            (by have := hUmin u (mem_nb.1 hu'.2) hu'.1; omega) (h.lf_le_one u)
          have a3 := ee_anti (dg_pos (mem_nb.1 hu'.2).symm) (humax u hu)
          rw [hδ] at a1 ⊢
          rw [show 4 - 2 = 2 by rfl] at a1
          linarith
        have h2 := Finset.sum_le_sum h1
        rw [Finset.sum_const, show ((nb G w).erase z).card = 3 by omega, nsmul_eq_mul] at h2
        rw [hδ] at h2 ⊢
        rw [gg4] at h2 ⊢
        push_cast at h2
        linarith
    -- the maximum degree of `K`
    have hfin : ∃ y, 0 < dg K y ∧ √(dg G x : ℝ) - ee (dg G u₀) ≤ √(dg K y : ℝ) := by
      have hu0K := hKpos u₀ (dg_pos hu₀.2.symm) hu₀.2.ne' hu₀.1
      have caseN : dg G u₀ = dg G x → ∃ y, 0 < dg K y ∧ √(dg G x : ℝ) - ee (dg G u₀) ≤ √(dg K y : ℝ) := by
        intro hd
        refine ⟨u₀, hu0K, ?_⟩
        rw [hKdef, dg_del_nb hu₀.2, hd]; unfold ee; linarith
      by_cases hx : G.Adj w x
      · by_cases hxz : x = z
        · exfalso
          have h1 := h.max w
          rw [hxz, leaf_dg hz] at h1; omega
        · exact caseN (le_antisymm (h.max u₀) (humax x (Finset.mem_erase.2 ⟨hxz, mem_nb.2 hx⟩)))
      · by_cases hxw : x = w
        · refine caseN (le_antisymm (h.max u₀) ?_)
          rw [hxw]; exact hu0d
        · have hxz : x ≠ z := by rintro rfl; exact hx hzw.symm
          refine ⟨x, hKpos x h.pos hxw hxz, ?_⟩
          rw [hKdef, dg_del_other hx hxw]; linarith [ee_nonneg (dg G u₀)]
    obtain ⟨y, hy, hyd⟩ := hfin
    have h1 := hI y hy
    rw [hr1] at h1
    linarith
  · -- no neighbour has a leaf: keep only the edge to `u₀`
    push Not at hL
    set S := (nb G w).erase u₀ with hSdef
    have hSN : S ⊆ nb G w := Finset.erase_subset _ _
    have hScard : S.card + 1 = dg G w := Finset.card_erase_add_one (mem_nb.2 hu₀.2)
    have hH := nb_keep hu₀.2
    rw [← hSdef] at hH
    have hzS : z ∈ S := Finset.mem_erase.2 ⟨hu₀.1.symm, hzN⟩
    have hHz : dg (star G w S) z = 0 := by rw [dg_star_mem hSN hzS, leaf_dg hz]
    have hpos : ∀ y, 0 < dg G y → y ≠ w → y ≠ z → 0 < dg (star G w S) y := by
      intro y hy hyw hyz
      by_cases hyS : y ∈ S
      · rw [dg_star_mem hSN hyS]; have := hU y (mem_nb.1 (hSN hyS)) hyz; omega
      · rw [dg_star_other hyS hyw]; exact hy
    have hc : Conn (star G w S) := by
      refine conn_keep hu₀.2 hK (hU u₀ hu₀.2 hu₀.1) fun y hyw hy => ?_
      refine hKpos y (hy.trans_le (dg_mono (star_le _ _ _) y)) hyw ?_
      rintro rfl
      rw [← hSdef, hHz] at hy; omega
    have hbig : Big (star G w S) (r - 1) := by
      refine lemE h.big (star_le _ _ _) hc hu₀.2.symm hzw.symm (fun y hy => ?_) hH ?_
      · by_cases h1 : y = w
        · exact Or.inr (Or.inl h1)
        · by_cases h2 : y = z
          · exact Or.inr (Or.inr h2)
          · exact Or.inl (hpos y hy h1 h2)
      · rw [dg_keep_u hu₀.2]; omega
    have hsz : sz (star G w S) < sz G := sz_lt (star_le _ _ _) (v := w) (by rw [leaf_dg hH]; omega)
    have hR : 1 / 2 ≤ R G - R (star G w S) := by
      have h0 := R_star hSN
      rw [← Finset.add_sum_erase _ _ hzS] at h0
      have hz0 : gg (dg G w) * gg (dg G z) - DD (dg G z) *
          ∑ y ∈ (nb G z).erase w, (gg (dg (star G w S) y) + gg (dg G y)) / 2 = gg (dg G w) := by
        rw [hz, leaf_dg hz, gg_one]; simp
      rw [hz0] at h0
      have h1 : ∀ u ∈ S.erase z, gg (dg G w) * gg (dg G u₀) / 2 ≤ gg (dg G w) * gg (dg G u) -
          DD (dg G u) * ∑ y ∈ (nb G u).erase w, (gg (dg (star G w S) y) + gg (dg G y)) / 2 := by
        intro u hu
        have hu' := Finset.mem_erase.1 hu
        have huN := hSN hu'.2
        have huA := mem_nb.1 huN
        have hk : ((S.filter fun y => 2 ≤ dg G y).erase u).card ≤ dg G w - 1 := by
          have h2 := Finset.card_le_card
            ((Finset.erase_subset u _).trans (Finset.filter_subset (fun y => 2 ≤ dg G y) S))
          omega
        have a1 := term_ge hm hSN hu'.2 (hU u huA hu'.1) hk
        have a2 := num_c2 (k := dg G w - 1) hm.1 (hUmin u huA hu'.1) le_rfl
        have a3 : lf G u = 0 := by
          unfold lf
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro y hy hy1
          exact hL u huA hu'.1 y (leaf_of_dg_one hy1 (mem_nb.1 hy))
        rw [a3] at a1
        have a4 : gg (dg G u₀) ≤ gg (dg G u) :=
          gg_anti (dg_pos huA.symm) (humax u (Finset.mem_erase.2 ⟨hu'.1, huN⟩))
        have a5 := mul_le_mul_of_nonneg_left a4 (gg_nonneg (dg G w))
        push_cast at a1
        rw [zero_mul, zero_add] at a1
        linarith
      have h2 := Finset.sum_le_sum h1
      rw [Finset.sum_const, nsmul_eq_mul] at h2
      have h4 : nb G w \ S = {u₀} := by rw [← nb_star_center hSN, hH]
      have h5 : dg G w - S.card = 1 := by omega
      rw [h4, Finset.sum_singleton, h5, gg_one] at h0
      have h6 : ((S.erase z).card : ℝ) = dg G w - 2 := by
        have h7 : (S.erase z).card + 1 = S.card := Finset.card_erase_add_one hzS
        have : ((S.erase z).card : ℝ) + 2 = dg G w := by exact_mod_cast (by omega : (S.erase z).card + 2 = dg G w)
        linarith
      rw [h6] at h2
      have h8 := num_end hδ (gg_nonneg (dg G u₀)) (gg_anti (by omega) hu0d)
      linarith
    have hI := h.ih _ hsz hc (r - 1) hbig
    have hfin : ∃ y, 0 < dg (star G w S) y ∧ dg (star G w S) y = dg G x := by
      have hu0H := dg_keep_u hu₀.2
      rw [← hSdef] at hu0H
      have caseN : dg G u₀ = dg G x → ∃ y, 0 < dg (star G w S) y ∧ dg (star G w S) y = dg G x := by
        intro hd
        exact ⟨u₀, by rw [hu0H]; omega, by rw [hu0H, hd]⟩
      by_cases hx : x ∈ S
      · by_cases hxz : x = z
        · exfalso
          have h1 := h.max w
          rw [hxz, leaf_dg hz] at h1; omega
        · exact caseN (le_antisymm (h.max u₀) (humax x (Finset.mem_erase.2 ⟨hxz, hSN hx⟩)))
      · by_cases hxw : x = w
        · refine caseN (le_antisymm (h.max u₀) ?_)
          rw [hxw]; exact hu0d
        · exact ⟨x, by rw [dg_star_other hx hxw]; exact h.pos, dg_star_other hx hxw⟩
    obtain ⟨y, hy, hyd⟩ := hfin
    have h1 := hI y hy
    rw [hr1, hyd] at h1
    linarith

end Cex

end RandicRadius
