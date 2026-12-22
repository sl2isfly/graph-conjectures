import GraphConjectures.TreePath.Step2

/-! # The main inequality for trees -/

open Finset SimpleGraph

namespace TreePath

variable {V : Type*} [DecidableEq V]

theorem Rooted.between_mem (R : Rooted V) {u v w : V} (h : R.d u v + R.d v w = R.d u w) :
    v ∈ R.C u ∨ v ∈ R.C w := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  -- `v` itself is counted on the left but not on the right
  have a1 : (R.C u \ R.C w).card ≤ (R.C u \ R.C v).card + (R.C v \ R.C w).card - 1 := by
    have hsub : R.C u \ R.C w ⊆ (R.C u \ R.C v) ∪ ((R.C v \ R.C w).erase v) := by
      intro x hx
      rw [Finset.mem_sdiff] at hx
      by_cases hxv : x ∈ R.C v
      · refine Finset.mem_union_right _ (Finset.mem_erase.2 ⟨?_, Finset.mem_sdiff.2 ⟨hxv, hx.2⟩⟩)
        rintro rfl; exact h1 hx.1
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hx.1, hxv⟩)
    have h3 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h4 := Finset.card_erase_add_one (Finset.mem_sdiff.2 ⟨R.self_mem v, h2⟩)
    omega
  have a2 : (R.C w \ R.C u).card ≤ (R.C w \ R.C v).card + (R.C v \ R.C u).card := by
    refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
    intro x hx
    rw [Finset.mem_sdiff] at hx
    by_cases hxv : x ∈ R.C v
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hxv, hx.2⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hx.1, hxv⟩)
  have a3 : 0 < (R.C v \ R.C w).card := Finset.card_pos.2 ⟨v, Finset.mem_sdiff.2 ⟨R.self_mem v, h2⟩⟩
  unfold Rooted.d at h
  omega

variable [Fintype V] {T : SimpleGraph V}

/-- the transmission of `v` inside the vertex set `U` -/
noncomputable def TrU (T : SimpleGraph V) (U : Finset V) (v : V) : ℤ := ∑ w ∈ U, (T.dist v w : ℤ)

/-- `U` contains with two vertices all vertices between them. -/
def Convex (T : SimpleGraph V) (U : Finset V) : Prop :=
  ∀ u ∈ U, ∀ w ∈ U, ∀ v, T.dist u v + T.dist v w = T.dist u w → v ∈ U

theorem main (hT : T.IsTree) : ∀ (k : ℕ) (U X Y : Finset V), Convex T U → 2 * k ≤ U.card →
    X ⊆ U → Y ⊆ U → Disjoint X Y → X.card = k → Y.card = k →
    ∑ x ∈ X, TrU T U x - ∑ y ∈ Y, TrU T U y ≤ pathVal U.card k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro U X Y hconv hk2 hXU hYU hd hXk hYk
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · subst hk0
      rw [Finset.card_eq_zero] at hXk hYk
      subst hXk; subst hYk
      simp [pathVal]
    have hUne : U.Nonempty := by rw [← Finset.card_pos]; omega
    -- the root is a vertex of smallest transmission
    obtain ⟨c, hc, hcmin⟩ := Finset.exists_min_image U (TrU T U) hUne
    set R : Rooted V := rootedAt hT c with hR
    have hRc : R.c = c := rfl
    have hdist : ∀ u w, (T.dist u w : ℤ) = R.d u w := fun u w => by rw [dist_eq hT c u w]
    have hU : ∀ u ∈ U, R.C u ⊆ U := by
      intro u hu v hv
      have : v ∈ geo T c u := hv
      rw [mem_geo] at this
      exact hconv u hu c hc v this
    have hTr : ∀ u, TrU T U u = TrU T U c + R.f U u := by
      intro u
      have h1 := R.transmission U u
      unfold TrU Rooted.f
      have h2 : ∑ w ∈ U, (T.dist c w : ℤ) = ∑ w ∈ U, (R.d R.c w : ℤ) :=
        Finset.sum_congr rfl fun w _ => hdist c w
      rw [Finset.sum_congr rfl fun w _ => hdist u w, h2, ← h1]
      ring
    have hf : ∀ u ∈ U, 0 ≤ R.f U u := by
      intro u hu
      have h1 := hcmin u hu
      have h2 := hTr u
      linarith
    -- every branch contains at most half of the vertices
    have hs : ∀ v ∈ U, v ≠ c → 2 * R.s U v ≤ U.card := by
      intro v hv hvc
      obtain ⟨b, hb, hbc, hbC, hbtop⟩ := R.exists_child (u := v) hvc
      have h1 := hf b (hU v hv hb)
      have h2 : R.f U b = U.card - 2 * R.s U b := by
        unfold Rooted.f
        have : (R.C b).erase R.c = {b} := by
          rw [hbC]; ext x
          simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨p, q | q⟩
            · exact absurd q p
            · exact q
          · rintro rfl; exact ⟨hbc, Or.inr rfl⟩
        rw [this, Finset.sum_singleton]
      have h3 : R.s U v ≤ R.s U b := by
        unfold Rooted.s
        have : (U.filter fun w => v ∈ R.C w) ⊆ U.filter fun w => b ∈ R.C w := by
          intro w hw
          rw [Finset.mem_filter] at hw ⊢
          exact ⟨hw.1, R.trans hw.2 hb⟩
        exact_mod_cast Finset.card_le_card this
      linarith
    have hmono : ∀ u ∈ U, ∀ v ∈ R.C u, R.f U v ≤ R.f U u := by
      intro u hu v hv
      have h1 := R.f_sub (U := U) hv
      have h2 : 0 ≤ ∑ w ∈ R.C u \ R.C v, ((U.card : ℤ) - 2 * R.s U w) := by
        refine Finset.sum_nonneg fun w hw => ?_
        rw [Finset.mem_sdiff] at hw
        have hwc : w ≠ c := by rintro rfl; exact hw.2 (R.root_mem v)
        have := hs w (hU u hu hw.1) hwc
        linarith
      linarith
    have hsumTr : ∀ S : Finset V, ∑ x ∈ S, TrU T U x = S.card * TrU T U c + ∑ x ∈ S, R.f U x := by
      intro S
      rw [Finset.sum_congr rfl fun x _ => hTr x, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    obtain ⟨X₀, Y₀, hX0, hY0, hd0, hX0k, hY0k, hYcl, hXcl, hopt⟩ :=
      R.exists_opt hU (R.f U) hmono hXU hYU hd hXk hYk
    have hred : ∑ x ∈ X, TrU T U x - ∑ y ∈ Y, TrU T U y ≤ ∑ x ∈ X₀, TrU T U x - ∑ y ∈ Y₀, TrU T U y := by
      rw [hsumTr, hsumTr, hsumTr, hsumTr, hXk, hYk, hX0k, hY0k]; linarith
    refine hred.trans ?_
    obtain ⟨x₀, hx0⟩ : X₀.Nonempty := by rw [← Finset.card_pos]; omega
    have hcY : c ∈ Y₀ := by
      obtain ⟨y, hy⟩ : Y₀.Nonempty := by rw [← Finset.card_pos]; omega
      exact hYcl y hy (R.root_mem y)
    have hcX : c ∉ X₀ := fun h => Finset.disjoint_left.1 hd0 h hcY
    obtain ⟨b, hb, hbc, hbC, hbtop⟩ := R.exists_child (u := x₀) fun h => hcX (by rw [← hRc, ← h]; exact hx0)
    by_cases hone : ∀ x ∈ X₀, b ∈ R.C x
    · -- all of `X₀` lies in one branch
      set B : Finset V := U.filter fun w => b ∈ R.C w with hB
      have hbU : b ∈ U := hU x₀ (hX0 hx0) hb
      have hBcard : 2 * (B.card : ℤ) ≤ U.card := hs b hbU hbc
      have h1 : ∀ x ∈ X₀, R.f U x = ∑ v ∈ R.C x ∩ B, ((U.card : ℤ) - 2 * R.s B v) := by
        intro x hx
        unfold Rooted.f
        have e : (R.C x).erase R.c = R.C x ∩ B := by
          ext v
          rw [Finset.mem_erase, Finset.mem_inter, hB, Finset.mem_filter]
          constructor
          · rintro ⟨p, q⟩
            refine ⟨q, hU x (hX0 hx) q, ?_⟩
            rcases R.chain (hone x hx) q with h | h
            · exact h
            · rw [hbC, Finset.mem_insert, Finset.mem_singleton] at h
              rcases h with h | h
              · exact absurd h p
              · rw [h]; exact R.self_mem b
          · rintro ⟨p, _, r⟩
            refine ⟨fun hvc => ?_, p⟩
            rw [hvc, R.C_root, Finset.mem_singleton] at r
            exact hbc r
        rw [e]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hvB : b ∈ R.C v := by
          rw [Finset.mem_inter, hB, Finset.mem_filter] at hv; exact hv.2.2
        have : R.s U v = R.s B v := by
          unfold Rooted.s
          congr 2
          ext w
          rw [Finset.mem_filter, Finset.mem_filter, hB, Finset.mem_filter]
          constructor
          · rintro ⟨p, q⟩; exact ⟨⟨p, R.trans q hvB⟩, q⟩
          · rintro ⟨⟨p, _⟩, q⟩; exact ⟨p, q⟩
        rw [this]
      have h2 := R.branch k B X₀ U.card hX0k
        (fun x hx => Finset.mem_filter.2 ⟨hX0 hx, hone x hx⟩)
        (fun x hx v hv hxv => hXcl x hx v (Finset.mem_filter.1 hv).1 hxv)
        (fun _ => ⟨b, Finset.mem_filter.2 ⟨hbU, R.self_mem b⟩, fun v hv => (Finset.mem_filter.1 hv).2⟩)
        hBcard
      have h3 : brA U.card B.card k ≤ brA U.card (U.card / 2) k := brA_mono k (by omega)
      have h4 := brA_le_pathVal k U.card hk2
      have h5 : 0 ≤ ∑ y ∈ Y₀, R.f U y := Finset.sum_nonneg fun y hy => hf y (hY0 hy)
      rw [hsumTr, hsumTr, hX0k, hY0k, Finset.sum_congr rfl h1]
      linarith
    · -- `X₀` meets two branches
      push Not at hone
      obtain ⟨x₁, hx1, hbx1⟩ := hone
      have h0 : R.C x₀ ∩ R.C x₁ = {R.c} := by
        refine R.inter_eq_root fun w h1 h2 => ?_
        by_contra hwc
        exact hbx1 (R.trans h2 (hbtop w h1 hwc))
      obtain ⟨l, hl, l', hl', y, hy, y', hy', hll, hyy, hinter, hleaf, hleaf', hstep, -⟩ :=
        R.case2 hU hX0 hY0 hd0 hX0k hY0k hYcl hXcl hf hx0 hx1 h0
      have hk2' : 2 ≤ k := by
        rw [← hX0k]; exact Finset.one_lt_card.2 ⟨l, hl, l', hl', hll⟩
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
      set P : Finset V := R.C l ∪ R.C l' with hP
      set U' : Finset V := (U.erase l).erase l' with hU'
      set X' : Finset V := (X₀.erase l).erase l' with hX'
      set Y' : Finset V := (Y₀.erase y).erase y' with hY'
      have hlU := hX0 hl
      have hlU' := hX0 hl'
      have hl'e : l' ∈ U.erase l := Finset.mem_erase.2 ⟨hll.symm, hlU'⟩
      have hl'x : l' ∈ X₀.erase l := Finset.mem_erase.2 ⟨hll.symm, hl'⟩
      have hy'e : y' ∈ Y₀.erase y := Finset.mem_erase.2 ⟨fun h => hyy h.symm, hy'⟩
      have hUc : U'.card + 2 = U.card := by
        have h1 : (U.erase l).card + 1 = U.card := Finset.card_erase_add_one hlU
        have h2 : U'.card + 1 = (U.erase l).card := Finset.card_erase_add_one hl'e
        omega
      have hXc : X'.card = k' := by
        have h1 : (X₀.erase l).card + 1 = X₀.card := Finset.card_erase_add_one hl
        have h2 : X'.card + 1 = (X₀.erase l).card := Finset.card_erase_add_one hl'x
        omega
      have hYc : Y'.card = k' := by
        have h1 : (Y₀.erase y).card + 1 = Y₀.card := Finset.card_erase_add_one hy
        have h2 : Y'.card + 1 = (Y₀.erase y).card := Finset.card_erase_add_one hy'e
        omega
      have hconv' : Convex T U' := by
        intro u hu w hw v hv
        rw [hU', Finset.mem_erase, Finset.mem_erase] at hu hw ⊢
        have hvU := hconv u hu.2.2 w hw.2.2 v hv
        rw [dist_eq hT c, dist_eq hT c, dist_eq hT c] at hv
        have hb := R.between_mem hv
        refine ⟨?_, ?_, hvU⟩
        · rintro rfl
          rcases hb with h | h
          · exact hu.1 (hleaf' u hu.2.2 h)
          · exact hw.1 (hleaf' w hw.2.2 h)
        · rintro rfl
          rcases hb with h | h
          · exact hu.2.1 (hleaf u hu.2.2 h)
          · exact hw.2.1 (hleaf w hw.2.2 h)
      have hIH := ih k' (by omega) U' X' Y' hconv' (by omega)
        (fun x hx => by
          rw [hX', Finset.mem_erase, Finset.mem_erase] at hx
          exact Finset.mem_erase.2 ⟨hx.1, Finset.mem_erase.2 ⟨hx.2.1, hX0 hx.2.2⟩⟩)
        (fun v hv => by
          rw [hY', Finset.mem_erase, Finset.mem_erase] at hv
          refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, hY0 hv.2.2⟩⟩
          · rintro rfl; exact Finset.disjoint_left.1 hd0 hl' hv.2.2
          · rintro rfl; exact Finset.disjoint_left.1 hd0 hl hv.2.2)
        (by
          rw [Finset.disjoint_left]
          intro v h1 h2
          rw [hX', Finset.mem_erase, Finset.mem_erase] at h1
          rw [hY', Finset.mem_erase, Finset.mem_erase] at h2
          exact Finset.disjoint_left.1 hd0 h1.2.2 h2.2.2) hXc hYc
      -- transmissions in `U` and in `U'`
      set L : ℤ := (R.C l).card + (R.C l').card - 2 with hL
      have hTr' : ∀ v, TrU T U v = TrU T U' v + L + 2 * R.δ P v := by
        intro v
        have h1 := R.two_leaves hinter v
        unfold TrU
        rw [hU', ← Finset.add_sum_erase U _ hlU, ← Finset.add_sum_erase (U.erase l) _ hl'e, hdist v l, hdist v l']
        unfold Rooted.δ
        linarith
      have hsum' : ∀ S : Finset V, S.card = k' →
          ∑ v ∈ S, TrU T U v = ∑ v ∈ S, TrU T U' v + k' * L + 2 * ∑ v ∈ S, R.δ P v := by
        intro S hS
        rw [Finset.sum_congr rfl fun v _ => hTr' v, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_const, nsmul_eq_mul, hS, ← Finset.mul_sum]
      have e1 : ∑ x ∈ X₀, TrU T U x = TrU T U l + TrU T U l' + ∑ x ∈ X', TrU T U x := by
        rw [hX', ← Finset.add_sum_erase X₀ _ hl, ← Finset.add_sum_erase (X₀.erase l) _ hl'x]; ring
      have e2 : ∑ v ∈ Y₀, TrU T U v = TrU T U y + TrU T U y' + ∑ v ∈ Y', TrU T U v := by
        rw [hY', ← Finset.add_sum_erase Y₀ _ hy, ← Finset.add_sum_erase (Y₀.erase y) _ hy'e]; ring
      rw [e1, e2, hsum' X' hXc, hsum' Y' hYc, hTr l, hTr l', hTr y, hTr y']
      have hval : pathVal U.card (k' + 2) =
          stepVal U.card (U.card - ((k' + 2 : ℕ) : ℤ)) + pathVal U'.card k' := by
        have : U.card - 2 = U'.card := by omega
        simp only [pathVal, this]
        push_cast; rfl
      rw [hval]
      linarith

/-- The main inequality for the whole tree. -/
theorem sum_sub_sum_le (hT : T.IsTree) {k : ℕ} (hk : 2 * k ≤ Fintype.card V) {X Y : Finset V}
    (hd : Disjoint X Y) (hX : X.card = k) (hY : Y.card = k) :
    ∑ x ∈ X, ∑ w, (T.dist x w : ℤ) - ∑ y ∈ Y, ∑ w, (T.dist y w : ℤ) ≤ pathVal (Fintype.card V) k := by
  have := main hT k Finset.univ X Y (fun _ _ _ _ _ _ => Finset.mem_univ _)
    (by rw [Finset.card_univ]; exact hk) (Finset.subset_univ _) (Finset.subset_univ _) hd hX hY
  rw [Finset.card_univ] at this
  exact this

#print axioms sum_sub_sum_le

end TreePath
