import GraphConjectures.TreePath.Main

/-! # The path is the only extremal tree -/

open Finset SimpleGraph

namespace TreePath

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}

/-- If all vertices of a tree lie between two of them, the tree is a path. -/
theorem iso_path (hT : T.IsTree) {n : ℕ} (hn : Fintype.card V = n) {l l' : V}
    (h : ∀ v, T.dist l v + T.dist v l' = T.dist l l') : Nonempty (T ≃g pathGraph n) := by
  classical
  set R := rootedAt hT l' with hR
  have hmem : ∀ v, v ∈ R.C l := fun v => (mem_geo (T := T)).2 (h v)
  -- two vertices with their distances from `l`
  have hch : ∀ v w, T.dist v w + T.dist w l' = T.dist v l' ∨ T.dist w v + T.dist v l' = T.dist w l' := by
    intro v w
    rcases R.chain (hmem v) (hmem w) with h1 | h1
    · exact Or.inr ((mem_geo (T := T)).1 h1)
    · exact Or.inl ((mem_geo (T := T)).1 h1)
  have hinj : ∀ v w, T.dist l v = T.dist l w → v = w := by
    intro v w hvw
    have h1 := h v
    have h2 := h w
    rcases hch v w with h3 | h3
    · exact (hT.connected.dist_eq_zero_iff).1 (by omega)
    · exact ((hT.connected.dist_eq_zero_iff).1 (by omega : T.dist w v = 0)).symm
  have hcard : T.dist l l' + 1 = n := by
    have h1 := dist_eq hT l' l l'
    have h2 : R.C l = Finset.univ := Finset.eq_univ_iff_forall.2 hmem
    have h3 : R.C l' = {l'} := R.C_root
    have h4 : T.dist l l' = R.d l l' := h1
    unfold Rooted.d at h4
    rw [h2, h3] at h4
    have h5 : (Finset.univ \ {l'} : Finset V).card = n - 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hn, Finset.card_singleton]
    have h6 : (({l'} : Finset V) \ Finset.univ).card = 0 := by simp
    have h7 : 0 < n := by rw [← hn]; exact Fintype.card_pos_iff.2 ⟨l⟩
    omega
  let f : V → Fin n := fun v => ⟨T.dist l v, by have := h v; omega⟩
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun v w hvw => hinj v w (congrArg Fin.val hvw), by rw [hn, Fintype.card_fin]⟩
  refine ⟨⟨Equiv.ofBijective f hf, ?_⟩⟩
  intro v w
  simp only [Equiv.ofBijective_apply]
  rw [pathGraph_adj]
  simp only [f]
  have h1 := h v
  have h2 := h w
  constructor
  · intro hvw
    rw [← dist_eq_one_iff_adj]
    rcases hch v w with h3 | h3
    · omega
    · rw [dist_comm]; omega
  · intro hvw
    have := hT.dist_eq_dist_add_one_of_adj l hvw
    omega

/-- Everything we need about a root of smallest transmission. -/
theorem root_data (hT : T.IsTree) [Nonempty V] : ∃ R : Rooted V,
    (∀ u w, (T.dist u w : ℤ) = R.d u w) ∧
    (∀ u, Tr T u = Tr T R.c + R.f Finset.univ u) ∧ (∀ u, 0 ≤ R.f Finset.univ u) ∧
    (∀ v, v ≠ R.c → 2 * R.s Finset.univ v ≤ Fintype.card V) ∧
    (∀ u, ∀ v ∈ R.C u, R.f Finset.univ v ≤ R.f Finset.univ u) := by
  classical
  obtain ⟨c, -, hcmin⟩ := Finset.exists_min_image Finset.univ (Tr T) Finset.univ_nonempty
  set R : Rooted V := rootedAt hT c with hR
  have hdist : ∀ u w, (T.dist u w : ℤ) = R.d u w := fun u w => by rw [dist_eq hT c u w]
  have hTr : ∀ u, Tr T u = Tr T R.c + R.f Finset.univ u := by
    intro u
    have h1 := R.transmission Finset.univ u
    unfold Tr Rooted.f
    rw [Finset.sum_congr rfl fun w _ => hdist u w, Finset.sum_congr rfl fun w _ => hdist R.c w, ← h1]
    ring
  have hf : ∀ u, 0 ≤ R.f Finset.univ u := by
    intro u
    have h1 : Tr T R.c ≤ Tr T u := hcmin u (Finset.mem_univ u)
    have h2 := hTr u
    linarith
  have hs : ∀ v, v ≠ R.c → 2 * R.s Finset.univ v ≤ Fintype.card V := by
    intro v hvc
    obtain ⟨b, hb, hbc, hbC, -⟩ := R.exists_child hvc
    have h1 := hf b
    have h2 : R.f Finset.univ b = Fintype.card V - 2 * R.s Finset.univ b := by
      unfold Rooted.f
      have : (R.C b).erase R.c = {b} := by
        rw [hbC]; ext x
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨p, q | q⟩
          · exact absurd q p
          · exact q
        · rintro rfl; exact ⟨hbc, Or.inr rfl⟩
      rw [this, Finset.sum_singleton, Finset.card_univ]
    have h3 : R.s Finset.univ v ≤ R.s Finset.univ b := by
      unfold Rooted.s
      have : (Finset.univ.filter fun w => v ∈ R.C w) ⊆ Finset.univ.filter fun w => b ∈ R.C w := by
        intro w hw
        rw [Finset.mem_filter] at hw ⊢
        exact ⟨hw.1, R.trans hw.2 hb⟩
      exact_mod_cast Finset.card_le_card this
    linarith
  refine ⟨R, hdist, hTr, hf, hs, ?_⟩
  intro u v hv
  have h1 := R.f_sub (U := Finset.univ) hv
  have h2 : 0 ≤ ∑ w ∈ R.C u \ R.C v, (((Finset.univ : Finset V).card : ℤ) - 2 * R.s Finset.univ w) := by
    refine Finset.sum_nonneg fun w hw => ?_
    rw [Finset.mem_sdiff] at hw
    have hwc : w ≠ R.c := by rintro rfl; exact hw.2 (R.root_mem v)
    have := hs w hwc
    rw [Finset.card_univ]; linarith
  linarith

theorem two_pathVal {n : ℕ} : 2 * pathVal n 2 = (n : ℤ) * (n - 2) - ((n : ℤ) - 2) % 2 := by
  have h := two_stepVal n (n - 2)
  have e : pathVal n 2 = stepVal n (n - 2) := by
    simp only [pathVal]; push_cast; rw [add_zero]
  rw [e, h]; ring

theorem brA_lt_pathVal {n : ℕ} (hn : 4 ≤ n) : brA n (n / 2) 2 < pathVal n 2 := by
  have h := two_pathVal (n := n)
  have e1 : brA n (n / 2) 2 = brA n (n / 2) (1 + 1) := rfl
  have e2 : brA n (n / 2) 1 = brA n (n / 2) (0 + 1) := rfl
  rw [e1, brA_diff _ _ _ (by omega), e2, brA_diff _ _ _ (Nat.zero_le _), brA_zero]
  obtain ⟨m, hm⟩ : ∃ m, m = n / 2 := ⟨_, rfl⟩
  rw [← hm]
  rcases (by omega : (n : ℤ) = 2 * m ∨ (n : ℤ) = 2 * m + 1) with hz | hz
  · have e3 : ((n : ℤ) - 2) % 2 = 0 := by omega
    have hm2 : (2 : ℤ) ≤ m := by omega
    rw [e3, hz] at h
    rw [hz]; push_cast; nlinarith
  · have e3 : ((n : ℤ) - 2) % 2 = 1 := by omega
    have hm2 : (2 : ℤ) ≤ m := by omega
    rw [e3, hz] at h
    rw [hz]; push_cast; nlinarith

/-- Equality for `k = 2` forces a path. -/
theorem between_of_eq (hT : T.IsTree) (hn : 4 ≤ Fintype.card V) {X Y : Finset V} (hd : Disjoint X Y)
    (hX : X.card = 2) (hY : Y.card = 2)
    (heq : pathVal (Fintype.card V) 2 ≤ ∑ x ∈ X, Tr T x - ∑ y ∈ Y, Tr T y) :
    ∃ l l', ∀ v, T.dist l v + T.dist v l' = T.dist l l' := by
  classical
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨R, hdist, hTr, hf, hs, hmono⟩ := root_data hT
  have hsumTr : ∀ S : Finset V, ∑ x ∈ S, Tr T x = S.card * Tr T R.c + ∑ x ∈ S, R.f Finset.univ x := by
    intro S
    rw [Finset.sum_congr rfl fun x _ => hTr x, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hU : ∀ u ∈ (Finset.univ : Finset V), R.C u ⊆ Finset.univ := fun _ _ => Finset.subset_univ _
  obtain ⟨X₀, Y₀, hX0, hY0, hd0, hX0k, hY0k, hYcl, hXcl, hopt⟩ :=
    R.exists_opt hU (R.f Finset.univ) (fun u _ v hv => hmono u v hv)
      (Finset.subset_univ X) (Finset.subset_univ Y) hd hX hY
  have heq0 : pathVal (Fintype.card V) 2 ≤ ∑ x ∈ X₀, R.f Finset.univ x - ∑ y ∈ Y₀, R.f Finset.univ y := by
    rw [hsumTr, hsumTr, hX, hY] at heq; linarith
  obtain ⟨x₀, hx0⟩ : X₀.Nonempty := by rw [← Finset.card_pos]; omega
  have hcY : R.c ∈ Y₀ := by
    obtain ⟨y, hy⟩ : Y₀.Nonempty := by rw [← Finset.card_pos]; omega
    exact hYcl y hy (R.root_mem y)
  have hcX : R.c ∉ X₀ := fun h => Finset.disjoint_left.1 hd0 h hcY
  obtain ⟨b, hb, hbc, hbC, hbtop⟩ := R.exists_child (u := x₀) fun h => hcX (h ▸ hx0)
  by_cases hone : ∀ x ∈ X₀, b ∈ R.C x
  · -- one branch: the inequality is strict
    exfalso
    set B : Finset V := Finset.univ.filter fun w => b ∈ R.C w with hB
    have hBcard : 2 * (B.card : ℤ) ≤ Fintype.card V := hs b hbc
    have h1 : ∀ x ∈ X₀, R.f Finset.univ x = ∑ v ∈ R.C x ∩ B, ((Fintype.card V : ℤ) - 2 * R.s B v) := by
      intro x hx
      unfold Rooted.f
      have e : (R.C x).erase R.c = R.C x ∩ B := by
        ext v
        rw [Finset.mem_erase, Finset.mem_inter, hB, Finset.mem_filter]
        constructor
        · rintro ⟨p, q⟩
          refine ⟨q, Finset.mem_univ v, ?_⟩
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
      rw [e, Finset.card_univ]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hvB : b ∈ R.C v := by
        rw [Finset.mem_inter, hB, Finset.mem_filter] at hv; exact hv.2.2
      have : R.s Finset.univ v = R.s B v := by
        unfold Rooted.s
        congr 2
        ext w
        rw [Finset.mem_filter, Finset.mem_filter, hB, Finset.mem_filter]
        constructor
        · rintro ⟨p, q⟩; exact ⟨⟨p, R.trans q hvB⟩, q⟩
        · rintro ⟨⟨p, _⟩, q⟩; exact ⟨p, q⟩
      rw [this]
    have h2 := R.branch 2 B X₀ (Fintype.card V) hX0k
      (fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ x, hone x hx⟩)
      (fun x hx v _ hxv => hXcl x hx v (Finset.mem_univ v) hxv)
      (fun _ => ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ b, R.self_mem b⟩, fun v hv => (Finset.mem_filter.1 hv).2⟩)
      hBcard
    have h3 : brA (Fintype.card V) B.card 2 ≤ brA (Fintype.card V) (Fintype.card V / 2) 2 :=
      brA_mono 2 (by omega)
    have h4 := brA_lt_pathVal hn
    have h5 : 0 ≤ ∑ y ∈ Y₀, R.f Finset.univ y := Finset.sum_nonneg fun y _ => hf y
    rw [Finset.sum_congr rfl h1] at heq0
    linarith
  · push Not at hone
    obtain ⟨x₁, hx1, hbx1⟩ := hone
    have h0 : R.C x₀ ∩ R.C x₁ = {R.c} := by
      refine R.inter_eq_root fun w h1 h2 => ?_
      by_contra hwc
      exact hbx1 (R.trans h2 (hbtop w h1 hwc))
    obtain ⟨l, hl, l', hl', y, hy, y', hy', hll, hyy, hinter, -, -, -, hstep⟩ :=
      R.case2 hU hX0 hY0 hd0 hX0k hY0k hYcl hXcl (fun v _ => hf v) hx0 hx1 h0
    have hXe : (X₀.erase l).erase l' = ∅ := by
      have hl'x : l' ∈ X₀.erase l := Finset.mem_erase.2 ⟨hll.symm, hl'⟩
      have h1 := Finset.card_erase_add_one hl
      have h2 := Finset.card_erase_add_one hl'x
      rw [← Finset.card_eq_zero]; omega
    have hYe : (Y₀.erase y).erase y' = ∅ := by
      have hy'e : y' ∈ Y₀.erase y := Finset.mem_erase.2 ⟨fun h => hyy h.symm, hy'⟩
      have h1 := Finset.card_erase_add_one hy
      have h2 := Finset.card_erase_add_one hy'e
      rw [← Finset.card_eq_zero]; omega
    have e1 : ∑ x ∈ X₀, R.f Finset.univ x = R.f Finset.univ l + R.f Finset.univ l' := by
      have hl'x : l' ∈ X₀.erase l := Finset.mem_erase.2 ⟨hll.symm, hl'⟩
      rw [← Finset.add_sum_erase X₀ _ hl, ← Finset.add_sum_erase (X₀.erase l) _ hl'x, hXe]; simp
    have e2 : ∑ v ∈ Y₀, R.f Finset.univ v = R.f Finset.univ y + R.f Finset.univ y' := by
      have hy'e : y' ∈ Y₀.erase y := Finset.mem_erase.2 ⟨fun h => hyy h.symm, hy'⟩
      rw [← Finset.add_sum_erase Y₀ _ hy, ← Finset.add_sum_erase (Y₀.erase y) _ hy'e, hYe]; simp
    have hval : pathVal (Fintype.card V) 2 = stepVal (Fintype.card V) (Fintype.card V - ((2 : ℕ) : ℤ)) := by
      simp only [pathVal]; push_cast; rw [add_zero]
    have hall := hstep rfl (by rw [Finset.card_univ]; exact hn) (by
      rw [hXe, hYe, Finset.card_univ, ← hval]
      simp only [Finset.sum_empty, mul_zero, add_zero, sub_zero]
      rw [e1, e2] at heq0
      linarith)
    refine ⟨l, l', fun v => ?_⟩
    have h1 := R.two_leaves hinter v
    have h2 := R.two_leaves hinter l
    have hz : ∀ u, (R.C u \ (R.C l ∪ R.C l')) = ∅ := fun u =>
      Finset.sdiff_eq_empty_iff_subset.2 ((Finset.subset_univ _).trans hall)
    rw [hz, Finset.card_empty] at h1 h2
    rw [← hdist, ← hdist] at h1 h2
    rw [SimpleGraph.dist_self] at h2
    rw [dist_comm (u := l) (v := v)]
    push_cast at h1 h2
    omega

/-- trees with at most three vertices are paths -/
theorem between_small (hT : T.IsTree) (hn : Fintype.card V ≤ 3) :
    ∃ l l', ∀ v, T.dist l v + T.dist v l' = T.dist l l' := by
  classical
  have : Nonempty V := hT.connected.nonempty
  have hc := hT.connected
  obtain ⟨⟨l, l'⟩, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (V × V))
    (fun p => T.dist p.1 p.2) Finset.univ_nonempty
  have hmax' : ∀ a b, T.dist a b ≤ T.dist l l' := fun a b => hmax (a, b) (Finset.mem_univ _)
  refine ⟨l, l', fun v => ?_⟩
  by_cases hvl : v = l
  · subst hvl; simp
  by_cases hvl' : v = l'
  · subst hvl'; simp
  -- now `l`, `l'`, `v` are all vertices
  have h1 : 0 < T.dist v l := hc.pos_dist_of_ne hvl
  have h2 : 0 < T.dist v l' := hc.pos_dist_of_ne hvl'
  have h3 := hmax' v l
  have h4 := hmax' v l'
  have hll : l ≠ l' := by
    rintro rfl; rw [SimpleGraph.dist_self] at h3; omega
  have hcov : ∀ w, w = l ∨ w = l' ∨ w = v := by
    intro w
    by_contra hcon
    push Not at hcon
    have h5 : ({l, l', v, w} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton]
      · simp only [Finset.mem_singleton]; exact fun h => hcon.2.2 h.symm
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hvl' h.symm, fun h => hcon.2.1 h.symm⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hll, fun h => hvl h.symm, fun h => hcon.1 h.symm⟩
    have h6 := Finset.card_le_univ ({l, l', v, w} : Finset V)
    omega
  obtain ⟨w, hw, hd⟩ := exists_step hc hll
  have h7 : T.dist l w = 1 := dist_eq_one_iff_adj.2 hw
  rcases hcov w with rfl | rfl | rfl
  · exact absurd hw (T.irrefl)
  · -- `l` and `l'` are adjacent: then `v` has the same distance from both
    exact absurd (by omega : T.dist v l = T.dist v w) (hT.dist_ne_of_adj v hw)
  · omega

/-- Isomorphic graphs have the same sum of differences. -/
theorem sum_abs_iso {W : Type*} [Fintype W] {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    ∑ u, ∑ v, |Tr G u - Tr G v| = ∑ i, ∑ j, |(∑ w, (G'.dist i w : ℤ)) - ∑ w, (G'.dist j w : ℤ)| := by
  have h1 : ∀ u, Tr G u = ∑ w, (G'.dist (e u) w : ℤ) := by
    intro u
    unfold Tr
    rw [← Equiv.sum_comp e.toEquiv]
    refine Finset.sum_congr rfl fun w _ => ?_
    have : G'.dist (e u) (e w) = G.dist u w := by
      unfold SimpleGraph.dist; rw [Iso.edist_eq e u w]
    exact_mod_cast this.symm
  rw [← Equiv.sum_comp e.toEquiv]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Equiv.sum_comp e.toEquiv]
  exact Finset.sum_congr rfl fun v _ => by rw [h1 u, h1 v]; rfl

/-- Equality in terms of transmissions. -/
theorem iso_of_sum_abs_eq (hT : T.IsTree) {n : ℕ} (hn : Fintype.card V = n)
    (heq : ∑ u, ∑ v, |Tr T u - Tr T v| = ∑ i, ∑ j, |Tr (pathGraph n) i - Tr (pathGraph n) j|) :
    Nonempty (T ≃g pathGraph n) := by
  rcases Nat.lt_or_ge n 4 with hn4 | hn4
  · obtain ⟨l, l', h⟩ := between_small hT (by omega)
    exact iso_path hT hn h
  obtain ⟨σ, hσ⟩ := exists_sorting hn (Tr T)
  obtain ⟨τ, hτ⟩ := exists_sorting (V := Fin n) (Fintype.card_fin n) (Tr (pathGraph n))
  have e1 : ∑ u, ∑ v, |Tr T u - Tr T v| = ∑ i, ∑ j, |Tr T (σ i) - Tr T (σ j)| := by
    rw [← Equiv.sum_comp σ]
    exact Finset.sum_congr rfl fun i _ => (Equiv.sum_comp σ fun v => |Tr T (σ i) - Tr T v|).symm
  have e2 : ∑ i, ∑ j, |Tr (pathGraph n) i - Tr (pathGraph n) j| =
      ∑ i, ∑ j, |Tr (pathGraph n) (τ i) - Tr (pathGraph n) (τ j)| := by
    rw [← Equiv.sum_comp τ]
    exact Finset.sum_congr rfl fun i _ =>
      (Equiv.sum_comp τ fun v => |Tr (pathGraph n) (τ i) - Tr (pathGraph n) v|).symm
  rw [e1, e2, sum_abs_eq_spread _ hσ, sum_abs_eq_spread _ hτ] at heq
  have hD : ∀ k, 2 * k ≤ n → spread (fun i => Tr T (σ i)) k ≤ spread (fun i => Tr (pathGraph n) (τ i)) k :=
    fun k hk => conjecture_7_2 hT hk σ hσ τ hτ
  -- equality for `k = 2`
  have h2 : spread (fun i => Tr (pathGraph n) (τ i)) 2 ≤ spread (fun i => Tr T (σ i)) 2 := by
    obtain ⟨m, hm⟩ : ∃ m, n / 2 = m + 1 := ⟨n / 2 - 1, by omega⟩
    rw [hm, Finset.sum_range_succ, Finset.sum_range_succ] at heq
    have h3 : (1 : ℤ) ≤ (n : ℤ) - 1 - 2 * ((m + 1 : ℕ) : ℤ) + 2 := by push_cast; omega
    have h4 := hD (m + 1) (by omega)
    set a : ℕ → ℤ := fun k => spread (fun i => Tr T (σ i)) (k + 1) with ha
    set b : ℕ → ℤ := fun k => spread (fun i => Tr (pathGraph n) (τ i)) (k + 1) with hb
    have h5 : ∀ k ∈ Finset.range m, a k ≤ b k := by
      intro k hk
      rw [Finset.mem_range] at hk
      exact hD (k + 1) (by omega)
    have h6 := Finset.sum_le_sum h5
    have h7 : a m ≤ b m := h4
    have h8 : a m = b m ∧ ∑ k ∈ Finset.range m, a k = ∑ k ∈ Finset.range m, b k := by
      have h9 := mul_le_mul_of_nonneg_left h7 (by linarith : (0 : ℤ) ≤ (n : ℤ) - 1 - 2 * ((m + 1 : ℕ) : ℤ) + 2)
      have h10 : ((n : ℤ) - 1 - 2 * ((m + 1 : ℕ) : ℤ) + 2) * a m + 2 * ∑ k ∈ Finset.range m, a k =
          ((n : ℤ) - 1 - 2 * ((m + 1 : ℕ) : ℤ) + 2) * b m + 2 * ∑ k ∈ Finset.range m, b k := by
        have e3 : a m = spread (fun i => Tr T (σ i)) (m + 1) := rfl
        have e4 : b m = spread (fun i => Tr (pathGraph n) (τ i)) (m + 1) := rfl
        rw [e3, e4]; linarith
      have h11 : ∑ k ∈ Finset.range m, a k = ∑ k ∈ Finset.range m, b k := by linarith
      refine ⟨?_, h11⟩
      rw [h11] at h10
      have h12 : ((n : ℤ) - 1 - 2 * ((m + 1 : ℕ) : ℤ) + 2) * (b m - a m) = 0 := by linarith
      rcases mul_eq_zero.1 h12 with h | h
      · omega
      · linarith
    rcases Nat.eq_or_lt_of_le (by omega : 1 ≤ m) with h9 | h9
    · have : b 1 ≤ a 1 := by rw [h9]; exact h8.1.ge
      exact this
    · have h10 := (Finset.sum_eq_sum_iff_of_le h5).1 h8.2 1 (Finset.mem_range.2 h9)
      exact h10.ge
  obtain ⟨X, Y, hd, hX, hY, h3⟩ := spread_eq (Tr T) σ (k := 2) (by omega)
  obtain ⟨X', Y', _, hX', hY', h4⟩ := path_attains (k := 2) (n := n) (by omega)
  have h5 := sub_le_spread (k := 2) (fun i => Tr (pathGraph n) (τ i)) hτ
    (S := X'.map τ.symm.toEmbedding) (S' := Y'.map τ.symm.toEmbedding)
    (by rw [Finset.card_map]; exact hX') (by rw [Finset.card_map]; exact hY')
  rw [Finset.sum_map, Finset.sum_map] at h5
  simp only [Equiv.coe_toEmbedding, Equiv.apply_symm_apply] at h5
  have h6 : pathVal (Fintype.card V) 2 ≤ ∑ x ∈ X, Tr T x - ∑ y ∈ Y, Tr T y := by
    rw [hn, ← h3, ← h4]
    unfold Tr at *
    linarith
  obtain ⟨l, l', h⟩ := between_of_eq hT (by omega) hd hX hY h6
  exact iso_path hT hn h

/-- **Conjecture 7.1.**  Among all trees with `n` vertices the hitting time asymmetry index is maximal for the
path, and only for the path. -/
theorem conjecture_7_1_iff [DecidableRel T.Adj] (hT : T.IsTree) {n : ℕ} (hn : Fintype.card V = n)
    [DecidableRel (pathGraph n).Adj] {H : V → V → ℝ} (hH : IsHittingTime T H)
    {P : Fin n → Fin n → ℝ} (hP : IsHittingTime (pathGraph n) P) :
    ∑ u, ∑ v, |H u v - H v u| ≤ ∑ i, ∑ j, |P i j - P j i| ∧
      (∑ u, ∑ v, |H u v - H v u| = ∑ i, ∑ j, |P i j - P j i| ↔ Nonempty (T ≃g pathGraph n)) := by
  refine ⟨conjecture_7_1 hT hn hH hP, ?_⟩
  have hne : Nonempty V := hT.connected.nonempty
  have hn0 : n ≠ 0 := by rw [← hn]; exact Fintype.card_ne_zero
  rw [abs_hitting hT hH, abs_hitting (path_isTree hn0) hP]
  constructor
  · intro h
    refine iso_of_sum_abs_eq hT hn ?_
    have h' : ((∑ u, ∑ v, |Tr T u - Tr T v| : ℤ) : ℝ) =
        ((∑ i, ∑ j, |Tr (pathGraph n) i - Tr (pathGraph n) j| : ℤ) : ℝ) := by linarith
    exact_mod_cast h'
  · rintro ⟨e⟩
    have h := sum_abs_iso e
    have h' : ∑ u, ∑ v, |Tr T u - Tr T v| = ∑ i, ∑ j, |Tr (pathGraph n) i - Tr (pathGraph n) j| := by
      rw [h]; rfl
    rw [h']

#print axioms conjecture_7_1_iff

end TreePath
