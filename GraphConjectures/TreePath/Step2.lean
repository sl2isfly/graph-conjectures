import GraphConjectures.TreePath.Step

/-! # The induction step, continued -/

open Finset

namespace TreePath
namespace Rooted

variable {V : Type*} [DecidableEq V] (R : Rooted V)

/-- Two leaves `l`, `l'` of `X` in different branches such that the path between them contains as many
vertices of `X` as possible. -/
theorem exists_pair {U X : Finset V} (hcX : R.c ∉ X)
    (hXcl : ∀ x ∈ X, ∀ v ∈ U, x ∈ R.C v → v ∈ X) {x₀ x₀' : V} (hx : x₀ ∈ X) (hx' : x₀' ∈ X)
    (h0 : R.C x₀ ∩ R.C x₀' = {R.c}) :
    ∃ l ∈ X, ∃ l' ∈ X, R.C l ∩ R.C l' = {R.c} ∧ (∀ v ∈ U, l ∈ R.C v → v = l) ∧
      (∀ v ∈ U, l' ∈ R.C v → v = l') ∧
      ∀ x ∈ X, (X ∩ R.C x).card + 1 ≤ (X ∩ (R.C l ∪ R.C l')).card := by
  classical
  obtain ⟨⟨l, l'⟩, hp, hmax⟩ := Finset.exists_max_image
    ((X ×ˢ X).filter fun p => R.C p.1 ∩ R.C p.2 = {R.c})
    (fun p => (X ∩ (R.C p.1 ∪ R.C p.2)).card)
    ⟨(x₀, x₀'), by simp [hx, hx', h0]⟩
  simp only [Finset.mem_filter, Finset.mem_product] at hp
  obtain ⟨⟨hl, hl'⟩, hll⟩ := hp
  have hmax' : ∀ a ∈ X, ∀ b ∈ X, R.C a ∩ R.C b = {R.c} →
      (X ∩ (R.C a ∪ R.C b)).card ≤ (X ∩ (R.C l ∪ R.C l')).card := by
    intro a ha b hb hab
    exact hmax (a, b) (by simp [ha, hb, hab])
  have hlc : l ≠ R.c := fun h => hcX (h ▸ hl)
  have hl'c : l' ≠ R.c := fun h => hcX (h ▸ hl')
  have hll' : R.C l' ∩ R.C l = {R.c} := by rw [Finset.inter_comm]; exact hll
  have key : ∀ v, v ∈ R.C l → v ∈ R.C l' → v = R.c := by
    intro v a b
    have : v ∈ R.C l ∩ R.C l' := Finset.mem_inter.2 ⟨a, b⟩
    rw [hll, Finset.mem_singleton] at this; exact this
  refine ⟨l, hl, l', hl', hll, ?_, ?_, ?_⟩
  · intro v hv hlv
    by_contra hvl
    have hvX := hXcl l hl v hv hlv
    have h1 := hmax' v hvX l' hl' (R.below_branch hll hlc hlv)
    have h2 : X ∩ (R.C l ∪ R.C l') ⊂ X ∩ (R.C v ∪ R.C l') := by
      refine ⟨Finset.inter_subset_inter_left (Finset.union_subset_union_left (R.trans hlv)), fun hs => ?_⟩
      have h3 := hs (Finset.mem_inter.2 ⟨hvX, Finset.mem_union_left _ (R.self_mem v)⟩)
      rcases Finset.mem_union.1 (Finset.mem_inter.1 h3).2 with h4 | h4
      · exact hvl (R.antisymm h4 hlv).symm
      · exact hlc (key l (R.self_mem l) (R.trans h4 hlv))
    exact absurd (Finset.card_lt_card h2) (not_lt.2 h1)
  · intro v hv hlv
    by_contra hvl
    have hvX := hXcl l' hl' v hv hlv
    have h0' : R.C l ∩ R.C v = {R.c} := by
      rw [Finset.inter_comm]; exact R.below_branch hll' hl'c hlv
    have h1 := hmax' l hl v hvX h0'
    have h2 : X ∩ (R.C l ∪ R.C l') ⊂ X ∩ (R.C l ∪ R.C v) := by
      refine ⟨Finset.inter_subset_inter_left (Finset.union_subset_union_right (R.trans hlv)), fun hs => ?_⟩
      have h3 := hs (Finset.mem_inter.2 ⟨hvX, Finset.mem_union_right _ (R.self_mem v)⟩)
      rcases Finset.mem_union.1 (Finset.mem_inter.1 h3).2 with h4 | h4
      · exact hl'c (key l' (R.trans h4 hlv) (R.self_mem l'))
      · exact hvl (R.antisymm h4 hlv).symm
    exact absurd (Finset.card_lt_card h2) (not_lt.2 h1)
  · -- counting on the path from `x` to the leaf in the other branch
    have count : ∀ a ∈ X, ∀ b ∈ X, R.C a ∩ R.C b = {R.c} →
        (X ∩ R.C a).card + 1 ≤ (X ∩ (R.C a ∪ R.C b)).card := by
      intro a _ b hb hab
      have hdis : Disjoint (X ∩ R.C a) (X ∩ R.C b) := by
        rw [Finset.disjoint_left]
        intro w h1 h2
        rw [Finset.mem_inter] at h1 h2
        have : w ∈ R.C a ∩ R.C b := Finset.mem_inter.2 ⟨h1.2, h2.2⟩
        rw [hab, Finset.mem_singleton] at this
        exact hcX (this ▸ h1.1)
      rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint hdis]
      have : 0 < (X ∩ R.C b).card := Finset.card_pos.2 ⟨b, Finset.mem_inter.2 ⟨hb, R.self_mem b⟩⟩
      omega
    intro x hxX
    rcases R.other_branch hll x with h | h
    · exact (count x hxX l' hl' h).trans (hmax' x hxX l' hl' h)
    · exact (count x hxX l hl h).trans (hmax' x hxX l hl h)

/-- the part of the chain of `l` outside `Y` contributes at most `n i - i² - i` -/
theorem chain_part {U Y : Finset V} (hU : ∀ u ∈ U, R.C u ⊆ U) {l y : V} (hl : l ∈ U)
    (hy : R.C y = R.C l ∩ Y) :
    R.f U l - R.f U y ≤ (U.card : ℤ) * (R.C l \ Y).card - ((R.C l \ Y).card : ℤ) ^ 2 - (R.C l \ Y).card := by
  have h1 : y ∈ R.C l := (Finset.mem_inter.1 (hy ▸ R.self_mem y)).1
  have e : R.C l \ R.C y = R.C l \ Y := by
    rw [hy]; ext v; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
  rw [R.f_sub h1, e]
  set I : Finset V := R.C l \ Y with hI
  have hch : ∀ v ∈ I, ∀ w ∈ I, v ∈ R.C w ∨ w ∈ R.C v := fun v hv w hw =>
    R.chain (Finset.mem_sdiff.1 hv).1 (Finset.mem_sdiff.1 hw).1
  have hIU : I ⊆ U := Finset.sdiff_subset.trans (hU l hl)
  have h2 := R.rank_eq hch
  have h3 : ∑ v ∈ I, R.s I v ≤ ∑ v ∈ I, R.s U v := Finset.sum_le_sum fun v _ => R.s_mono hIU v
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  linarith

omit R in
/-- the partition of `U` into `Y`, `A \ Y`, `B \ Y`, `X \ (A ∪ B)` and the rest -/
theorem card_parts {U X Y A B : Finset V} (hA : A ⊆ U) (hB : B ⊆ U) (hX : X ⊆ U) (hY : Y ⊆ U)
    (hd : Disjoint X Y) (hAB : ∀ v ∈ A, v ∈ B → v ∈ Y) :
    U.card = Y.card + (A \ Y).card + (B \ Y).card + (X \ (A ∪ B)).card + (U \ (A ∪ B ∪ X ∪ Y)).card := by
  have h1 : U.card = (U \ Y).card + Y.card := by
    rw [Finset.card_sdiff_of_subset hY]; have := Finset.card_le_card hY; omega
  have h2 := Finset.card_sdiff_add_card_inter (U \ Y) (A ∪ B)
  have h3 : (U \ Y) ∩ (A ∪ B) = (A \ Y) ∪ (B \ Y) := by
    ext v
    have a1 := @hA v
    have a2 := @hB v
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨⟨_, b⟩, c | c⟩
      · exact Or.inl ⟨c, b⟩
      · exact Or.inr ⟨c, b⟩
    · rintro (⟨a, b⟩ | ⟨a, b⟩)
      · exact ⟨⟨a1 a, b⟩, Or.inl a⟩
      · exact ⟨⟨a2 a, b⟩, Or.inr a⟩
  have h4 : Disjoint (A \ Y) (B \ Y) := by
    rw [Finset.disjoint_left]
    intro v a b
    rw [Finset.mem_sdiff] at a b
    exact a.2 (hAB v a.1 b.1)
  have h5 : (U \ Y) \ (A ∪ B) = (X \ (A ∪ B)) ∪ (U \ (A ∪ B ∪ X ∪ Y)) := by
    ext v
    have a1 := @hX v
    have a2 : v ∈ X → v ∉ Y := fun h => Finset.disjoint_left.1 hd h
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩
      by_cases hv : v ∈ X
      · exact Or.inl ⟨hv, c⟩
      · exact Or.inr ⟨a, ⟨c, hv⟩, b⟩
    · rintro (⟨a, b⟩ | ⟨a, ⟨b, _⟩, d⟩)
      · exact ⟨⟨a1 a, a2 a⟩, b⟩
      · exact ⟨⟨a, d⟩, b⟩
  have h6 : Disjoint (X \ (A ∪ B)) (U \ (A ∪ B ∪ X ∪ Y)) := by
    rw [Finset.disjoint_left]
    intro v a b
    rw [Finset.mem_sdiff] at a b
    exact b.2 (Finset.mem_union_left _ (Finset.mem_union_right _ a.1))
  rw [h3, h5, Finset.card_union_of_disjoint h4, Finset.card_union_of_disjoint h6] at h2
  omega

theorem case2 {U X Y : Finset V} {k : ℕ} (hU : ∀ u ∈ U, R.C u ⊆ U)
    (hXU : X ⊆ U) (hYU : Y ⊆ U) (hd : Disjoint X Y) (hXk : X.card = k) (hYk : Y.card = k)
    (hYcl : ∀ y ∈ Y, R.C y ⊆ Y) (hXcl : ∀ x ∈ X, ∀ v ∈ U, x ∈ R.C v → v ∈ X)
    (hf : ∀ v ∈ U, 0 ≤ R.f U v) {x₀ x₀' : V} (hx : x₀ ∈ X) (hx' : x₀' ∈ X)
    (h0 : R.C x₀ ∩ R.C x₀' = {R.c}) :
    ∃ l ∈ X, ∃ l' ∈ X, ∃ y ∈ Y, ∃ y' ∈ Y, l ≠ l' ∧ y ≠ y' ∧ R.C l ∩ R.C l' = {R.c} ∧
      (∀ v ∈ U, l ∈ R.C v → v = l) ∧ (∀ v ∈ U, l' ∈ R.C v → v = l') ∧
      R.f U l + R.f U l' - R.f U y - R.f U y' +
        2 * ∑ x ∈ (X.erase l).erase l', R.δ (R.C l ∪ R.C l') x -
        2 * ∑ v ∈ (Y.erase y).erase y', R.δ (R.C l ∪ R.C l') v ≤
      stepVal U.card (U.card - k) ∧
      (k = 2 → 4 ≤ U.card → stepVal U.card (U.card - k) ≤
        R.f U l + R.f U l' - R.f U y - R.f U y' +
        2 * ∑ x ∈ (X.erase l).erase l', R.δ (R.C l ∪ R.C l') x -
        2 * ∑ v ∈ (Y.erase y).erase y', R.δ (R.C l ∪ R.C l') v → U ⊆ R.C l ∪ R.C l') := by
  classical
  have hYne : Y.Nonempty := by
    rw [← Finset.card_pos, hYk, ← hXk]; exact Finset.card_pos.2 ⟨x₀, hx⟩
  have hcY : R.c ∈ Y := by
    obtain ⟨y, hy⟩ := hYne; exact hYcl y hy (R.root_mem y)
  have hcX : R.c ∉ X := fun h => Finset.disjoint_left.1 hd h hcY
  obtain ⟨l, hl, l', hl', hll, hleaf, hleaf', hmax⟩ := R.exists_pair hcX hXcl hx hx' h0
  have hlc : l ≠ R.c := fun h => hcX (h ▸ hl)
  have key : ∀ v, v ∈ R.C l → v ∈ R.C l' → v = R.c := by
    intro v a b
    have : v ∈ R.C l ∩ R.C l' := Finset.mem_inter.2 ⟨a, b⟩
    rw [hll, Finset.mem_singleton] at this; exact this
  have hne : l ≠ l' := by
    rintro rfl; exact hlc (key l (R.self_mem l) (R.self_mem l))
  set P : Finset V := R.C l ∪ R.C l' with hP
  have hPcl : ∀ v ∈ P, R.C v ⊆ P := by
    intro v hv
    rcases Finset.mem_union.1 hv with h | h
    · exact (R.trans h).trans Finset.subset_union_left
    · exact (R.trans h).trans Finset.subset_union_right
  have hPU : P ⊆ U := Finset.union_subset (hU l (hXU hl)) (hU l' (hXU hl'))
  -- the lowest vertices of `Y` on the two chains
  have low : ∀ a ∈ X, ∃ y ∈ Y, R.C y = R.C a ∩ Y := by
    intro a _
    obtain ⟨y, hy, hyC⟩ := R.exists_lowest (K := R.C a ∩ Y)
      ⟨R.c, Finset.mem_inter.2 ⟨R.root_mem a, hcY⟩⟩
      (fun v hv w hw => R.chain (Finset.mem_inter.1 hv).1 (Finset.mem_inter.1 hw).1)
      (fun v hv => Finset.subset_inter (R.trans (Finset.mem_inter.1 hv).1) (hYcl v (Finset.mem_inter.1 hv).2))
    exact ⟨y, (Finset.mem_inter.1 hy).2, hyC⟩
  obtain ⟨y, hy, hyC⟩ := low l hl
  obtain ⟨y', hy', hyC'⟩ := low l' hl'
  have hE1 := R.chain_part hU (hXU hl) hyC
  have hE2 := R.chain_part hU (hXU hl') hyC'
  obtain ⟨κ, η, hκ, hη, hk, hq0, hq1, hSX, hSY, hm⟩ := R.sums (Y := Y) hU hXU ⟨l, hl⟩ hXk hPcl hmax
  -- the number of vertices
  set I : Finset V := R.C l \ Y with hI
  set I' : Finset V := R.C l' \ Y with hI'
  set Q : Finset V := X \ P with hQ
  set Z : Finset V := U \ (P ∪ X ∪ Y) with hZ
  have hcount : (U.card : ℤ) = k + I.card + I'.card + Q.card + Z.card := by
    have := card_parts (hU l (hXU hl)) (hU l' (hXU hl')) hXU hYU hd
      (fun v a b => by rw [key v a b]; exact hcY)
    rw [hYk] at this
    exact_mod_cast this
  have hSX' : ∑ x ∈ (X.erase l).erase l', R.δ P x = ∑ x ∈ X, R.δ P x := by
    rw [← Finset.add_sum_erase X _ hl, ← Finset.add_sum_erase (X.erase l) _
      (Finset.mem_erase.2 ⟨hne.symm, hl'⟩), R.δ_eq_zero (P := P) Finset.subset_union_left,
      R.δ_eq_zero (P := P) Finset.subset_union_right]
    ring
  have hE : (R.f U l - R.f U y) + (R.f U l' - R.f U y') ≤
      (U.card : ℤ) * (I.card + I'.card) - (I.card : ℤ) ^ 2 - I.card - (I'.card : ℤ) ^ 2 - I'.card := by
    linarith
  have hyP : R.C y ⊆ P := hyC ▸ Finset.inter_subset_left.trans Finset.subset_union_left
  have hyP' : R.C y' ⊆ P := hyC' ▸ Finset.inter_subset_left.trans Finset.subset_union_right
  have h2s := two_stepVal (U.card : ℤ) (U.card - k)
  have hκq : (0 : ℤ) ≤ (k - κ - 1 - Q.card) * (Q.card + Z.card) :=
    mul_nonneg (by linarith) (by positivity)
  -- for `k = 2` there are no vertices of `X` outside the path
  have hQ2 : k = 2 → Q = ∅ ∧ κ = 0 ∧ η = 0 := by
    intro hk2
    have h1 : Q.card = 0 := by
      by_contra hcon
      have := hq1 (by omega)
      rw [hk2] at hk; push_cast at hk; omega
    exact ⟨Finset.card_eq_zero.1 h1, hq0 (by exact_mod_cast h1)⟩
  by_cases hyy : y = y'
  · -- `Y` meets the path only in the root
    have hyc : y = R.c := by
      apply key
      · exact (Finset.mem_inter.1 (hyC ▸ R.self_mem y)).1
      · rw [hyy]; exact (Finset.mem_inter.1 (hyC' ▸ R.self_mem y')).1
    have hYP : Y ∩ P = {R.c} := by
      ext v
      rw [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨a, b⟩
        have hCy : R.C y = {R.c} := by rw [hyc, R.C_root]
        rcases Finset.mem_union.1 b with h | h
        · have : v ∈ R.C l ∩ Y := Finset.mem_inter.2 ⟨h, a⟩
          rw [← hyC, hCy, Finset.mem_singleton] at this; exact this
        · have : v ∈ R.C l' ∩ Y := Finset.mem_inter.2 ⟨h, a⟩
          rw [← hyC', ← hyy, hCy, Finset.mem_singleton] at this; exact this
      · rintro rfl
        exact ⟨hcY, Finset.mem_union_left _ (R.root_mem l)⟩
    have hk2 : 2 ≤ k := by
      rw [← hXk]
      exact (Finset.one_lt_card.2 ⟨l, hl, l', hl', hne⟩)
    obtain ⟨u, hu, huc⟩ : ∃ u ∈ Y, u ≠ R.c := by
      obtain ⟨u, hu, huc⟩ := Finset.exists_mem_ne (by omega : 1 < Y.card) R.c
      exact ⟨u, hu, huc⟩
    obtain ⟨b, hb, hbc, hbC, -⟩ := R.exists_child huc
    have hbY : b ∈ Y := hYcl u hu hb
    have hbP : b ∉ P := by
      intro h
      have : b ∈ Y ∩ P := Finset.mem_inter.2 ⟨hbY, h⟩
      rw [hYP, Finset.mem_singleton] at this; exact hbc this
    have hδb : R.δ P b = 1 := by
      unfold δ
      have : R.C b \ P = {b} := by
        rw [hbC]; ext v
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨h1 | h1, h2⟩
          · exact absurd (h1 ▸ Finset.mem_union_left _ (R.root_mem l)) h2
          · exact h1
        · rintro rfl; exact ⟨Or.inr rfl, hbP⟩
      rw [this]; simp
    have hm1 : ((Y \ P).card : ℤ) = k - 1 := by
      have := Finset.card_sdiff_add_card_inter Y P
      rw [hYP, Finset.card_singleton, hYk] at this
      omega
    refine ⟨l, hl, l', hl', R.c, hcY, b, hbY, hne, fun h => hbc h.symm, hll, hleaf, hleaf', ?_⟩
    have hSY' : ∑ v ∈ (Y.erase R.c).erase b, R.δ P v = ∑ v ∈ Y, R.δ P v - 1 := by
      rw [← Finset.add_sum_erase Y _ hcY, ← Finset.add_sum_erase (Y.erase R.c) _
        (Finset.mem_erase.2 ⟨hbc, hbY⟩), hδb, R.δ_eq_zero (P := P) (by rw [R.C_root]; simp [hP, R.root_mem])]
      ring
    rw [hSX', hSY', R.f_root]
    have hfy : R.f U y = 0 := by rw [hyc, R.f_root]
    have hfy' : R.f U y' = 0 := by rw [← hyy, hfy]
    rw [hfy, hfy'] at hE
    have := arith_B (n := U.card) (k := k) (s := U.card - k) (F := R.f U b) (E := R.f U l + R.f U l') rfl hcount
      (by positivity) (by positivity) hκ hη hk hq0 hq1 hSX hSY hm hm1 (by exact_mod_cast hk2)
      (by linarith)
    have hfb := hf b (hYU hbY)
    refine ⟨by linarith, fun hk2' hU4 heq => ?_⟩
    -- equality is impossible: `b` would have `n/2` descendants, but it has only one
    exfalso
    obtain ⟨hQe, hκ0, hη0⟩ := hQ2 hk2'
    have hz0 : Z = ∅ := by
      rw [hκ0, hQe, hk2'] at this
      simp only [Finset.card_empty, Nat.cast_zero] at this
      push_cast at this
      rw [hk2'] at h2s heq
      push_cast at h2s heq
      rw [← Finset.card_eq_zero]
      have : (Z.card : ℤ) ≤ 0 := by linarith
      omega
    have hfb0 : R.f U b = 0 := by
      have h5 : (0 : ℤ) ≤ (k - κ - 1 - Q.card) * (Q.card + Z.card) := hκq
      linarith
    have hsb : R.s U b = 1 := by
      unfold s
      have : (U.filter fun w => b ∈ R.C w) = {b} := by
        ext w
        rw [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hw, hbw⟩
          have hwP : w ∉ P := fun h => hbP (hPcl w h hbw)
          have hwX : w ∉ X := by
            intro h
            have : w ∈ Q := Finset.mem_sdiff.2 ⟨h, hwP⟩
            rw [hQe] at this; simp at this
          have hwY : w ∈ Y := by
            by_contra h
            have : w ∈ Z := by
              rw [hZ, Finset.mem_sdiff, Finset.mem_union, Finset.mem_union]
              exact ⟨hw, by tauto⟩
            rw [hz0] at this; simp at this
          by_contra hwb
          have h3 : ({R.c, b, w} : Finset V) ⊆ Y := by
            intro v hv
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl
            · exact hcY
            · exact hbY
            · exact hwY
          have h4 := Finset.card_le_card h3
          have hwc : w ≠ R.c := by
            rintro rfl; exact hwP (Finset.mem_union_left _ (R.root_mem l))
          rw [Finset.card_eq_three.2 ⟨R.c, b, w, hbc.symm, hwc.symm, fun h => hwb h.symm, rfl⟩, hYk, hk2'] at h4
          omega
        · rintro rfl; exact ⟨hYU hbY, R.self_mem _⟩
      rw [this]; simp
    have hfb1 : R.f U b = U.card - 2 * R.s U b := by
      unfold f
      have : (R.C b).erase R.c = {b} := by
        rw [hbC]; ext x
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨p, q | q⟩
          · exact absurd q p
          · exact q
        · rintro rfl; exact ⟨hbc, Or.inr rfl⟩
      rw [this, Finset.sum_singleton]
    rw [hfb1, hsb] at hfb0
    omega
  · refine ⟨l, hl, l', hl', y, hy, y', hy', hne, hyy, hll, hleaf, hleaf', ?_⟩
    have hSY' : ∑ v ∈ (Y.erase y).erase y', R.δ P v = ∑ v ∈ Y, R.δ P v := by
      rw [← Finset.add_sum_erase Y _ hy, ← Finset.add_sum_erase (Y.erase y) _
        (Finset.mem_erase.2 ⟨fun h => hyy h.symm, hy'⟩), R.δ_eq_zero hyP, R.δ_eq_zero hyP']
      ring
    rw [hSX', hSY']
    have := arith_A (n := U.card) (k := k) (s := U.card - k)
      (E := (R.f U l - R.f U y) + (R.f U l' - R.f U y')) rfl hcount
      (by positivity) (by positivity) hκ hη hk hq0 hq1 hSX hSY hm hE
    refine ⟨by linarith, fun hk2' _ heq => ?_⟩
    obtain ⟨hQe, hκ0, hη0⟩ := hQ2 hk2'
    rw [hκ0, hη0, hQe, hk2'] at this
    simp only [Finset.card_empty, Nat.cast_zero] at this
    push_cast at this
    rw [hk2'] at h2s heq
    push_cast at h2s heq
    have hz0 : Z = ∅ := by
      rw [← Finset.card_eq_zero]
      have : (Z.card : ℤ) ≤ 0 := by
        have h5 : (0 : ℤ) ≤ (Y \ P).card := by positivity
        linarith
      omega
    have hy0 : Y \ P = ∅ := by
      rw [← Finset.card_eq_zero]
      have : ((Y \ P).card : ℤ) ≤ 0 := by
        have h5 : (0 : ℤ) ≤ Z.card := by positivity
        linarith
      omega
    intro v hv
    by_contra hvP
    by_cases hvX : v ∈ X
    · have : v ∈ Q := Finset.mem_sdiff.2 ⟨hvX, hvP⟩
      rw [hQe] at this; simp at this
    · by_cases hvY : v ∈ Y
      · have : v ∈ Y \ P := Finset.mem_sdiff.2 ⟨hvY, hvP⟩
        rw [hy0] at this; simp at this
      · have : v ∈ Z := by
          rw [hZ, Finset.mem_sdiff, Finset.mem_union, Finset.mem_union]
          exact ⟨hv, by tauto⟩
        rw [hz0] at this; simp at this

end Rooted
end TreePath
