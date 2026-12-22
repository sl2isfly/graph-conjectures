import GraphConjectures.RandicRadius.Reduce

/-!
# Cut vertices and bridges

Let `v` separate `A` from `B`.  Then `R(G) ≥ R(A⁺) + R(B⁺) - √2`, where `A⁺` consists of `A`, `v` and one neighbour of `v` in `B`,
and `B⁺` of `B`, `v` and one neighbour in `A`.
-/

open Finset SimpleGraph

namespace RandicRadius

variable {V : Type*} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}

/-- the subgraph induced on `W`, on the same vertex type -/
def ind (G : SimpleGraph V) (W : Finset V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ a ∈ W ∧ b ∈ W
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun a h => G.loopless.irrefl a h.1⟩

theorem ind_le (G : SimpleGraph V) (W : Finset V) : ind G W ≤ G := fun _ _ h => h.1

theorem nb_ind {W : Finset V} {u : V} (hu : u ∈ W) : nb (ind G W) u = nb G u ∩ W := by
  ext w; rw [mem_nb, Finset.mem_inter, mem_nb]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hu, h.2⟩⟩

theorem nb_ind_not {W : Finset V} {u : V} (hu : u ∉ W) : nb (ind G W) u = ∅ := by
  ext w; rw [mem_nb]
  exact ⟨fun h => absurd h.2.1 hu, fun h => absurd h (Finset.notMem_empty _)⟩

theorem mem_of_dg_ind {W : Finset V} {u : V} (h : 0 < dg (ind G W) u) : u ∈ W := by
  by_contra hu
  unfold dg at h; rw [nb_ind_not hu] at h; simp at h

theorem DC_tri {a b v y : V} (h : G.Reachable v y) : DC G a b y ≤ DC G a b v + 2 * G.dist v y := by
  have h1 := h.dist_triangle_right a
  have h2 := h.dist_triangle_right b
  unfold DC; omega

/-- `k` half steps towards `t` -/
theorem half_steps (hc : Conn G) {a b t : V} (hab : IsC G a b) (ht : 0 < dg G t) (k : ℕ) :
    ∃ a' b', IsC G a' b' ∧ (∀ y, DC G a' b' y ≤ DC G a b y + k) ∧
      (DC G a' b' t + k ≤ DC G a b t ∨ DC G a' b' t = 0) := by
  induction k with
  | zero => exact ⟨a, b, hab, fun y => by omega, Or.inl (by omega)⟩
  | succ k ih =>
    obtain ⟨a', b', h1, h2, h3⟩ := ih
    rcases Nat.eq_zero_or_pos (DC G a' b' t) with h0 | h0
    · exact ⟨a', b', h1, fun y => by have := h2 y; omega, Or.inr h0⟩
    · obtain ⟨a'', b'', g1, g2, g3⟩ := half_step hc h1 ht h0
      refine ⟨a'', b'', g1, fun y => ?_, Or.inl ?_⟩
      · have := h2 y; have := g3 y; omega
      · omega

theorem Big_of_dist (hc : Conn G) {a b : V} (ha : 0 < dg G a) (hb : 0 < dg G b) : Big G (G.dist a b) := by
  intro A B hAB
  have h1 := (hc a A ha hAB.left).dist_triangle_left b
  have h2 := (hc a B ha hAB.right).dist_triangle_left b
  rw [dist_comm (u := a) (v := A)] at h1
  rw [dist_comm (u := a) (v := B)] at h2
  by_cases h : G.dist a b ≤ DC G A B a
  · exact ⟨a, ha, h⟩
  · refine ⟨b, hb, ?_⟩
    rcases hAB with ⟨rfl, _⟩ | hAB
    · rw [DC_self] at h ⊢; omega
    · have h3 := dist_adj (y := a) hAB
      have h4 := dist_adj (y := a) hAB.symm
      have h5 := dist_adj (y := b) hAB
      have h6 := dist_adj (y := b) hAB.symm
      rw [DC_adj hAB] at h ⊢; omega

/-! ### Decomposition of the Randić index at a vertex -/

/-- twice the weight of the edges inside `A` -/
noncomputable def TT (K : SimpleGraph V) (A : Finset V) : ℝ :=
  ∑ u ∈ A, ∑ w ∈ nb K u ∩ A, gg (dg K u) * gg (dg K w)

noncomputable def SS (K : SimpleGraph V) (v : V) (A : Finset V) : ℝ := ∑ u ∈ nb K v ∩ A, gg (dg K u)

/-- `v` separates `A` and `B` -/
structure Sep (K : SimpleGraph V) (v : V) (A B : Finset V) : Prop where
  vA : v ∉ A
  vB : v ∉ B
  disj : Disjoint A B
  cover : ∀ y, 0 < dg K y → y = v ∨ y ∈ A ∨ y ∈ B
  no : ∀ a ∈ A, ∀ b ∈ B, ¬ K.Adj a b

theorem Sep.symm {K : SimpleGraph V} {v : V} {A B : Finset V} (h : Sep K v A B) : Sep K v B A where
  vA := h.vB
  vB := h.vA
  disj := h.disj.symm
  cover y hy := by have := h.cover y hy; tauto
  no a ha b hb hab := h.no b hb a ha hab.symm

theorem Sep.side {K : SimpleGraph V} {v : V} {A B : Finset V} (h : Sep K v A B) {a w : V} (ha : a ∈ A)
    (hw : K.Adj a w) : w ∈ A ∨ w = v := by
  rcases h.cover w (dg_pos hw.symm) with h1 | h1 | h1
  · exact Or.inr h1
  · exact Or.inl h1
  · exact absurd hw (h.no a ha w h1)

theorem Sep.sum_side {K : SimpleGraph V} {v : V} {A B : Finset V} (h : Sep K v A B) :
    ∑ u ∈ A, ∑ w ∈ nb K u, gg (dg K u) * gg (dg K w) = TT K A + gg (dg K v) * SS K v A := by
  have h1 : ∀ u ∈ A, ∑ w ∈ nb K u, gg (dg K u) * gg (dg K w) =
      ∑ w ∈ nb K u ∩ A, gg (dg K u) * gg (dg K w) + if u ∈ nb K v then gg (dg K v) * gg (dg K u) else 0 := by
    intro u hu
    by_cases huv : u ∈ nb K v
    · rw [ite_eq_left huv]
      have e : nb K u = insert v (nb K u ∩ A) := by
        ext w; rw [Finset.mem_insert, Finset.mem_inter, mem_nb]
        constructor
        · intro hw
          rcases h.side hu hw with h1 | h1
          · exact Or.inr ⟨hw, h1⟩
          · exact Or.inl h1
        · rintro (rfl | hw)
          · exact (mem_nb.1 huv).symm
          · exact hw.1
      nth_rewrite 1 [e]
      rw [Finset.sum_insert (fun hv => h.vA (Finset.mem_inter.1 hv).2)]
      ring
    · rw [ite_eq_right huv, add_zero]
      congr 1
      ext w; rw [Finset.mem_inter, mem_nb]
      constructor
      · intro hw
        rcases h.side hu hw with h1 | rfl
        · exact ⟨hw, h1⟩
        · exact absurd (mem_nb.2 hw.symm) huv
      · exact fun hw => hw.1
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.inter_comm]
  unfold TT SS
  rw [Finset.mul_sum]

theorem Sep.R_eq {K : SimpleGraph V} {v : V} {A B : Finset V} (h : Sep K v A B) :
    2 * R K = TT K A + TT K B + 2 * gg (dg K v) * (SS K v A + SS K v B) := by
  have h1 : 2 * R K = ∑ u, ∑ w ∈ nb K u, gg (dg K u) * gg (dg K w) := by unfold R; ring
  have h2 : ∑ u, ∑ w ∈ nb K u, gg (dg K u) * gg (dg K w) =
      ∑ w ∈ nb K v, gg (dg K v) * gg (dg K w) + (∑ u ∈ A, ∑ w ∈ nb K u, gg (dg K u) * gg (dg K w) +
        ∑ u ∈ B, ∑ w ∈ nb K u, gg (dg K u) * gg (dg K w)) := by
    have hvAB : v ∉ A ∪ B := by rw [Finset.mem_union]; exact fun hh => hh.elim h.vA h.vB
    rw [← Finset.sum_union h.disj,
      ← Finset.sum_insert (f := fun u => ∑ w ∈ nb K u, gg (dg K u) * gg (dg K w)) hvAB]
    refine (Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_).symm
    refine Finset.sum_eq_zero fun w hw => ?_
    exfalso
    have := h.cover u (dg_pos (mem_nb.1 hw))
    rw [Finset.mem_insert, Finset.mem_union] at hu
    exact hu this
  have h3 : ∑ w ∈ nb K v, gg (dg K v) * gg (dg K w) = gg (dg K v) * (SS K v A + SS K v B) := by
    unfold SS
    rw [← Finset.sum_union (h.disj.mono Finset.inter_subset_right Finset.inter_subset_right),
      ← Finset.inter_union_distrib_left, Finset.mul_sum]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext w; rw [Finset.mem_inter, Finset.mem_union, mem_nb]
    constructor
    · intro hw
      rcases h.cover w (dg_pos hw.symm) with h1 | h1
      · exact absurd h1 hw.ne'
      · exact ⟨hw, h1⟩
    · exact fun hw => hw.1
  rw [h1, h2, h3, h.sum_side, h.symm.sum_side]
  ring

/-! ### One side together with one neighbour on the other side -/

section side
variable {v x₀ : V} {A B : Finset V}

/-- `A⁺` -/
def plus (G : SimpleGraph V) (v x₀ : V) (A : Finset V) : SimpleGraph V := ind G (insert v (insert x₀ A))

theorem plus_le : plus G v x₀ A ≤ G := ind_le _ _

theorem plus_side (h : Sep G v A B) {a : V} (ha : a ∈ A) : nb (plus G v x₀ A) a = nb G a := by
  unfold plus
  rw [nb_ind (by simp [ha])]
  ext w; rw [Finset.mem_inter, mem_nb]
  refine ⟨fun hw => hw.1, fun hw => ⟨hw, ?_⟩⟩
  rcases h.side ha hw with h1 | rfl
  · simp [h1]
  · simp

theorem plus_leaf (h : Sep G v A B) (hx : x₀ ∈ B) (hv : G.Adj v x₀) : nb (plus G v x₀ A) x₀ = {v} := by
  unfold plus
  rw [nb_ind (by simp)]
  ext w; rw [Finset.mem_inter, mem_nb, Finset.mem_singleton, Finset.mem_insert, Finset.mem_insert]
  constructor
  · rintro ⟨h1, h2 | h2 | h2⟩
    · exact h2
    · exact absurd h2 h1.ne'
    · exact absurd h1.symm (h.no w h2 x₀ hx)
  · rintro rfl; exact ⟨hv.symm, Or.inl rfl⟩

theorem plus_centre (hv : G.Adj v x₀) :
    nb (plus G v x₀ A) v = insert x₀ (nb G v ∩ A) := by
  unfold plus
  rw [nb_ind (by simp)]
  ext w; simp only [Finset.mem_inter, mem_nb, Finset.mem_insert]
  constructor
  · rintro ⟨h1, h2 | h2 | h2⟩
    · exact absurd h2 h1.ne'
    · exact Or.inl h2
    · exact Or.inr ⟨h1, h2⟩
  · rintro (rfl | ⟨h1, h2⟩)
    · exact ⟨hv, Or.inr (Or.inl rfl)⟩
    · exact ⟨h1, Or.inr (Or.inr h2)⟩

theorem plus_dg_centre (h : Sep G v A B) (hx : x₀ ∈ B) (hv : G.Adj v x₀) :
    dg (plus G v x₀ A) v = (nb G v ∩ A).card + 1 := by
  unfold dg
  rw [plus_centre hv, Finset.card_insert_of_notMem]
  exact fun hh => Finset.disjoint_left.1 h.disj (Finset.mem_inter.1 hh).2 hx

theorem plus_mem {y : V} (hy : 0 < dg (plus G v x₀ A) y) : y = v ∨ y = x₀ ∨ y ∈ A := by
  have := mem_of_dg_ind hy
  rwa [Finset.mem_insert, Finset.mem_insert] at this

theorem plus_reach (h : Sep G v A B) (hc : Conn G) (hv : 0 < dg G v) :
    ∀ (n : ℕ) (a : V), a ∈ A → 0 < dg G a → G.dist a v = n → (plus G v x₀ A).Reachable a v := by
  intro n
  induction n with
  | zero =>
    intro a ha ha0 hd
    have := ((hc a v ha0 hv).dist_eq_zero_iff).1 hd
    subst this; exact Reachable.refl _
  | succ n ih =>
    intro a ha ha0 hd
    have hne : a ≠ v := by rintro rfl; exact h.vA ha
    obtain ⟨w, hw, hdw⟩ := step (hc a v ha0 hv) hne
    have hadj : (plus G v x₀ A).Adj a w := by
      rw [← mem_nb, plus_side h ha, mem_nb]; exact hw
    rcases h.side ha hw with h1 | rfl
    · exact hadj.reachable.trans (ih w h1 (dg_pos hw.symm) (by omega))
    · exact hadj.reachable

theorem plus_conn (h : Sep G v A B) (hc : Conn G) (hx : x₀ ∈ B) (hv : G.Adj v x₀) : Conn (plus G v x₀ A) := by
  have key : ∀ y, 0 < dg (plus G v x₀ A) y → (plus G v x₀ A).Reachable y v := by
    intro y hy
    rcases plus_mem hy with rfl | rfl | h1
    · exact Reachable.refl _
    · exact (leaf_adj (plus_leaf h hx hv)).reachable
    · exact plus_reach h hc (dg_pos hv) _ y h1 (hy.trans_le (dg_mono plus_le y)) rfl
  exact fun a b ha hb => (key a ha).trans (key b hb).symm

theorem plus_sep (h : Sep G v A B) (hx : x₀ ∈ B) (hv : G.Adj v x₀) : Sep (plus G v x₀ A) v A {x₀} where
  vA := h.vA
  vB := by rw [Finset.mem_singleton]; exact hv.ne
  disj := by
    rw [Finset.disjoint_singleton_right]
    exact fun hh => Finset.disjoint_left.1 h.disj hh hx
  cover y hy := by rw [Finset.mem_singleton]; have := plus_mem hy; tauto
  no a ha b hb hab := by
    rw [Finset.mem_singleton] at hb
    subst hb
    exact h.no a ha b hx hab.1

theorem plus_R (h : Sep G v A B) (hx : x₀ ∈ B) (hv : G.Adj v x₀) :
    2 * R (plus G v x₀ A) = TT G A + 2 * gg ((nb G v ∩ A).card + 1) * (SS G v A + 1) := by
  have hl := plus_leaf h hx hv
  have hxA : x₀ ∉ A := fun hh => Finset.disjoint_left.1 h.disj hh hx
  have hdA : ∀ a ∈ A, dg (plus G v x₀ A) a = dg G a := fun a ha => by unfold dg; rw [plus_side h ha]
  rw [(plus_sep h hx hv).R_eq, plus_dg_centre h hx hv]
  have e1 : TT (plus G v x₀ A) A = TT G A := by
    unfold TT
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [plus_side h hu]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [hdA u hu, hdA w (Finset.mem_inter.1 hw).2]
  have e2 : TT (plus G v x₀ A) {x₀} = 0 := by
    unfold TT
    rw [Finset.sum_singleton, hl]
    have : ({v} : Finset V) ∩ {x₀} = ∅ := by
      ext w; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl; exact hv.ne
    rw [this, Finset.sum_empty]
  have e3 : SS (plus G v x₀ A) v A = SS G v A := by
    unfold SS
    rw [plus_centre hv, Finset.insert_inter_of_notMem hxA, Finset.inter_assoc, Finset.inter_self]
    exact Finset.sum_congr rfl fun w hw => by rw [hdA w (Finset.mem_inter.1 hw).2]
  have e4 : SS (plus G v x₀ A) v {x₀} = 1 := by
    unfold SS
    have : nb (plus G v x₀ A) v ∩ {x₀} = {x₀} := by
      rw [plus_centre hv]; ext w; simp
    rw [this, Finset.sum_singleton, leaf_dg hl, gg_one]
  rw [e1, e2, e3, e4]; ring

end side

end RandicRadius
