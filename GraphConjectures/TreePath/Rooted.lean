import Mathlib

/-!
# Rooted trees as families of chains

For a tree `T` and a root `c` let `C u` be the set of vertices on the path from `u` to `c`.  All that we use
about trees is collected in the structure `Rooted` and in the formula
`dist u w = |C u \ C w| + |C w \ C u|`.
-/

open Finset SimpleGraph

namespace TreePath

variable {V : Type*} [DecidableEq V]

/-- The vertices between `u` and the root, for every vertex `u` of a rooted tree. -/
structure Rooted (V : Type*) [DecidableEq V] where
  c : V
  C : V → Finset V
  self_mem : ∀ u, u ∈ C u
  root_mem : ∀ u, c ∈ C u
  trans : ∀ {u v}, v ∈ C u → C v ⊆ C u
  antisymm : ∀ {u v}, v ∈ C u → u ∈ C v → u = v
  chain : ∀ {u v w}, v ∈ C u → w ∈ C u → v ∈ C w ∨ w ∈ C v

variable [Fintype V] {T : SimpleGraph V}

/-- the vertices on geodesics from `u` to `c` -/
noncomputable def geo (T : SimpleGraph V) (c u : V) : Finset V :=
  Finset.univ.filter fun v => T.dist u v + T.dist v c = T.dist u c

theorem mem_geo {c u v : V} : v ∈ geo T c u ↔ T.dist u v + T.dist v c = T.dist u c := by
  simp [geo]

/-- first step of a geodesic -/
theorem exists_step (hT : T.Connected) {u v : V} (h : u ≠ v) :
    ∃ w, T.Adj u w ∧ T.dist w v + 1 = T.dist u v := by
  obtain ⟨p, hp⟩ := hT.exists_walk_length_eq_dist u v
  cases p with
  | nil => exact absurd rfl h
  | cons ha q =>
    rename_i w
    refine ⟨w, ha, ?_⟩
    rw [Walk.length_cons] at hp
    have h1 : T.dist w v ≤ q.length := dist_le q
    have h2 : T.dist u v ≤ T.dist u w + T.dist w v := hT.dist_triangle
    have h3 : T.dist u w = 1 := dist_eq_one_iff_adj.2 ha
    omega

/-- In a tree every vertex has only one neighbour that is closer to the root. -/
theorem parent_unique (hT : T.IsTree) {c u w w' : V} (h1 : T.Adj u w) (h2 : T.Adj u w')
    (d1 : T.dist w c + 1 = T.dist u c) (d2 : T.dist w' c + 1 = T.dist u c) : w = w' := by
  have key : ∀ {x : V} (hx : T.Adj u x), T.dist x c + 1 = T.dist u c →
      ∃ p : T.Walk u c, p.IsPath ∧ p.snd = x := by
    intro x hx dx
    obtain ⟨p, hp, hl⟩ := hT.connected.exists_path_of_dist x c
    have hu : u ∉ p.support := by
      intro hmem
      have h3 : p.length = (p.takeUntil u hmem).length + (p.dropUntil u hmem).length := by
        rw [← Walk.length_append, Walk.take_spec]
      have h4 := dist_le (p.dropUntil u hmem)
      omega
    exact ⟨Walk.cons hx p, hp.cons hu, by simp⟩
  obtain ⟨p, hp, e⟩ := key h1 d1
  obtain ⟨p', hp', e'⟩ := key h2 d2
  have : p = p' := congrArg Subtype.val ((hT.isAcyclic.subsingleton_path _ _).elim ⟨p, hp⟩ ⟨p', hp'⟩)
  rw [← e, ← e', this]

/-- One step towards the root removes one element from the chain. -/
theorem geo_insert (hT : T.IsTree) {c u w : V} (ha : T.Adj u w) (hd : T.dist w c + 1 = T.dist u c) :
    geo T c u = insert u (geo T c w) := by
  have hc := hT.connected
  have h1 : T.dist u w = 1 := dist_eq_one_iff_adj.2 ha
  ext v
  rw [Finset.mem_insert, mem_geo, mem_geo]
  constructor
  · intro hv
    by_cases huv : v = u
    · exact Or.inl huv
    · right
      obtain ⟨w', ha', hd'⟩ := exists_step hc (Ne.symm huv)
      have h2 : T.dist w' c ≤ T.dist w' v + T.dist v c := hc.dist_triangle
      have h3 : T.dist u c ≤ T.dist u w' + T.dist w' c := hc.dist_triangle
      have h4 : T.dist u w' = 1 := dist_eq_one_iff_adj.2 ha'
      have : w = w' := parent_unique hT ha ha' hd (by omega)
      subst this
      omega
  · rintro (rfl | hv)
    · simp
    · have h2 : T.dist u v ≤ T.dist u w + T.dist w v := hc.dist_triangle
      have h3 : T.dist u c ≤ T.dist u v + T.dist v c := hc.dist_triangle
      omega

theorem self_mem_geo (c u : V) : u ∈ geo T c u := by rw [mem_geo]; simp

theorem root_mem_geo (c u : V) : c ∈ geo T c u := by rw [mem_geo]; simp

theorem geo_trans (hT : T.IsTree) {c u v : V} (hv : v ∈ geo T c u) : geo T c v ⊆ geo T c u := by
  intro w hw
  rw [mem_geo] at *
  have h2 : T.dist u w ≤ T.dist u v + T.dist v w := hT.connected.dist_triangle
  have h3 : T.dist u c ≤ T.dist u w + T.dist w c := hT.connected.dist_triangle
  omega

theorem geo_antisymm (hT : T.IsTree) {c u v : V} (hv : v ∈ geo T c u) (hu : u ∈ geo T c v) : u = v := by
  rw [mem_geo] at *
  have : T.dist u v = 0 := by
    have : T.dist v u = T.dist u v := dist_comm
    omega
  exact (hT.connected.dist_eq_zero_iff).1 this

theorem geo_chain (hT : T.IsTree) {c : V} : ∀ (n : ℕ) {u v w : V}, T.dist u c = n →
    v ∈ geo T c u → w ∈ geo T c u → v ∈ geo T c w ∨ w ∈ geo T c v := by
  intro n
  induction n with
  | zero =>
    intro u v w hn hv hw
    rw [mem_geo] at hv hw
    have h1 : T.dist u v = 0 := by omega
    have h2 : T.dist u w = 0 := by omega
    rw [hT.connected.dist_eq_zero_iff] at h1 h2
    subst h1; subst h2
    exact Or.inl (self_mem_geo c _)
  | succ n ih =>
    intro u v w hn hv hw
    have huc : u ≠ c := by rintro rfl; simp at hn
    obtain ⟨x, ha, hd⟩ := exists_step hT.connected huc
    have hins := geo_insert hT ha hd
    by_cases h1 : v = u
    · subst h1; exact Or.inr hw
    by_cases h2 : w = u
    · subst h2; exact Or.inl hv
    rw [hins, Finset.mem_insert] at hv hw
    exact ih (by omega) (hv.resolve_left h1) (hw.resolve_left h2)

/-- The chains of the tree `T` with root `c`. -/
noncomputable def rootedAt (hT : T.IsTree) (c : V) : Rooted V where
  c := c
  C := geo T c
  self_mem := self_mem_geo c
  root_mem := root_mem_geo c
  trans := geo_trans hT
  antisymm := geo_antisymm hT
  chain := fun hv hw => geo_chain hT _ rfl hv hw

namespace Rooted

variable (R : Rooted V)

/-- the distance that belongs to a family of chains -/
def d (u w : V) : ℕ := (R.C u \ R.C w).card + (R.C w \ R.C u).card

omit [Fintype V] in
theorem d_comm (u w : V) : R.d u w = R.d w u := by unfold d; omega

omit [Fintype V] in
theorem d_triangle (u v w : V) : R.d u w ≤ R.d u v + R.d v w := by
  have key : ∀ A B C : Finset V, (A \ C).card ≤ (A \ B).card + (B \ C).card := by
    intro A B C
    refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_union] at *
    by_cases h : x ∈ B
    · exact Or.inr ⟨h, hx.2⟩
    · exact Or.inl ⟨hx.1, h⟩
  have h1 := key (R.C u) (R.C v) (R.C w)
  have h2 := key (R.C w) (R.C v) (R.C u)
  unfold d; omega

end Rooted

theorem not_mem_geo_of_step (_hT : T.IsTree) {c u w : V} (ha : T.Adj u w)
    (hd : T.dist w c + 1 = T.dist u c) : u ∉ geo T c w := by
  rw [mem_geo]
  have : T.dist w u = 1 := dist_eq_one_iff_adj.2 ha.symm
  omega

theorem d_adj (hT : T.IsTree) (c : V) {u w : V} (ha : T.Adj u w) : (rootedAt hT c).d u w = 1 := by
  have key : ∀ {u w : V}, T.Adj u w → T.dist w c + 1 = T.dist u c → (rootedAt hT c).d u w = 1 := by
    intro u w ha hd
    unfold Rooted.d rootedAt
    simp only
    have h1 := not_mem_geo_of_step hT ha hd
    rw [geo_insert hT ha hd, Finset.insert_sdiff_of_notMem _ h1, Finset.sdiff_self,
      Finset.sdiff_eq_empty_iff_subset.2 (Finset.subset_insert _ _)]
    simp
  rcases hT.dist_eq_dist_add_one_of_adj c ha with h | h
  · exact key ha (by rw [dist_comm (u := w), dist_comm (u := u)]; omega)
  · rw [Rooted.d_comm]
    exact key ha.symm (by rw [dist_comm (u := w), dist_comm (u := u)]; omega)

theorem d_le_length (hT : T.IsTree) (c : V) {u w : V} (p : T.Walk u w) :
    (rootedAt hT c).d u w ≤ p.length := by
  induction p with
  | nil => simp [Rooted.d]
  | cons ha q ih =>
    have := (rootedAt hT c).d_triangle _ _ _ |>.trans (Nat.add_le_add (d_adj hT c ha).le ih)
    rw [Walk.length_cons]
    omega

theorem dist_le_d (hT : T.IsTree) (c : V) : ∀ (n : ℕ) (u w : V), (rootedAt hT c).d u w = n →
    T.dist u w ≤ n := by
  intro n
  induction n with
  | zero =>
    intro u w h
    unfold Rooted.d at h
    have h1 : (rootedAt hT c).C u ⊆ (rootedAt hT c).C w := by
      rw [← Finset.sdiff_eq_empty_iff_subset, ← Finset.card_eq_zero]; omega
    have h2 : (rootedAt hT c).C w ⊆ (rootedAt hT c).C u := by
      rw [← Finset.sdiff_eq_empty_iff_subset, ← Finset.card_eq_zero]; omega
    have : u = w := (rootedAt hT c).antisymm (h2 ((rootedAt hT c).self_mem w)) (h1 ((rootedAt hT c).self_mem u))
    subst this; simp
  | succ n ih =>
    -- a step from a vertex that is not above the other one
    have key : ∀ {u w : V}, (rootedAt hT c).d u w = n + 1 → u ∉ geo T c w → T.dist u w ≤ n + 1 := by
      intro u w h hu
      have huc : u ≠ c := by rintro rfl; exact hu (root_mem_geo _ _)
      obtain ⟨x, ha, hd⟩ := exists_step hT.connected huc
      have hins := geo_insert hT ha hd
      have hx := not_mem_geo_of_step hT ha hd
      have h1 : (rootedAt hT c).d x w = n := by
        unfold Rooted.d rootedAt at h ⊢
        simp only at h ⊢
        rw [hins, Finset.insert_sdiff_of_notMem _ hu, Finset.card_insert_of_notMem, ] at h
        · have e : geo T c w \ insert u (geo T c x) = geo T c w \ geo T c x := by
            ext v
            simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
            constructor
            · rintro ⟨a, b, c⟩; exact ⟨a, c⟩
            · rintro ⟨a, b⟩; exact ⟨a, fun hv => hu (hv ▸ a), b⟩
          rw [e] at h; omega
        · intro hmem; exact hx (Finset.mem_sdiff.1 hmem).1
      have h2 := ih x w h1
      have h3 : T.dist u w ≤ T.dist u x + T.dist x w := hT.connected.dist_triangle
      have h4 : T.dist u x = 1 := dist_eq_one_iff_adj.2 ha
      omega
    intro u w h
    by_cases hu : u ∈ geo T c w
    · by_cases hw : w ∈ geo T c u
      · have : u = w := geo_antisymm hT hw hu
        subst this; simp
      · rw [dist_comm]
        exact key (by rw [Rooted.d_comm]; exact h) hw
    · exact key h hu

/-- The distance in a tree in terms of the chains to an arbitrary root. -/
theorem dist_eq (hT : T.IsTree) (c u w : V) : T.dist u w = (rootedAt hT c).d u w := by
  apply le_antisymm (dist_le_d hT c _ u w rfl)
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist u w
  rw [← hp]; exact d_le_length hT c p

end TreePath
