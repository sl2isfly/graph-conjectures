import GraphConjectures.RandicRadius.Quad

/-!
# Centres and doubled distances

A centre is a vertex or the midpoint of an edge.  It is given by a pair `a`, `b` with `a = b` or `a ~ b`; `DC G a b y` is twice
the distance from the centre to `y`.  `Big G r` says that every centre has distance at least `r/2` from some vertex, i.e. the
radius of `G` (with midpoints of edges allowed as centres) is at least `r/2`.  Isolated vertices are ignored.
-/

open Finset SimpleGraph

namespace RandicRadius

variable {V : Type*} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}

/-- `G` is connected, apart from isolated vertices. -/
def Conn (G : SimpleGraph V) : Prop := ∀ a b, 0 < dg G a → 0 < dg G b → G.Reachable a b

def IsC (G : SimpleGraph V) (a b : V) : Prop := (a = b ∧ 0 < dg G a) ∨ G.Adj a b

noncomputable def DC (G : SimpleGraph V) (a b y : V) : ℕ :=
  2 * min (G.dist a y) (G.dist b y) + if a = b then 0 else 1

def Big (G : SimpleGraph V) (r : ℕ) : Prop := ∀ a b, IsC G a b → ∃ y, 0 < dg G y ∧ r ≤ DC G a b y

theorem IsC.left {a b : V} (h : IsC G a b) : 0 < dg G a := by
  rcases h with ⟨_, h⟩ | h
  · exact h
  · exact dg_pos h

theorem IsC.right {a b : V} (h : IsC G a b) : 0 < dg G b := by
  rcases h with ⟨rfl, h⟩ | h
  · exact h
  · exact dg_pos h.symm

theorem IsC.self {a : V} (h : 0 < dg G a) : IsC G a a := Or.inl ⟨rfl, h⟩

theorem IsC.mono (h : H ≤ G) {a b : V} (hc : IsC H a b) : IsC G a b := by
  rcases hc with ⟨h1, h2⟩ | h1
  · exact Or.inl ⟨h1, h2.trans_le (dg_mono h a)⟩
  · exact Or.inr (h h1)

theorem DC_self (a y : V) : DC G a a y = 2 * G.dist a y := by simp [DC]

theorem DC_adj {a b : V} (h : G.Adj a b) (y : V) : DC G a b y = 2 * min (G.dist a y) (G.dist b y) + 1 := by
  simp [DC, h.ne]

/-- first step of a geodesic -/
theorem step {u v : V} (hr : G.Reachable u v) (h : u ≠ v) : ∃ w, G.Adj u w ∧ G.dist w v + 1 = G.dist u v := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  cases p with
  | nil => exact absurd rfl h
  | cons ha q =>
    rename_i w
    refine ⟨w, ha, ?_⟩
    rw [Walk.length_cons] at hp
    have h1 : G.dist w v ≤ q.length := dist_le q
    have h2 := (ha.reachable).dist_triangle_left v
    have h3 : G.dist u w = 1 := dist_eq_one_iff_adj.2 ha
    omega

/-- distances change by at most one along an edge -/
theorem dist_adj {u w y : V} (h : G.Adj u w) : G.dist u y ≤ G.dist w y + 1 := by
  have h2 := (h.reachable).dist_triangle_left y
  have h3 : G.dist u w = 1 := dist_eq_one_iff_adj.2 h
  omega

theorem dist_adj' {u w y : V} (h : G.Adj u w) : G.dist y u ≤ G.dist y w + 1 := by
  rw [dist_comm (u := y), dist_comm (u := y)]; exact dist_adj h

theorem DC_step {a b y y' : V} (h : G.Adj y y') : DC G a b y' ≤ DC G a b y + 2 := by
  have h1 := dist_adj' (y := a) h.symm
  have h2 := dist_adj' (y := b) h.symm
  unfold DC; omega

/-- A `1`-Lipschitz function gives a lower bound for the distance. -/
theorem lip (φ : V → ℤ) (hφ : ∀ a b, G.Adj a b → φ b ≤ φ a + 1) {a b : V} (hr : G.Reachable a b) :
    φ b - φ a ≤ G.dist a b := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  rw [← hp]
  clear hp
  induction p with
  | nil => simp
  | cons ha q ih =>
    have h1 := hφ _ _ ha
    have h2 := ih q.reachable
    rw [Walk.length_cons]; push_cast; linarith

theorem DC_mono (h : H ≤ G) (hc : Conn H) {a b y : V} (hab : IsC H a b) (hy : 0 < dg H y) :
    DC G a b y ≤ DC H a b y := by
  have h1 := (hc a y hab.left hy).dist_anti h
  have h2 := (hc b y hab.right hy).dist_anti h
  unfold DC; omega

theorem Big.mono {r : ℕ} (hb : Big G r) (h : H ≤ G) (hc : Conn H) (hs : ∀ y, 0 < dg G y → 0 < dg H y) :
    Big H r := by
  intro a b hab
  obtain ⟨y, hy, hr⟩ := hb a b (hab.mono h)
  exact ⟨y, hs y hy, hr.trans (DC_mono h hc hab (hs y hy))⟩

/-- Move a centre half a step towards `t`. -/
theorem half_step (hc : Conn G) {a b t : V} (hab : IsC G a b) (ht : 0 < dg G t) (h : 1 ≤ DC G a b t) :
    ∃ a' b', IsC G a' b' ∧ DC G a' b' t + 1 ≤ DC G a b t ∧ ∀ y, DC G a' b' y ≤ DC G a b y + 1 := by
  rcases hab with ⟨rfl, ha⟩ | hab
  · rw [DC_self] at h
    have hne : a ≠ t := by rintro rfl; simp at h
    obtain ⟨w, hw, hd⟩ := step (hc a t ha ht) hne
    refine ⟨a, w, Or.inr hw, ?_, fun y => ?_⟩
    · rw [DC_adj hw, DC_self]; omega
    · rw [DC_adj hw, DC_self]; omega
  · rcases le_total (G.dist a t) (G.dist b t) with h1 | h1
    · refine ⟨a, a, IsC.self (dg_pos hab), ?_, fun y => ?_⟩
      · rw [DC_adj hab, DC_self]; omega
      · have := dist_adj (y := y) hab
        rw [DC_adj hab, DC_self]; omega
    · refine ⟨b, b, IsC.self (dg_pos hab.symm), ?_, fun y => ?_⟩
      · rw [DC_adj hab, DC_self]; omega
      · have := dist_adj (y := y) hab.symm
        rw [DC_adj hab, DC_self]; omega

/-- distance from a leaf -/
theorem dist_leaf {z u y : V} (hz : nb G z = {u}) (hr : G.Reachable z y) (hy : y ≠ z) :
    G.dist z y = G.dist u y + 1 := by
  obtain ⟨w, hw, hd⟩ := step hr (Ne.symm hy)
  have : w ∈ nb G z := mem_nb.2 hw
  rw [hz, Finset.mem_singleton] at this
  subst this; omega

theorem leaf_adj {z u : V} (hz : nb G z = {u}) : G.Adj z u := mem_nb.1 (by rw [hz]; simp)

theorem leaf_dg {z u : V} (hz : nb G z = {u}) : dg G z = 1 := by unfold dg; rw [hz]; simp

/-- The centre can be chosen outside a given pendant edge `u z`. -/
theorem centre_off_leaf (hc : Conn G) {u z : V} (hz : nb G z = {u}) (hu : 2 ≤ dg G u) {A B : V}
    (hAB : IsC G A B) {M : ℕ} (hM : ∀ y, 0 < dg G y → DC G A B y ≤ M) :
    ∃ A' B', IsC G A' B' ∧ (∀ y, 0 < dg G y → DC G A' B' y ≤ M) ∧ DC G A' B' u + 2 ≤ M := by
  have hzu := leaf_adj hz
  have hz1 : 0 < dg G z := dg_pos hzu
  have hu1 : 0 < dg G u := dg_pos hzu.symm
  have hduz : G.dist u z = 1 := dist_eq_one_iff_adj.2 hzu.symm
  -- another neighbour of `u`
  obtain ⟨w, hw, hwz⟩ : ∃ w ∈ nb G u, w ≠ z := by
    have : 1 < (nb G u).card := hu
    exact Finset.exists_mem_ne this z
  rw [mem_nb] at hw
  have hw1 : 0 < dg G w := dg_pos hw.symm
  have hduw : G.dist u w = 1 := dist_eq_one_iff_adj.2 hw
  have hzw := dist_leaf hz (hc z w hz1 hw1) hwz
  by_cases h : A = z ∨ B = z
  · -- move the centre to `u`
    have key : ∀ y, 0 < dg G y → y ≠ z → DC G u u y + 1 ≤ DC G A B y := by
      intro y hy hyz
      have h1 := dist_leaf hz (hc z y hz1 hy) hyz
      rw [DC_self]
      rcases hAB with ⟨rfl, _⟩ | hAB
      · have : A = z := by tauto
        subst this
        rw [DC_self]; omega
      · rcases h with rfl | rfl
        · have : B ∈ nb G A := mem_nb.2 hAB
          rw [hz, Finset.mem_singleton] at this
          subst this
          rw [DC_adj hAB]; omega
        · have : A ∈ nb G B := mem_nb.2 hAB.symm
          rw [hz, Finset.mem_singleton] at this
          subst this
          rw [DC_adj hAB]; omega
    have hM2 : 3 ≤ M := by
      have h1 := key w hw1 hwz
      have h2 := hM w hw1
      rw [DC_self, hduw] at h1
      omega
    refine ⟨u, u, IsC.self hu1, fun y hy => ?_, ?_⟩
    · by_cases hyz : y = z
      · subst hyz; rw [DC_self, hduz]; omega
      · have := key y hy hyz
        have := hM y hy
        omega
    · rw [DC_self, dist_self]; omega
  · push Not at h
    refine ⟨A, B, hAB, hM, ?_⟩
    have h1 := hM z hz1
    have h2 := dist_leaf hz (hc z A hz1 hAB.left) h.1
    have h3 := dist_leaf hz (hc z B hz1 hAB.right) h.2
    rw [dist_comm, dist_comm (u := u)] at h2 h3
    unfold DC at h1 ⊢
    omega

end RandicRadius
