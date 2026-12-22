import GraphConjectures.RandicRadius.Split

/-!
# Bridges, cut vertices, and the general estimate for deleting edges at a vertex
-/

open Finset SimpleGraph

namespace RandicRadius

variable {V : Type*} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}

theorem exists_leaf {y : V} (h : dg G y = 1) : ∃ u, nb G y = {u} := Finset.card_eq_one.1 h

theorem dg_ge_two {y a b : V} (ha : G.Adj y a) (hb : G.Adj y b) (hab : a ≠ b) : 2 ≤ dg G y := by
  have : ({a, b} : Finset V) ⊆ nb G y := by
    intro w hw
    rw [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact mem_nb.2 ha
    · exact mem_nb.2 hb
  have h1 := Finset.card_le_card this
  rwa [Finset.card_pair hab] at h1

theorem exists_other {u v : V} (h : 2 ≤ dg G u) : ∃ w, G.Adj u w ∧ w ≠ v := by
  obtain ⟨w, hw, hwv⟩ := Finset.exists_mem_ne (show 1 < (nb G u).card from h) v
  exact ⟨w, mem_nb.1 hw, hwv⟩

namespace Cex
variable {r : ℕ} {x : V}

/-- Step (3): an edge between two vertices of degree at least two is not a bridge. -/
theorem conn_edge (h : Cex G r x) {u v : V} (huv : G.Adj u v) (hu : 2 ≤ dg G u) (hv : 2 ≤ dg G v) :
    Conn (star G u {v}) := by
  classical
  by_contra hcon
  set K := star G u {v} with hK
  have hvN : ({v} : Finset V) ⊆ nb G u := by rw [Finset.singleton_subset_iff, mem_nb]; exact huv
  have hKadj : ∀ {a b}, G.Adj a b → ¬(a = u ∧ b = v) → ¬(b = u ∧ a = v) → K.Adj a b := by
    intro a b hab h1 h2
    exact ⟨hab, fun hh => h1 ⟨hh.1, by simpa using hh.2⟩, fun hh => h2 ⟨hh.1, by simpa using hh.2⟩⟩
  have hnr : ¬ K.Reachable u v := by
    intro hr
    apply hcon
    intro a b ha hb
    refine reach_of_map (G := G) (H := K) id (fun a b hab => ?_)
      (h.conn a b (ha.trans_le (dg_mono (star_le _ _ _) a)) (hb.trans_le (dg_mono (star_le _ _ _) b)))
    by_cases h1 : a = u ∧ b = v
    · rw [h1.1, h1.2]; exact hr
    · by_cases h2 : b = u ∧ a = v
      · rw [h2.1, h2.2]; exact hr.symm
      · exact (hKadj hab h1 h2).reachable
  set A : Finset V := Finset.univ.filter fun y => 0 < dg G y ∧ y ≠ u ∧ K.Reachable u y with hA
  set B : Finset V := Finset.univ.filter fun y => 0 < dg G y ∧ ¬ K.Reachable u y with hB
  have mA : ∀ y, y ∈ A ↔ 0 < dg G y ∧ y ≠ u ∧ K.Reachable u y := fun y => by simp [hA]
  have mB : ∀ y, y ∈ B ↔ 0 < dg G y ∧ ¬ K.Reachable u y := fun y => by simp [hB]
  have hS : Sep G u A B := {
    vA := fun hh => ((mA u).1 hh).2.1 rfl
    vB := fun hh => ((mB u).1 hh).2 (Reachable.refl _)
    disj := by
      rw [Finset.disjoint_left]
      exact fun y h1 h2 => ((mB y).1 h2).2 ((mA y).1 h1).2.2
    cover := fun y hy => by
      by_cases h1 : y = u
      · exact Or.inl h1
      · by_cases h2 : K.Reachable u y
        · exact Or.inr (Or.inl ((mA y).2 ⟨hy, h1, h2⟩))
        · exact Or.inr (Or.inr ((mB y).2 ⟨hy, h2⟩))
    no := fun a ha b hb hab => by
      have h1 := (mA a).1 ha
      have h2 := (mB b).1 hb
      have hbu : b ≠ u := by rintro rfl; exact h2.2 (Reachable.refl _)
      exact h2.2 (h1.2.2.trans (hKadj hab (fun hh => h1.2.1 hh.1) (fun hh => hbu hh.1)).reachable) }
  have hvB : v ∈ B := (mB v).2 ⟨by omega, hnr⟩
  obtain ⟨u₀, hu₀, hu₀v⟩ := exists_other (v := v) hu
  have hu₀K : K.Adj u u₀ := hKadj hu₀ (fun hh => hu₀v hh.2) (fun hh => hu₀.ne' hh.1)
  have hu₀A : u₀ ∈ A := (mA u₀).2 ⟨dg_pos hu₀.symm, hu₀.ne', hu₀K.reachable⟩
  have hq : nb G u ∩ B = {v} := by
    ext w
    rw [Finset.mem_inter, mem_nb, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra hwv
      exact ((mB w).1 h2).2 (hKadj h1 (fun hh => hwv hh.2) (fun hh => h1.ne' hh.1)).reachable
    · rintro rfl; exact ⟨huv, hvB⟩
  have hq1 : (nb G u ∩ B).card = 1 := by rw [hq]; simp
  refine h.cut hS hu₀A hu₀ hvB huv (fun y hy => ((mA y).1 hy).1) (fun y hy => ((mB y).1 hy).1) ?_ ?_
    (Or.inr (Or.inr hq1)) (num_bridge hS hu₀A hu₀ hvB huv hq1 hu)
  · refine sz_lt plus_le (v := v) ?_
    rw [leaf_dg (plus_leaf hS hvB huv)]; omega
  · by_cases h2 : 2 ≤ dg G u₀
    · refine sz_lt plus_le (v := u₀) ?_
      rw [leaf_dg (plus_leaf hS.symm hu₀A hu₀)]; omega
    · refine sz_lt plus_le (v := u) ?_
      obtain ⟨a, ha⟩ := exists_leaf (G := G) (y := u₀) (by have := dg_pos hu₀.symm; omega)
      have : u ∈ nb G u₀ := mem_nb.2 hu₀.symm
      rw [ha, Finset.mem_singleton] at this
      have h3 := h.three_le_dg (z := u₀) (s := u) (by rw [ha, this])
      rw [plus_dg_centre hS.symm hu₀A hu₀, hq1]; omega

/-- Step (5), first part: a vertex whose neighbours have at least the same degree is not a cut vertex. -/
theorem conn_vertex (h : Cex G r x) {v : V} (hv : 2 ≤ dg G v) (hmin : ∀ w, G.Adj v w → dg G v ≤ dg G w)
    (hxv : x ≠ v) : Conn (star G v (nb G v)) := by
  classical
  by_contra hcon
  set K := star G v (nb G v) with hK
  have hKadj : ∀ {a b}, G.Adj a b → a ≠ v → b ≠ v → K.Adj a b := fun hab h1 h2 =>
    ⟨hab, fun hh => h1 hh.1, fun hh => h2 hh.1⟩
  unfold Conn at hcon
  push Not at hcon
  obtain ⟨a, b, ha, hb, hab⟩ := hcon
  have hKv : dg K v = 0 := by rw [hK, dg_star_center (Finset.Subset.refl _)]; unfold dg; omega
  have hav : a ≠ v := by rintro rfl; omega
  have hbv : b ≠ v := by rintro rfl; omega
  have ha0 := ha.trans_le (dg_mono (star_le G v (nb G v)) a)
  have hb0 := hb.trans_le (dg_mono (star_le G v (nb G v)) b)
  set A : Finset V := Finset.univ.filter fun y => 0 < dg G y ∧ y ≠ v ∧ K.Reachable a y with hA
  set B : Finset V := Finset.univ.filter fun y => 0 < dg G y ∧ y ≠ v ∧ ¬ K.Reachable a y with hB
  have mA : ∀ y, y ∈ A ↔ 0 < dg G y ∧ y ≠ v ∧ K.Reachable a y := fun y => by simp [hA]
  have mB : ∀ y, y ∈ B ↔ 0 < dg G y ∧ y ≠ v ∧ ¬ K.Reachable a y := fun y => by simp [hB]
  have hS : Sep G v A B := {
    vA := fun hh => ((mA v).1 hh).2.1 rfl
    vB := fun hh => ((mB v).1 hh).2.1 rfl
    disj := by
      rw [Finset.disjoint_left]
      exact fun y h1 h2 => ((mB y).1 h2).2.2 ((mA y).1 h1).2.2
    cover := fun y hy => by
      by_cases h1 : y = v
      · exact Or.inl h1
      · by_cases h2 : K.Reachable a y
        · exact Or.inr (Or.inl ((mA y).2 ⟨hy, h1, h2⟩))
        · exact Or.inr (Or.inr ((mB y).2 ⟨hy, h1, h2⟩))
    no := fun c hc d hd hcd => by
      have h1 := (mA c).1 hc
      have h2 := (mB d).1 hd
      exact h2.2.2 (h1.2.2.trans (hKadj hcd h1.2.1 h2.2.1).reachable) }
  have hv0 : 0 < dg G v := by omega
  obtain ⟨u₀, hu₀A, hu₀⟩ := hS.exists_nbr h.conn hv0 _ a ((mA a).2 ⟨ha0, hav, Reachable.refl _⟩) ha0 rfl
  obtain ⟨x₀, hx₀B, hx₀⟩ := hS.symm.exists_nbr h.conn hv0 _ b ((mB b).2 ⟨hb0, hbv, hab⟩) hb0 rfl
  refine h.cut hS hu₀A hu₀ hx₀B hx₀ (fun y hy => ((mA y).1 hy).1) (fun y hy => ((mB y).1 hy).1) ?_ ?_
    (Or.inl hxv) (num_cut hS hu₀A hu₀ hx₀B hx₀ hmin)
  · refine sz_lt plus_le (v := x₀) ?_
    rw [leaf_dg (plus_leaf hS hx₀B hx₀)]; have := hmin x₀ hx₀; omega
  · refine sz_lt plus_le (v := u₀) ?_
    rw [leaf_dg (plus_leaf hS.symm hu₀A hu₀)]; have := hmin u₀ hu₀; omega

theorem congr_max (h : Cex G r x) {x' : V} (hx : dg G x' = dg G x) : Cex G r x' where
  conn := h.conn
  big := h.big
  max u := by rw [hx]; exact h.max u
  pos := by rw [hx]; exact h.pos
  lt := by rw [hx]; exact h.lt
  ih := h.ih

/-- Step (4): deleting an edge between two vertices of degree at least two increases the Randić index, if a vertex of
maximum degree is not affected. -/
theorem edge_lt (h : Cex G r x) {u v : V} (huv : G.Adj u v) (hu : 2 ≤ dg G u) (hv : 2 ≤ dg G v)
    (hxu : x ≠ u) (hxv : x ≠ v) : R G < R (star G u {v}) := by
  have hvN : ({v} : Finset V) ⊆ nb G u := by rw [Finset.singleton_subset_iff, mem_nb]; exact huv
  have hc := h.conn_edge huv hu hv
  have d1 : dg (star G u {v}) u = dg G u - 1 := by rw [dg_star_center hvN, Finset.card_singleton]
  have d2 : dg (star G u {v}) v = dg G v - 1 := dg_star_mem hvN (by simp)
  have d3 : ∀ y, y ≠ u → y ≠ v → dg (star G u {v}) y = dg G y := fun y h1 h2 => dg_star_other (by simpa using h2) h1
  have hb : Big (star G u {v}) r := by
    refine h.big.mono (star_le _ _ _) hc fun y hy => ?_
    by_cases h1 : y = u
    · rw [h1, d1]; omega
    · by_cases h2 : y = v
      · rw [h2, d2]; omega
      · rw [d3 y h1 h2]; exact hy
  have hs : sz (star G u {v}) < sz G := sz_lt (star_le _ _ _) (v := u) (by rw [d1]; omega)
  have := h.ih _ hs hc r hb x (by rw [d3 x hxu hxv]; exact h.pos)
  rw [d3 x hxu hxv] at this
  linarith [h.lt]

end Cex

/-! ### The estimate for deleting edges at a vertex of smallest degree -/

/-- `v` has the smallest degree among the vertices of degree at least two. -/
def MinCore (G : SimpleGraph V) (v : V) : Prop := 2 ≤ dg G v ∧ ∀ u, 2 ≤ dg G u → dg G v ≤ dg G u

/-- number of leaves at `u` -/
noncomputable def lf (G : SimpleGraph V) (u : V) : ℕ := ((nb G u).filter fun y => dg G y = 1).card

theorem inner_le {v u : V} {S : Finset V} (hm : MinCore G v) (hS : S ⊆ nb G v) (hu : u ∈ S) {k : ℕ}
    (hk : ((S.filter fun y => 2 ≤ dg G y).erase u).card ≤ k) :
    ∑ y ∈ (nb G u).erase v, (gg (dg (star G v S) y) + gg (dg G y)) / 2 ≤
      ((dg G u : ℝ) - 1) * gg (dg G v) + lf G u * (1 - gg (dg G v)) + k * (DD (dg G v) / 2) := by
  classical
  have hvu : G.Adj v u := mem_nb.1 (hS hu)
  have hv2 := hm.1
  have key : ∀ y ∈ (nb G u).erase v, (gg (dg (star G v S) y) + gg (dg G y)) / 2 ≤
      gg (dg G v) + (if dg G y = 1 then 1 - gg (dg G v) else 0) + (if y ∈ S then DD (dg G v) / 2 else 0) := by
    intro y hy
    rw [Finset.mem_erase, mem_nb] at hy
    by_cases h1 : dg G y = 1
    · have hyS : y ∉ S := fun hh => by
        have := dg_ge_two (G := G) (mem_nb.1 (hS hh)).symm hy.2.symm hvu.ne
        omega
      rw [ite_eq_left h1, ite_eq_right hyS, dg_star_other hyS hy.1, h1, gg_one]; linarith
    · have hy2 : 2 ≤ dg G y := by have := dg_pos hy.2.symm; omega
      have h2 := hm.2 y hy2
      have h3 : gg (dg G y) ≤ gg (dg G v) := gg_anti (by omega) h2
      rw [ite_eq_right h1]
      by_cases hyS : y ∈ S
      · have h4 : gg (dg G y - 1) ≤ gg (dg G v - 1) := gg_anti (by omega) (by omega)
        rw [ite_eq_left hyS, dg_star_mem hS hyS]
        unfold DD; linarith
      · rw [ite_eq_right hyS, dg_star_other hyS hy.1]; linarith
  refine (Finset.sum_le_sum key).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have c1 : (((nb G u).erase v).card : ℝ) = (dg G u : ℝ) - 1 := by
    have h1 : ((nb G u).erase v).card + 1 = dg G u := Finset.card_erase_add_one (mem_nb.2 hvu.symm)
    have h2 : (((nb G u).erase v).card : ℝ) + 1 = dg G u := by exact_mod_cast h1
    linarith
  have c2 : (((nb G u).erase v).filter fun y => dg G y = 1).card = lf G u := by
    unfold lf
    congr 1
    ext y; rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, a⟩, b⟩; exact ⟨a, b⟩
    · rintro ⟨a, b⟩; exact ⟨⟨fun hh => by rw [hh] at b; omega, a⟩, b⟩
  have c3 : ((((nb G u).erase v).filter fun y => y ∈ S).card : ℝ) ≤ k := by
    have h1 : (((nb G u).erase v).filter fun y => y ∈ S) ⊆ (S.filter fun y => 2 ≤ dg G y).erase u := by
      intro y hy
      rw [Finset.mem_filter, Finset.mem_erase, mem_nb] at hy
      refine Finset.mem_erase.2 ⟨hy.1.2.ne', Finset.mem_filter.2 ⟨hy.2, ?_⟩⟩
      exact dg_ge_two (mem_nb.1 (hS hy.2)).symm hy.1.2.symm hvu.ne
    exact_mod_cast (Finset.card_le_card h1).trans hk
  rw [c1, c2]
  have h5 : 0 ≤ DD (dg G v) / 2 := by have := DD_nonneg hv2; linarith
  linarith [mul_le_mul_of_nonneg_right c3 h5]

/-- lower bound for the contribution of `u` -/
theorem term_ge {v u : V} {S : Finset V} (hm : MinCore G v) (hS : S ⊆ nb G v) (hu : u ∈ S) (hu2 : 2 ≤ dg G u)
    {k : ℕ} (hk : ((S.filter fun y => 2 ≤ dg G y).erase u).card ≤ k) :
    gg (dg G v) * ee (dg G u) - DD (dg G u) * (lf G u * (1 - gg (dg G v)) + k * (DD (dg G v) / 2)) ≤
      gg (dg G v) * gg (dg G u) -
        DD (dg G u) * ∑ y ∈ (nb G u).erase v, (gg (dg (star G v S) y) + gg (dg G y)) / 2 := by
  have h1 := mul_le_mul_of_nonneg_left (inner_le hm hS hu hk) (DD_nonneg hu2)
  have h2 := gg_sub (dg G u) (by omega)
  rw [← h2]
  linarith

end RandicRadius
