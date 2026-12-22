import GraphConjectures.RandicRadius.Thick

/-!
# A packing of balls
-/

open Finset SimpleGraph

namespace RandicRadius

variable {V : Type*} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}

namespace Cex
variable {r : ℕ} {x : V}

theorem cg_pos (h : Cex G r x) {v : V} (hv : v ∈ co G) : 0 < dg (cg G) v := by
  have := h.dg_cg_ge hv; omega

/-- a set of `m+1` vertices with pairwise distance at least three, and a centre near all of them -/
def Packed (G : SimpleGraph V) (x : V) (m : ℕ) : Prop :=
  ∃ T : Finset V, T.card = m + 1 ∧ T ⊆ co G ∧ x ∈ T ∧ (∀ p ∈ T, ∀ q ∈ T, p ≠ q → 3 ≤ (cg G).dist p q) ∧
    ∃ A B, IsC (cg G) A B ∧ ∀ p ∈ T, DC (cg G) A B p ≤ 3 * m

theorem pack (h : Cex G r x) : ∃ (T : Finset V) (k : ℕ), T.card = k + 1 ∧ T ⊆ co G ∧ x ∈ T ∧
    (∀ p ∈ T, ∀ q ∈ T, p ≠ q → 3 ≤ (cg G).dist p q) ∧ (∀ y ∈ co G, ∃ p ∈ T, (cg G).dist p y ≤ 2) ∧
    r ≤ 3 * k + 6 := by
  classical
  have hF := h.cg_conn
  have hxC : x ∈ co G := mem_co.2 h.two_le_max
  obtain ⟨m, hm, hm'⟩ : ∃ m, Packed G x m ∧ ¬ Packed G x (m + 1) := by
    by_contra hcon
    push Not at hcon
    have h0 : Packed G x 0 := ⟨{x}, by simp, by simpa using hxC, by simp, by
      intro p hp q hq hpq
      rw [Finset.mem_singleton] at hp hq
      exact absurd (hp.trans hq.symm) hpq, x, x, IsC.self (h.cg_pos hxC), by
      intro p hp
      rw [Finset.mem_singleton] at hp
      rw [hp, DC_self, SimpleGraph.dist_self]⟩
    have hall : ∀ m, Packed G x m := fun m => by
      induction m with
      | zero => exact h0
      | succ m ih => exact hcon m ih
    obtain ⟨T, hT, hTC, -⟩ := hall (co G).card
    have := Finset.card_le_card hTC
    omega
  obtain ⟨T, hT, hTC, hxT, hsep, A, B, hAB, hDC⟩ := hm
  have hcov : ∀ y ∈ co G, ∃ p ∈ T, (cg G).dist p y ≤ 2 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨y₀, hy₀, hy₀T⟩ := hcon
    set Y : Finset V := (co G).filter fun y => ∀ p ∈ T, 3 ≤ (cg G).dist p y with hY
    obtain ⟨⟨p, y⟩, hpy, hmin⟩ := Finset.exists_min_image (T ×ˢ Y) (fun q => (cg G).dist q.1 q.2)
      ⟨(x, y₀), Finset.mem_product.2 ⟨hxT, Finset.mem_filter.2 ⟨hy₀, fun p hp => Nat.succ_le_of_lt (hy₀T p hp)⟩⟩⟩
    rw [Finset.mem_product, hY, Finset.mem_filter] at hpy
    obtain ⟨hp, hyC, hy3⟩ := hpy
    simp only at hp hyC hy3 hmin
    have hd3 : (cg G).dist p y = 3 := by
      by_contra hne
      have h4 : 4 ≤ (cg G).dist p y := by have := hy3 p hp; omega
      have hyp : y ≠ p := by rintro rfl; rw [SimpleGraph.dist_self] at h4; omega
      obtain ⟨y', hy', hd'⟩ := step (hF y p (h.cg_pos hyC) (h.cg_pos (hTC hp))) hyp
      rw [SimpleGraph.dist_comm (u := y'), SimpleGraph.dist_comm (u := y)] at hd'
      have hy'Y : y' ∈ Y := by
        refine Finset.mem_filter.2 ⟨mem_co_of_cg (dg_pos hy'.symm), fun q hq => ?_⟩
        by_contra hcon
        have h1 := hmin (q, y) (Finset.mem_product.2 ⟨hq, Finset.mem_filter.2 ⟨hyC, hy3⟩⟩)
        have h2 := dist_adj' (y := q) hy'
        simp only at h1
        omega
      have h1 := hmin (p, y') (Finset.mem_product.2 ⟨hp, hy'Y⟩)
      simp only at h1
      omega
    have hyT : y ∉ T := fun hh => by have := hy3 y hh; rw [SimpleGraph.dist_self] at this; omega
    refine hm' ⟨insert y T, by rw [Finset.card_insert_of_notMem hyT, hT], ?_, Finset.mem_insert_of_mem hxT, ?_, ?_⟩
    · exact Finset.insert_subset hyC hTC
    · intro a ha b hb hab
      rw [Finset.mem_insert] at ha hb
      rcases ha with rfl | ha
      · rcases hb with rfl | hb
        · exact absurd rfl hab
        · rw [SimpleGraph.dist_comm]; exact hy3 b hb
      · rcases hb with rfl | hb
        · exact hy3 a ha
        · exact hsep a ha b hb hab
    · obtain ⟨A', B', g1, g2, g3⟩ := half_steps hF hAB (h.cg_pos hyC) 3
      refine ⟨A', B', g1, fun q hq => ?_⟩
      rw [Finset.mem_insert] at hq
      rcases hq with rfl | hq
      · have h1 := DC_tri (a := A) (b := B) (hF p q (h.cg_pos (hTC hp)) (h.cg_pos hyC))
        have h2 := hDC p hp
        omega
      · have h1 := g2 q
        have h2 := hDC q hq
        omega
  refine ⟨T, m, hT, hTC, hxT, hsep, hcov, ?_⟩
  obtain ⟨y, hy, hr⟩ := h.big A B (hAB.mono cg_le)
  have near : ∀ w ∈ co G, DC G A B w ≤ 3 * m + 4 := by
    intro w hw
    obtain ⟨p, hp, hpw⟩ := hcov w hw
    have h1 := DC_mono cg_le hF hAB (h.cg_pos hw)
    have h2 := DC_tri (a := A) (b := B) (hF p w (h.cg_pos (hTC hp)) (h.cg_pos hw))
    have h3 := hDC p hp
    omega
  by_cases hyC : y ∈ co G
  · have := near y hyC; omega
  · obtain ⟨w, hw, hyw⟩ := h.leaf_nbr hy hyC
    have h1 := near w hw
    have h2 := DC_step (a := A) (b := B) (leaf_adj hyw).symm
    omega

theorem pack_count {T : Finset V} (hTC : T ⊆ co G)
    (hsep : ∀ p ∈ T, ∀ q ∈ T, p ≠ q → 3 ≤ (cg G).dist p q) : ∑ p ∈ T, (dg (cg G) p + 1) ≤ (co G).card := by
  classical
  have h1 : ∀ p, (insert p (nb (cg G) p)).card = dg (cg G) p + 1 := fun p => by
    rw [Finset.card_insert_of_notMem (by simp)]; rfl
  rw [← Finset.sum_congr rfl fun p _ => h1 p, ← Finset.card_biUnion]
  · refine Finset.card_le_card fun y hy => ?_
    rw [Finset.mem_biUnion] at hy
    obtain ⟨p, hp, hy⟩ := hy
    rw [Finset.mem_insert, mem_nb] at hy
    rcases hy with rfl | hy
    · exact hTC hp
    · exact mem_co_of_cg (dg_pos hy.symm)
  · intro p hp q hq hpq
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz hz'
    rw [Finset.mem_insert, mem_nb] at hz hz'
    have h3 := hsep p hp q hq hpq
    have hd : (cg G).dist p q ≤ 2 := by
      rcases hz with rfl | hz
      · rcases hz' with rfl | hz'
        · exact absurd rfl hpq
        · rw [dist_eq_one_iff_adj.2 hz'.symm]; omega
      · rcases hz' with rfl | hz'
        · rw [dist_eq_one_iff_adj.2 hz]; omega
        · have h4 := hz.reachable.dist_triangle_left q
          rw [dist_eq_one_iff_adj.2 hz, dist_eq_one_iff_adj.2 hz'.symm] at h4
          omega
    omega

/-- two vertices that are not adjacent and have no common neighbour -/
theorem common (h : Cex G r x) {u v : V} (hu : u ∈ co G) (hv : v ∈ co G) (huv : u ≠ v)
    (hd : 3 ≤ G.dist u v) : dg (cg G) u + dg (cg G) v + 2 ≤ (co G).card := by
  classical
  have h3 : 3 ≤ (cg G).dist u v :=
    hd.trans ((h.cg_conn u v (h.cg_pos hu) (h.cg_pos hv)).dist_anti cg_le)
  have := pack_count (G := G) (T := {u, v}) (by
    intro w hw
    rw [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption) (by
    intro p hp q hq hpq
    rw [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact absurd rfl hpq
    · exact h3
    · rw [SimpleGraph.dist_comm]; exact h3
    · exact absurd rfl hpq)
  rw [Finset.sum_pair huv] at this
  omega

end Cex

end RandicRadius
