import GraphConjectures.RandicRadius.Center

/-!
# The minimal counterexample: leaves
-/

open Finset SimpleGraph

namespace RandicRadius

variable {V : Type*} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}

/-- the claim for one graph: `R ≥ r/2 + √Δ - 1` -/
def Good (G : SimpleGraph V) : Prop :=
  Conn G → ∀ r : ℕ, Big G r → ∀ x, 0 < dg G x → (r : ℝ) / 2 + √(dg G x : ℝ) - 1 ≤ R G

/-- a smallest counterexample -/
structure Cex (G : SimpleGraph V) (r : ℕ) (x : V) : Prop where
  conn : Conn G
  big : Big G r
  max : ∀ u, dg G u ≤ dg G x
  pos : 0 < dg G x
  lt : R G < (r : ℝ) / 2 + √(dg G x : ℝ) - 1
  ih : ∀ H : SimpleGraph V, sz H < sz G → Good H

/-- `√d - √(d-1)` -/
noncomputable def ee (d : ℕ) : ℝ := √(d : ℝ) - √((d - 1 : ℕ) : ℝ)

theorem ee_nonneg (d : ℕ) : 0 ≤ ee d := by
  unfold ee
  have : ((d - 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.sub_le d 1
  linarith [Real.sqrt_le_sqrt this]

theorem DD_nonneg {d : ℕ} (h : 2 ≤ d) : 0 ≤ DD d := by
  unfold DD; linarith [gg_anti (by omega : 0 < d - 1) (Nat.sub_le d 1)]

theorem gg_sub (d : ℕ) (h : 1 ≤ d) : gg d - ((d : ℝ) - 1) * DD d = ee d := by
  unfold DD ee
  have h1 := nat_mul_gg d
  have h2 := nat_mul_gg (d - 1)
  have h3 : ((d - 1 : ℕ) : ℝ) = d - 1 := by push_cast [Nat.cast_sub h]; ring
  rw [h3] at h2 ⊢
  linarith

theorem reach_of_map (ρ : V → V) (h : ∀ a b, G.Adj a b → H.Reachable (ρ a) (ρ b)) {a b : V}
    (hr : G.Reachable a b) : H.Reachable (ρ a) (ρ b) := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact Reachable.refl _
  | cons ha _ ih => exact (h _ _ ha).trans ih

/-! ### Deleting a leaf -/

section leaf
variable {s z : V}

theorem leaf_sub (hz : nb G z = {s}) : ({z} : Finset V) ⊆ nb G s := by
  rw [Finset.singleton_subset_iff, mem_nb]; exact (leaf_adj hz).symm

theorem R_leaf (hz : nb G z = {s}) :
    R G - R (star G s {z}) = gg (dg G s) - DD (dg G s) * ∑ y ∈ nb G s \ {z}, gg (dg G y) := by
  rw [R_star (leaf_sub hz), Finset.sum_singleton, leaf_dg hz, hz, gg_one, Finset.card_singleton]
  simp [DD]

theorem R_leaf_ge (hz : nb G z = {s}) (hs : 2 ≤ dg G s) : ee (dg G s) ≤ R G - R (star G s {z}) := by
  rw [R_leaf hz, ← gg_sub _ (by omega)]
  have h1 : ∑ y ∈ nb G s \ {z}, gg (dg G y) ≤ (dg G s : ℝ) - 1 := by
    calc ∑ y ∈ nb G s \ {z}, gg (dg G y) ≤ ∑ _y ∈ nb G s \ {z}, (1 : ℝ) :=
          Finset.sum_le_sum fun y _ => gg_le_one _
      _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_sdiff_of_subset (leaf_sub hz),
            Finset.card_singleton]
          unfold dg at hs ⊢
          push_cast [Nat.cast_sub (by omega : 1 ≤ (nb G s).card)]; ring
  nlinarith [DD_nonneg hs]

theorem dg_leaf_z (hz : nb G z = {s}) : dg (star G s {z}) z = 0 := by
  rw [dg_star_mem (leaf_sub hz) (by simp), leaf_dg hz]

theorem dg_leaf_s (hz : nb G z = {s}) : dg (star G s {z}) s = dg G s - 1 := by
  rw [dg_star_center (leaf_sub hz), Finset.card_singleton]

theorem dg_leaf_other {y : V} (h1 : y ≠ z) (h2 : y ≠ s) : dg (star G s {z}) y = dg G y :=
  dg_star_other (by simpa using h1) h2

theorem sz_leaf (hz : nb G z = {s}) : sz (star G s {z}) < sz G :=
  sz_lt (star_le _ _ _) (v := z) (by rw [dg_leaf_z hz, leaf_dg hz]; exact Nat.one_pos)

theorem conn_leaf (hz : nb G z = {s}) (hc : Conn G) : Conn (star G s {z}) := by
  have hsz := (leaf_adj hz).ne
  have hmap : ∀ a b, G.Adj a b → (star G s {z}).Reachable (if a = z then s else a) (if b = z then s else b) := by
    intro a b hab
    by_cases ha : a = z
    · subst ha
      have : b ∈ nb G a := mem_nb.2 hab
      rw [hz, Finset.mem_singleton] at this
      subst this
      rw [ite_eq_left rfl, ite_eq_right hab.ne']
    · by_cases hb : b = z
      · subst hb
        have : a ∈ nb G b := mem_nb.2 hab.symm
        rw [hz, Finset.mem_singleton] at this
        subst this
        rw [ite_eq_left rfl, ite_eq_right ha]
      · rw [ite_eq_right ha, ite_eq_right hb]
        refine Adj.reachable ⟨hab, fun h => hb (by simpa using h.2), fun h => ha (by simpa using h.2)⟩
  intro a b ha hb
  have h1 : a ≠ z := by rintro rfl; rw [dg_leaf_z hz] at ha; omega
  have h2 : b ≠ z := by rintro rfl; rw [dg_leaf_z hz] at hb; omega
  have := reach_of_map _ hmap (hc a b (ha.trans_le (dg_mono (star_le _ _ _) a)) (hb.trans_le (dg_mono (star_le _ _ _) b)))
  rwa [ite_eq_right h1, ite_eq_right h2] at this

end leaf

/-- Lemma E: the leaf `ζ` of `H` replaces the path `u w z` of `G`; the radius decreases by at most one half. -/
theorem lemE {r : ℕ} (hG : Big G r) (hH : H ≤ G) (hc : Conn H) {u w z ζ : V} (huw : G.Adj u w)
    (hwz : G.Adj w z) (hs : ∀ y, 0 < dg G y → 0 < dg H y ∨ y = w ∨ y = z) (hζ : nb H ζ = {u})
    (hu : 2 ≤ dg H u) : Big H (r - 1) := by
  intro A B hAB
  by_contra hcon
  push Not at hcon
  have hM : ∀ y, 0 < dg H y → DC H A B y ≤ r - 2 := fun y hy => by have := hcon y hy; omega
  obtain ⟨A', B', hAB', hM', hu'⟩ := centre_off_leaf hc hζ hu hAB hM
  have hr : 4 ≤ r := by omega
  have huH : 0 < dg H u := by omega
  rcases Nat.eq_zero_or_pos (DC H A' B' u) with h0 | h0
  · -- the centre is `u`; take the midpoint of `u w`
    have hA : A' = u ∧ B' = u := by
      have hne : A' = B' := by
        by_contra h; unfold DC at h0; rw [ite_eq_right h] at h0; omega
      subst hne
      rw [DC_self] at h0
      have : A' = u := ((hc A' u hAB'.left huH).dist_eq_zero_iff).1 (by omega)
      exact ⟨this, this⟩
    rw [hA.1, hA.2] at hM' hAB'
    obtain ⟨y, hy, hry⟩ := hG u w (Or.inr huw)
    rw [DC_adj huw] at hry
    rcases hs y hy with h | rfl | rfl
    · have h1 := hM' y h
      have h2 := (hc u y huH h).dist_anti hH
      rw [DC_self] at h1
      omega
    · rw [dist_self] at hry; omega
    · rw [dist_eq_one_iff_adj.2 hwz] at hry; omega
  · obtain ⟨A'', B'', hAB'', h1, h2⟩ := half_step hc hAB' huH h0
    have huG := DC_mono hH hc hAB'' huH
    have hwG := DC_step (a := A'') (b := B'') huw
    have hzG := DC_step (a := A'') (b := B'') hwz
    obtain ⟨y, hy, hry⟩ := hG A'' B'' (hAB''.mono hH)
    rcases hs y hy with h | rfl | rfl
    · have h3 := DC_mono hH hc hAB'' h
      have h4 := h2 y
      have h5 := hM' y h
      omega
    · omega
    · omega

namespace Cex

variable {r : ℕ} {x : V}

theorem three_le (h : Cex G r x) : 3 ≤ r := by
  have h1 := R_ge_sqrt G h.max
  have h2 := h.lt
  have : (2 : ℝ) < r := by linarith
  exact_mod_cast this

/-- a leaf `z` at `s`: `s` has another neighbour -/
theorem two_le (h : Cex G r x) {z s : V} (hz : nb G z = {s}) : 2 ≤ dg G s := by
  by_contra hcon
  have hzs := leaf_adj hz
  have hs1 : dg G s = 1 := by have := dg_pos hzs.symm; omega
  have hs : nb G s = {z} := by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hs1
    have : z ∈ nb G s := mem_nb.2 hzs.symm
    rw [ha, Finset.mem_singleton] at this
    rw [ha, this]
  obtain ⟨y, hy, hr⟩ := h.big z s (Or.inr hzs)
  have h3 := h.three_le
  rw [DC_adj hzs] at hr
  have hyz : y ≠ z := by rintro rfl; rw [dist_self] at hr; omega
  have hys : y ≠ s := by rintro rfl; rw [dist_self] at hr; omega
  have a1 := dist_leaf hz (h.conn z y (dg_pos hzs) hy) hyz
  have a2 := dist_leaf hs (h.conn s y (dg_pos hzs.symm) hy) hys
  omega

/-- Step (1): deleting a leaf decreases the radius. -/
theorem leaf_not_big (h : Cex G r x) {z s : V} (hz : nb G z = {s}) : ¬ Big (star G s {z}) r := by
  intro hb
  have hs := h.two_le hz
  have hg := R_leaf_ge hz hs
  have hlt := h.lt
  have hI := h.ih _ (sz_leaf hz) (conn_leaf hz h.conn) r hb
  by_cases hx : x = s
  · subst hx
    have h1 := hI x (by rw [dg_leaf_s hz]; omega)
    rw [dg_leaf_s hz] at h1
    unfold ee at hg
    linarith
  · have hxz : x ≠ z := by
      rintro rfl
      have := h.max s
      rw [leaf_dg hz] at this; omega
    have h1 := hI x (by rw [dg_leaf_other hxz hx]; exact h.pos)
    rw [dg_leaf_other hxz hx] at h1
    linarith [ee_nonneg (dg G s)]

/-- No vertex has two leaves. -/
theorem one_leaf (h : Cex G r x) {z z' s : V} (hz : nb G z = {s}) (hz' : nb G z' = {s}) : z = z' := by
  by_contra hne
  have hzs := leaf_adj hz
  have hzs' := leaf_adj hz'
  have hs0 : 0 < dg G s := dg_pos hzs.symm
  have h3 := h.three_le
  rcases Nat.lt_or_ge (dg G s) 3 with hs | hs
  · -- `G` is a path with three vertices
    have hsN : nb G s = {z, z'} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro w hw
        rw [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact mem_nb.2 hzs.symm
        · exact mem_nb.2 hzs'.symm
      · rw [Finset.card_pair hne]; unfold dg at hs; omega
    obtain ⟨y, hy, hr⟩ := h.big s s (IsC.self hs0)
    rw [DC_self] at hr
    have hys : s ≠ y := by rintro rfl; rw [dist_self] at hr; omega
    obtain ⟨w, hw, hd⟩ := step (h.conn s y hs0 hy) hys
    have hyw : y ≠ w := by rintro rfl; rw [dist_self] at hd; omega
    have hwN : nb G w = {s} := by
      have : w ∈ nb G s := mem_nb.2 hw
      rw [hsN, Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact hz
      · exact hz'
    have := dist_leaf hwN (h.conn w y (dg_pos hw.symm) hy) hyw
    omega
  · refine h.leaf_not_big hz ?_
    have hsH : dg (star G s {z}) s = dg G s - 1 := dg_leaf_s hz
    have hzH : nb (star G s {z}) z' = {s} := by
      rw [nb_star_other (by simpa using Ne.symm hne) hzs'.ne, hz']
    have hcH := conn_leaf hz h.conn
    intro A B hAB
    by_contra hcon
    push Not at hcon
    have hM : ∀ y, 0 < dg (star G s {z}) y → DC (star G s {z}) A B y ≤ r - 1 := fun y hy => by
      have := hcon y hy; omega
    obtain ⟨A', B', hAB', hM', hu'⟩ := centre_off_leaf hcH hzH (by omega) hAB hM
    obtain ⟨y, hy, hr⟩ := h.big A' B' (hAB'.mono (star_le _ _ _))
    by_cases hyz : y = z
    · subst hyz
      have h1 := DC_step (a := A') (b := B') hzs.symm
      have h2 := DC_mono (star_le G s {y}) hcH hAB' (y := s) (by omega)
      omega
    · have hyH : 0 < dg (star G s {z}) y := by
        by_cases hys : y = s
        · subst hys; omega
        · rw [dg_leaf_other hyz hys]; exact hy
      have h1 := DC_mono (star_le G s {z}) hcH hAB' hyH
      have h2 := hM' y hyH
      omega

/-- Step (2): the neighbour of a leaf has degree at least three. -/
theorem three_le_dg (h : Cex G r x) {z s : V} (hz : nb G z = {s}) : 3 ≤ dg G s := by
  by_contra hcon
  have hzs := leaf_adj hz
  have hs2 : dg G s = 2 := by have := h.two_le hz; omega
  obtain ⟨u, hu, huz⟩ : ∃ u ∈ nb G s, u ≠ z := by
    have : 1 < (nb G s).card := by unfold dg at hs2; omega
    exact Finset.exists_mem_ne this z
  have hsu : G.Adj s u := mem_nb.1 hu
  have hsN : nb G s = {z, u} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro w hw
      rw [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact mem_nb.2 hzs.symm
      · exact hu
    · rw [Finset.card_pair huz.symm]; unfold dg at hs2; omega
  have hu2 : 2 ≤ dg G u := by
    by_contra hcon2
    have : dg G u = 1 := by have := dg_pos hsu.symm; omega
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 this
    have h1 : s ∈ nb G u := mem_nb.2 hsu.symm
    rw [ha, Finset.mem_singleton] at h1
    exact huz (h.one_leaf (by rw [ha, h1]) hz)
  have huH : dg (star G s {z}) u = dg G u := dg_leaf_other huz hsu.ne'
  have hsH : nb (star G s {z}) s = {u} := by
    rw [nb_star_center (leaf_sub hz), hsN]
    ext w; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd h1 h2
      · exact h1
    · rintro rfl; exact ⟨Or.inr rfl, huz⟩
  have hbig : Big (star G s {z}) (r - 1) := by
    refine lemE h.big (star_le _ _ _) (conn_leaf hz h.conn) hsu.symm hzs.symm (fun y hy => ?_) hsH (by omega)
    by_cases hyz : y = z
    · exact Or.inr (Or.inr hyz)
    · by_cases hys : y = s
      · exact Or.inr (Or.inl hys)
      · left; rw [dg_leaf_other hyz hys]; exact hy
  have hI := h.ih _ (sz_leaf hz) (conn_leaf hz h.conn) (r - 1) hbig
  have hr1 : ((r - 1 : ℕ) : ℝ) = r - 1 := by
    have := h.three_le
    push_cast [Nat.cast_sub (by omega : 1 ≤ r)]; ring
  have hR : 1 / 2 ≤ R G - R (star G s {z}) := by
    rw [R_leaf hz, hs2]
    have : nb G s \ {z} = {u} := by rw [← nb_star_center (leaf_sub hz), hsH]
    rw [this, Finset.sum_singleton]
    have h1 : gg (dg G u) ≤ gg 2 := gg_anti (by norm_num) hu2
    have h2 : gg 2 ^ 2 = 1 / 2 := by rw [gg_sq]; norm_num
    have h3 : DD 2 = 1 - gg 2 := by unfold DD; rw [show 2 - 1 = 1 by rfl, gg_one]
    have h4 := gg_le_one 2
    rw [h3]
    nlinarith
  -- a vertex of maximum degree in `H`
  have key : ∃ y, 0 < dg (star G s {z}) y ∧ dg (star G s {z}) y = dg G x := by
    by_cases hx : x = s
    · refine ⟨u, by omega, ?_⟩
      have := h.max u
      subst hx; omega
    · have hxz : x ≠ z := by
        rintro rfl
        have := h.max s
        rw [leaf_dg hz] at this; omega
      exact ⟨x, by rw [dg_leaf_other hxz hx]; exact h.pos, dg_leaf_other hxz hx⟩
  obtain ⟨y, hy0, hy⟩ := key
  have h1 := hI y hy0
  have h2 := h.lt
  rw [hr1, hy] at h1
  linarith

end Cex

end RandicRadius
