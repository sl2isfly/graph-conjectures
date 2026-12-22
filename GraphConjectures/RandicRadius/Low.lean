import GraphConjectures.RandicRadius.Core
import GraphConjectures.RandicRadius.Num

/-!
# Vertices of small degree

In a minimal counterexample every vertex of smallest degree (among those of degree at least two) has a leaf, and this degree is at
least five.
-/

open Finset SimpleGraph

namespace RandicRadius

variable {V : Type*} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}

theorem leaf_of_dg_one {y u : V} (hy : dg G y = 1) (h : G.Adj u y) : nb G y = {u} := by
  obtain ⟨a, ha⟩ := exists_leaf hy
  have : u ∈ nb G y := mem_nb.2 h.symm
  rw [ha, Finset.mem_singleton] at this
  rw [ha, this]

theorem DC_leaf_centre (hc : Conn G) {u z A B y : V} (hz : nb G z = {u}) (hAB : IsC G A B) (h : A = z ∨ B = z)
    (hy : 0 < dg G y) (hyz : y ≠ z) : 2 * G.dist u y + 1 ≤ DC G A B y := by
  have h1 := dist_leaf hz (hc z y (dg_pos (leaf_adj hz)) hy) hyz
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

/-- degrees after all edges at `v` have been deleted -/
theorem dg_del_v (v : V) : dg (star G v (nb G v)) v = 0 := by
  rw [dg_star_center (Finset.Subset.refl _)]; unfold dg; omega

theorem dg_del_nb {v u : V} (h : G.Adj v u) : dg (star G v (nb G v)) u = dg G u - 1 :=
  dg_star_mem (Finset.Subset.refl _) (mem_nb.2 h)

theorem dg_del_other {v u : V} (h : ¬ G.Adj v u) (huv : u ≠ v) : dg (star G v (nb G v)) u = dg G u :=
  dg_star_other (fun hh => h (mem_nb.1 hh)) huv

theorem R_del (v : V) : R G - R (star G v (nb G v)) = ∑ u ∈ nb G v, (gg (dg G v) * gg (dg G u) -
      DD (dg G u) * ∑ y ∈ (nb G u).erase v, (gg (dg (star G v (nb G v)) y) + gg (dg G y)) / 2) := by
  rw [R_star (Finset.Subset.refl _), Finset.sdiff_self, Finset.sum_empty, mul_zero, sub_zero]

/-- all edges at `v` except `v u₀` are deleted -/
theorem nb_keep {v u₀ : V} (h : G.Adj v u₀) : nb (star G v ((nb G v).erase u₀)) v = {u₀} := by
  rw [nb_star_center (Finset.erase_subset _ _)]
  ext w; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton, mem_nb]
  constructor
  · rintro ⟨h1, h2⟩; by_contra hw; exact h2 ⟨hw, h1⟩
  · rintro rfl; exact ⟨h, fun hh => hh.1 rfl⟩

theorem dg_keep_u {v u₀ : V} (h : G.Adj v u₀) : dg (star G v ((nb G v).erase u₀)) u₀ = dg G u₀ :=
  dg_star_other (by simp) h.ne'

theorem conn_keep {v u₀ : V} (hu : G.Adj v u₀) (hK : Conn (star G v (nb G v))) (hu2 : 2 ≤ dg G u₀)
    (hs : ∀ y, y ≠ v → 0 < dg (star G v ((nb G v).erase u₀)) y → 0 < dg (star G v (nb G v)) y) :
    Conn (star G v ((nb G v).erase u₀)) := by
  have hle : star G v (nb G v) ≤ star G v ((nb G v).erase u₀) := by
    intro a b hab
    exact ⟨hab.1, fun hh => hab.2.1 ⟨hh.1, Finset.mem_of_mem_erase hh.2⟩,
      fun hh => hab.2.2 ⟨hh.1, Finset.mem_of_mem_erase hh.2⟩⟩
  have hu0 : 0 < dg (star G v (nb G v)) u₀ := by rw [dg_del_nb hu]; omega
  have key : ∀ y, 0 < dg (star G v ((nb G v).erase u₀)) y →
      (star G v ((nb G v).erase u₀)).Reachable y u₀ := by
    intro y hy
    by_cases hyv : y = v
    · subst hyv
      have : u₀ ∈ nb (star G y ((nb G y).erase u₀)) y := by rw [nb_keep hu]; simp
      exact (mem_nb.1 this).reachable
    · exact (hK y u₀ (hs y hyv hy) hu0).mono hle
  exact fun a b ha hb => (key a ha).trans (key b hb).symm

namespace Cex
variable {r : ℕ} {x : V}

theorem lf_le_one (h : Cex G r x) (u : V) : lf G u ≤ 1 := by
  unfold lf
  rw [Finset.card_le_one]
  intro a ha b hb
  rw [Finset.mem_filter, mem_nb] at ha hb
  exact h.one_leaf (leaf_of_dg_one ha.2 ha.1) (leaf_of_dg_one hb.2 hb.1)

theorem lf_one (h : Cex G r x) {u : V} (hu : lf G u = 1) : 3 ≤ dg G u := by
  unfold lf at hu
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hu
  have : a ∈ (nb G u).filter fun y => dg G y = 1 := by rw [ha]; simp
  rw [Finset.mem_filter, mem_nb] at this
  exact h.three_le_dg (leaf_of_dg_one this.2 this.1)

/-- a vertex of maximum degree different from `v` -/
theorem exists_max_ne (h : Cex G r x) {v u : V} (hu : G.Adj v u) (hd : dg G v ≤ dg G u) :
    ∃ x', x' ≠ v ∧ Cex G r x' := by
  by_cases hx : x = v
  · refine ⟨u, hu.ne', h.congr_max (le_antisymm (h.max u) ?_)⟩
    rw [hx]; exact hd
  · exact ⟨x, hx, h⟩

/-- Step (5): the vertices of smallest degree have a leaf. -/
theorem mincore_leaf (h₀ : Cex G r x) {v : V} (hm : MinCore G v) : ∃ z, nb G z = {v} := by
  classical
  by_contra hno
  push Not at hno
  have hv2 := hm.1
  have hnb : ∀ w, G.Adj v w → 2 ≤ dg G w := by
    intro w hw
    by_contra hcon
    exact hno w (leaf_of_dg_one (by have := dg_pos hw.symm; omega) hw)
  have hmin : ∀ w, G.Adj v w → dg G v ≤ dg G w := fun w hw => hm.2 w (hnb w hw)
  obtain ⟨w₀, hw₀⟩ := exists_adj (by omega : 0 < dg G v)
  obtain ⟨x, hxv, h⟩ := h₀.exists_max_ne hw₀ (hmin w₀ hw₀)
  have hK := h.conn_vertex hv2 hmin hxv
  obtain ⟨u₀, hu₀, humax⟩ := Finset.exists_max_image (nb G v) (dg G) ⟨w₀, mem_nb.2 hw₀⟩
  rw [mem_nb] at hu₀
  have hδ0 : (0 : ℝ) < dg G v := by exact_mod_cast (by omega : 0 < dg G v)
  have hcard : ∀ u ∈ nb G v, (((nb G v).filter fun y => 2 ≤ dg G y).erase u).card ≤ dg G v - 1 := by
    intro u hu
    have h1 : ((nb G v).filter fun y => 2 ≤ dg G y).erase u ⊆ (nb G v).erase u :=
      Finset.erase_subset_erase _ (Finset.filter_subset _ _)
    have h2 := Finset.card_le_card h1
    rw [Finset.card_erase_of_mem hu] at h2
    exact h2
  by_cases hL : ∃ u₁, G.Adj v u₁ ∧ ∃ z, nb G z = {u₁}
  · -- some neighbour has a leaf: delete `v`
    obtain ⟨u₁, hu₁, z, hz⟩ := hL
    set K := star G v (nb G v) with hKdef
    have hzu := leaf_adj hz
    have hzv : z ≠ v := by rintro rfl; rw [leaf_dg hz] at hv2; omega
    have hvz : ¬ G.Adj v z := fun hh => by
      have : v ∈ nb G z := mem_nb.2 hh.symm
      rw [hz, Finset.mem_singleton] at this
      exact hu₁.ne this
    have hKpos : ∀ y, 0 < dg G y → y ≠ v → 0 < dg K y := by
      intro y hy hyv
      by_cases h1 : G.Adj v y
      · rw [hKdef, dg_del_nb h1]; have := hnb y h1; omega
      · rw [hKdef, dg_del_other h1 hyv]; exact hy
    have hzK : nb K z = {u₁} := by
      rw [hKdef, nb_star_other (fun hh => hvz (mem_nb.1 hh)) hzv, hz]
    have hz0 : 0 < dg K z := by rw [leaf_dg hzK]; exact Nat.one_pos
    have hKG : K ≤ G := star_le _ _ _
    have h3 := h.three_le
    have hbig : Big K r := by
      intro a b hab
      by_cases hz' : a = z ∨ b = z
      · obtain ⟨y, hy, hr⟩ := h.big u₁ u₁ (IsC.self (dg_pos hu₁.symm))
        rw [DC_self] at hr
        have hyz : y ≠ z := by
          rintro rfl; rw [dist_eq_one_iff_adj.2 hzu.symm] at hr; omega
        have hyv : y ≠ v := by
          rintro rfl; rw [dist_eq_one_iff_adj.2 hu₁.symm] at hr; omega
        have hyK := hKpos y hy hyv
        refine ⟨y, hyK, ?_⟩
        have h1 := DC_leaf_centre hK hzK hab hz' hyK hyz
        have h2 := (hK u₁ y (hKpos u₁ (dg_pos hu₁.symm) hu₁.ne') hyK).dist_anti hKG
        omega
      · push Not at hz'
        obtain ⟨y, hy, hr⟩ := h.big a b (hab.mono hKG)
        by_cases hyv : y = v
        · subst hyv
          refine ⟨z, hz0, ?_⟩
          have hu1K := hKpos u₁ (dg_pos hu₁.symm) hu₁.ne'
          have h1 := DC_step (a := a) (b := b) hu₁.symm
          have h2 := DC_mono hKG hK hab hu1K
          have h4 := dist_leaf hzK (hK z a hz0 hab.left) hz'.1
          have h5 := dist_leaf hzK (hK z b hz0 hab.right) hz'.2
          rw [dist_comm, dist_comm (u := u₁)] at h4 h5
          have h6 : DC K a b z = DC K a b u₁ + 2 := by unfold DC; omega
          omega
        · have hyK := hKpos y hy hyv
          exact ⟨y, hyK, hr.trans (DC_mono hKG hK hab hyK)⟩
    have hsz : sz K < sz G := sz_lt hKG (v := v) (by rw [hKdef, dg_del_v]; omega)
    have hI := h.ih K hsz hK r hbig
    have hR : ee (dg G u₀) ≤ R G - R K := by
      rw [hKdef, R_del]
      have h1 : ∀ u ∈ nb G v, ee (dg G u₀) / dg G v ≤ gg (dg G v) * gg (dg G u) -
          DD (dg G u) * ∑ y ∈ (nb G u).erase v, (gg (dg (star G v (nb G v)) y) + gg (dg G y)) / 2 := by
        intro u hu
        have hu' := mem_nb.1 hu
        have a1 := term_ge hm (Finset.Subset.refl _) hu (hnb u hu') (hcard u hu)
        have a2 := num_del (k := dg G v - 1) (l := lf G u) hv2 (hmin u hu') le_rfl (h.lf_le_one u) h.lf_one
        have a3 : ee (dg G u₀) / dg G v ≤ ee (dg G u) / dg G v :=
          div_le_div_of_nonneg_right (ee_anti (dg_pos hu'.symm) (humax u hu)) hδ0.le
        linarith
      have h2 := Finset.sum_le_sum h1
      rw [Finset.sum_const, nsmul_eq_mul] at h2
      have h4 : ((nb G v).card : ℝ) * (ee (dg G u₀) / dg G v) = ee (dg G u₀) := by
        change (dg G v : ℝ) * _ = _
        field_simp
      linarith
    have hlt := h.lt
    by_cases hx : G.Adj v x
    · have hd : dg G u₀ = dg G x := le_antisymm (h.max u₀) (humax x (mem_nb.2 hx))
      have h1 := hI x (hKpos x h.pos hxv)
      rw [hKdef, dg_del_nb hx, ← hKdef] at h1
      rw [hd] at hR; unfold ee at hR
      linarith
    · have h1 := hI x (hKpos x h.pos hxv)
      rw [hKdef, dg_del_other hx hxv, ← hKdef] at h1
      linarith [ee_nonneg (dg G u₀)]
  · -- no neighbour has a leaf: keep only the edge to `u₀`
    push Not at hL
    set S := (nb G v).erase u₀ with hSdef
    have hSN : S ⊆ nb G v := Finset.erase_subset _ _
    have hScard : S.card + 1 = dg G v := Finset.card_erase_add_one (mem_nb.2 hu₀)
    have hH := nb_keep hu₀
    rw [← hSdef] at hH
    have hpos : ∀ y, 0 < dg G y → 0 < dg (star G v S) y := by
      intro y hy
      by_cases hyv : y = v
      · subst hyv; rw [leaf_dg hH]; exact Nat.one_pos
      · by_cases hyS : y ∈ S
        · rw [dg_star_mem hSN hyS]; have := hnb y (mem_nb.1 (hSN hyS)); omega
        · rw [dg_star_other hyS hyv]; exact hy
    have hc : Conn (star G v S) := by
      refine conn_keep hu₀ hK (hnb u₀ hu₀) fun y hyv hy => ?_
      have hy' := hy.trans_le (dg_mono (star_le _ _ _) y)
      by_cases h1 : G.Adj v y
      · rw [dg_del_nb h1]; have := hnb y h1; omega
      · rw [dg_del_other h1 hyv]; exact hy'
    have hbig : Big (star G v S) r := h.big.mono (star_le _ _ _) hc hpos
    have hsz : sz (star G v S) < sz G := sz_lt (star_le _ _ _) (v := v) (by rw [leaf_dg hH]; omega)
    have hR : R (star G v S) ≤ R G := by
      have h0 := R_star hSN
      have h1 : ∀ u ∈ S, gg (dg G v) * gg (dg G u₀) / 2 ≤ gg (dg G v) * gg (dg G u) -
          DD (dg G u) * ∑ y ∈ (nb G u).erase v, (gg (dg (star G v S) y) + gg (dg G y)) / 2 := by
        intro u hu
        have huN := hSN hu
        have hu' := mem_nb.1 huN
        have hk : ((S.filter fun y => 2 ≤ dg G y).erase u).card ≤ dg G v - 1 :=
          (Finset.card_le_card (Finset.erase_subset_erase _ (Finset.filter_subset_filter _ hSN))).trans (hcard u huN)
        have a1 := term_ge hm hSN hu (hnb u hu') hk
        have a2 := num_c2 (k := dg G v - 1) hv2 (hmin u hu') le_rfl
        have a3 : lf G u = 0 := by
          unfold lf
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro y hy hy1
          exact hL u hu' y (leaf_of_dg_one hy1 (mem_nb.1 hy))
        rw [a3] at a1
        have a4 : gg (dg G u₀) ≤ gg (dg G u) := gg_anti (dg_pos hu'.symm) (humax u huN)
        have a5 := mul_le_mul_of_nonneg_left a4 (gg_nonneg (dg G v))
        push_cast at a1
        rw [zero_mul, zero_add] at a1
        linarith
      have h2 := Finset.sum_le_sum h1
      rw [Finset.sum_const, nsmul_eq_mul] at h2
      have h3 : nb G v \ S = {u₀} := by rw [← nb_star_center hSN, hH]
      have h4 : dg G v - S.card = 1 := by omega
      rw [h3, Finset.sum_singleton, h4, gg_one] at h0
      have h5 : (S.card : ℝ) = dg G v - 1 := by
        have : (S.card : ℝ) + 1 = dg G v := by exact_mod_cast hScard
        linarith
      rw [h5] at h2
      have h6 := nat_mul_gg (dg G v)
      have h7 := sqrt_mul_gg (n := dg G v) (by omega)
      have h8 : 2 ≤ √(dg G v : ℝ) + gg (dg G v) := by
        have p1 := gg_pos (n := dg G v) (by omega)
        have p2 := Real.sqrt_nonneg (dg G v : ℝ)
        by_contra hcon
        push Not at hcon
        nlinarith [sq_nonneg (gg (dg G v) - √(dg G v : ℝ))]
      have h9 := gg_nonneg (dg G u₀)
      nlinarith
    have hI := h.ih _ hsz hc r hbig
    have hlt := h.lt
    by_cases hx : x ∈ S
    · have hd : dg G u₀ = dg G x := le_antisymm (h.max u₀) (humax x (hSN hx))
      have h1 := hI u₀ (hpos u₀ (dg_pos hu₀.symm))
      rw [dg_keep_u hu₀, hd] at h1
      linarith
    · have h1 := hI x (hpos x h.pos)
      rw [dg_star_other hx hxv] at h1
      linarith

end Cex

end RandicRadius
