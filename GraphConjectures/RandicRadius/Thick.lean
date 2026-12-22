import GraphConjectures.RandicRadius.Five

/-!
# Step (7): the graph without its leaves
-/

open Finset SimpleGraph

namespace RandicRadius

variable {V : Type*} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}

/-- the vertices of degree at least two -/
noncomputable def co (G : SimpleGraph V) : Finset V := Finset.univ.filter fun v => 2 ≤ dg G v

@[simp] theorem mem_co {v : V} : v ∈ co G ↔ 2 ≤ dg G v := by simp [co]

/-- `G` without its leaves -/
noncomputable def cg (G : SimpleGraph V) : SimpleGraph V := ind G (co G)

theorem cg_le : cg G ≤ G := ind_le _ _

theorem nb_cg {v : V} (hv : v ∈ co G) : nb (cg G) v = nb G v ∩ co G := nb_ind hv

theorem nb_cg_not {v : V} (hv : v ∉ co G) : nb (cg G) v = ∅ := nb_ind_not hv

theorem mem_co_of_cg {v : V} (h : 0 < dg (cg G) v) : v ∈ co G := mem_of_dg_ind h

theorem dg_cg {v : V} (hv : v ∈ co G) : dg (cg G) v + lf G v = dg G v := by
  classical
  unfold dg lf
  rw [nb_cg hv, ← Finset.filter_mem_eq_inter]
  have : ((nb G v).filter fun y => dg G y = 1) = (nb G v).filter fun y => ¬ y ∈ co G := by
    ext y; rw [Finset.mem_filter, Finset.mem_filter, mem_co]
    constructor
    · rintro ⟨a, b⟩; exact ⟨a, by omega⟩
    · rintro ⟨a, b⟩; exact ⟨a, by have := dg_pos (mem_nb.1 a).symm; omega⟩
  rw [this]
  exact Finset.card_filter_add_card_filter_not _

namespace Cex
variable {r : ℕ} {x : V}

theorem two_le_max (h : Cex G r x) : 2 ≤ dg G x := by
  by_contra hcon
  have h1 : dg G x = 1 := by have := h.pos; omega
  obtain ⟨s, hs⟩ := exists_leaf h1
  have := h.two_le hs
  have := h.max s
  omega

theorem core_five (h : Cex G r x) {v : V} (hv : v ∈ co G) : 5 ≤ dg G v := by
  obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image (co G) (dg G) ⟨v, hv⟩
  rw [mem_co] at hw
  exact (h.five_le ⟨hw, fun u hu => hmin u (mem_co.2 hu)⟩).trans (hmin v hv)

theorem core_six (h : Cex G r x) {v : V} (hv : v ∈ co G) (hl : lf G v = 0) : 6 ≤ dg G v := by
  by_contra hcon
  have h5 := h.core_five hv
  have hm : MinCore G v := ⟨by omega, fun u hu => by have := h.core_five (mem_co.2 hu); omega⟩
  obtain ⟨z, hz⟩ := h.mincore_leaf hm
  unfold lf at hl
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hl
  exact hl (mem_nb.2 (leaf_adj hz).symm) (leaf_dg hz)

theorem leaf_nbr (h : Cex G r x) {y : V} (hy : 0 < dg G y) (hyC : y ∉ co G) : ∃ w ∈ co G, nb G y = {w} := by
  rw [mem_co] at hyC
  obtain ⟨w, hw⟩ := exists_leaf (G := G) (y := y) (by omega)
  exact ⟨w, mem_co.2 (h.two_le hw), hw⟩

theorem dg_cg_ge (h : Cex G r x) {v : V} (hv : v ∈ co G) : 4 ≤ dg (cg G) v := by
  have h1 := dg_cg hv
  have h2 := h.core_five hv
  have h3 := h.lf_le_one v
  omega

theorem cg_conn (h : Cex G r x) : Conn (cg G) := by
  classical
  let ρ : V → V := fun y => if hy : ∃ w ∈ co G, nb G y = {w} then hy.choose else y
  have hρC : ∀ y, y ∈ co G → ρ y = y := by
    intro y hy
    have : ¬ ∃ w ∈ co G, nb G y = {w} := by
      rintro ⟨w, _, hw⟩
      have := leaf_dg hw
      rw [mem_co] at hy; omega
    simp only [ρ, dite_eq_right this]
  have hρL : ∀ y w, w ∈ co G → nb G y = {w} → ρ y = w := by
    intro y w hw hy
    have hex : ∃ w ∈ co G, nb G y = {w} := ⟨w, hw, hy⟩
    simp only [ρ, dite_eq_left hex]
    exact (Finset.singleton_injective (hy.symm.trans hex.choose_spec.2)).symm
  have hmap : ∀ a b, G.Adj a b → (cg G).Reachable (ρ a) (ρ b) := by
    intro a b hab
    by_cases ha : a ∈ co G
    · by_cases hb : b ∈ co G
      · rw [hρC a ha, hρC b hb]
        exact Adj.reachable ⟨hab, ha, hb⟩
      · obtain ⟨w, hw, hbw⟩ := h.leaf_nbr (dg_pos hab.symm) hb
        have : a ∈ nb G b := mem_nb.2 hab.symm
        rw [hbw, Finset.mem_singleton] at this
        rw [hρL b w hw hbw, hρC a ha, this]
    · obtain ⟨w, hw, haw⟩ := h.leaf_nbr (dg_pos hab) ha
      have : b ∈ nb G a := mem_nb.2 hab
      rw [haw, Finset.mem_singleton] at this
      rw [hρL a w hw haw, this, hρC w hw]
  intro a b ha hb
  have h1 := mem_co_of_cg ha
  have h2 := mem_co_of_cg hb
  have := reach_of_map ρ hmap (h.conn a b (by rw [mem_co] at h1; omega) (by rw [mem_co] at h2; omega))
  rwa [hρC a h1, hρC b h2] at this

theorem cg_big (h : Cex G r x) : Big (cg G) (r - 2) := by
  intro a b hab
  obtain ⟨y, hy, hr⟩ := h.big a b (hab.mono cg_le)
  by_cases hyC : y ∈ co G
  · have hy0 : 0 < dg (cg G) y := by have := h.dg_cg_ge hyC; omega
    have := DC_mono cg_le h.cg_conn hab hy0
    exact ⟨y, hy0, by omega⟩
  · obtain ⟨w, hw, hyw⟩ := h.leaf_nbr hy hyC
    have hw0 : 0 < dg (cg G) w := by have := h.dg_cg_ge hw; omega
    have h1 := DC_mono cg_le h.cg_conn hab hw0
    have h2 := DC_step (a := a) (b := b) (leaf_adj hyw).symm
    exact ⟨w, hw0, by omega⟩

/-- the pendant edges -/
theorem sum_pendant (h : Cex G r x) : ∑ u, ∑ v ∈ nb G u \ nb (cg G) u, gg (dg G u) * gg (dg G v) =
    2 * ∑ w ∈ co G, lf G w * gg (dg G w) := by
  classical
  have h1 : ∀ u ∈ co G, ∑ v ∈ nb G u \ nb (cg G) u, gg (dg G u) * gg (dg G v) = lf G u * gg (dg G u) := by
    intro u hu
    have e : nb G u \ nb (cg G) u = (nb G u).filter fun y => dg G y = 1 := by
      rw [nb_cg hu]
      ext y; simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_filter, mem_co]
      constructor
      · rintro ⟨a, b⟩
        have := dg_pos (mem_nb.1 a).symm
        exact ⟨a, by by_contra hh; exact b ⟨a, by omega⟩⟩
      · rintro ⟨a, b⟩; exact ⟨a, fun hh => by omega⟩
    rw [e, Finset.sum_congr rfl (g := fun _ => gg (dg G u)), Finset.sum_const, nsmul_eq_mul]
    · rfl
    · intro y hy
      rw [Finset.mem_filter] at hy
      rw [hy.2, gg_one, mul_one]
  have h2 : ∑ u ∈ (co G)ᶜ, ∑ v ∈ nb G u \ nb (cg G) u, gg (dg G u) * gg (dg G v) =
      ∑ v ∈ co G, ∑ u ∈ (nb G v).filter fun y => dg G y = 1, gg (dg G u) * gg (dg G v) := by
    refine Finset.sum_comm' fun u v => ?_
    rw [Finset.mem_compl]
    constructor
    · rintro ⟨hu, hv⟩
      have huv := mem_nb.1 (Finset.mem_sdiff.1 hv).1
      obtain ⟨w, hw, huw⟩ := h.leaf_nbr (dg_pos huv) hu
      have : v ∈ nb G u := mem_nb.2 huv
      rw [huw, Finset.mem_singleton] at this
      subst this
      exact ⟨Finset.mem_filter.2 ⟨mem_nb.2 huv.symm, leaf_dg huw⟩, hw⟩
    · rintro ⟨hu, hv⟩
      rw [Finset.mem_filter, mem_nb] at hu
      have huC : u ∉ co G := by rw [mem_co]; omega
      refine ⟨huC, ?_⟩
      rw [nb_cg_not huC, Finset.sdiff_empty]
      exact mem_nb.2 hu.1.symm
  have h3 : ∀ v ∈ co G, ∑ u ∈ (nb G v).filter fun y => dg G y = 1, gg (dg G u) * gg (dg G v) =
      lf G v * gg (dg G v) := by
    intro v _
    rw [Finset.sum_congr rfl (g := fun _ => gg (dg G v)), Finset.sum_const, nsmul_eq_mul]
    · rfl
    · intro y hy
      rw [Finset.mem_filter] at hy
      rw [hy.2, gg_one, one_mul]
  rw [← Finset.sum_add_sum_compl (co G), Finset.sum_congr rfl h1, h2, Finset.sum_congr rfl h3]
  ring

theorem half_gg_le_ee {d : ℕ} (hd : 2 ≤ d) : gg d / 2 ≤ ee d := by
  obtain ⟨a, b, ha, hab, ha2, hb2, -, hg, he, -⟩ := roots hd
  have hb : 0 < b := ha.trans hab
  rw [hg, he, div_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- `R(G) - R(F) ≥ ¾ ∑_{w ∈ W} 1/√d_w` -/
theorem R_cg (h : Cex G r x) : 3 / 4 * ∑ w ∈ co G, lf G w * gg (dg G w) ≤ R G - R (cg G) := by
  classical
  rw [R_sub cg_le, h.sum_pendant]
  have h1 : ∑ u, (gg (dg (cg G) u) - gg (dg G u)) * ∑ v ∈ nb (cg G) u, (gg (dg (cg G) v) + gg (dg G v)) / 2 ≤
      ∑ u ∈ co G, lf G u * (gg (dg G u) / 4) := by
    rw [← Finset.sum_subset (Finset.subset_univ (co G))]
    · refine Finset.sum_le_sum fun u hu => ?_
      have hd := dg_cg hu
      have hl := h.lf_le_one u
      have h5 := h.core_five hu
      rcases (by omega : lf G u = 0 ∨ lf G u = 1) with h0 | h0
      · rw [h0] at hd ⊢
        rw [show dg (cg G) u = dg G u by omega]; simp
      · rw [h0] at hd ⊢
        have e : dg (cg G) u = dg G u - 1 := by omega
        have h2 : ∑ v ∈ nb (cg G) u, (gg (dg (cg G) v) + gg (dg G v)) / 2 ≤ ((dg G u : ℝ) - 1) * (1 / 2) := by
          calc ∑ v ∈ nb (cg G) u, (gg (dg (cg G) v) + gg (dg G v)) / 2 ≤ ∑ _v ∈ nb (cg G) u, (1 / 2 : ℝ) := by
                refine Finset.sum_le_sum fun v hv => ?_
                have hvC : v ∈ co G := by
                  rw [nb_cg hu] at hv; exact (Finset.mem_inter.1 hv).2
                have a1 := gg_anti (by norm_num) (h.dg_cg_ge hvC)
                have a2 := gg_anti (by norm_num) ((h.dg_cg_ge hvC).trans (dg_mono cg_le v))
                rw [gg4] at a1 a2
                linarith
            _ = _ := by
                rw [Finset.sum_const, nsmul_eq_mul]
                congr 1
                have : ((dg (cg G) u : ℕ) : ℝ) + 1 = dg G u := by exact_mod_cast hd
                change ((dg (cg G) u : ℕ) : ℝ) = _
                linarith
        have h3 := gg_sub (dg G u) (by omega)
        have h4 := half_gg_le_ee (d := dg G u) (by omega)
        have h6 := DD_nonneg (d := dg G u) (by omega)
        rw [e]
        change DD (dg G u) * _ ≤ _
        push_cast
        nlinarith [mul_le_mul_of_nonneg_left h2 h6]
    · intro u _ hu
      rw [nb_cg_not hu, Finset.sum_empty, mul_zero]
  have h2 : ∑ u ∈ co G, lf G u * (gg (dg G u) / 4) = (∑ u ∈ co G, lf G u * gg (dg G u)) / 4 := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun u _ => by ring
  linarith

/-- Step (7). -/
theorem sum_W (h : Cex G r x) : ∑ w ∈ (co G).erase x, lf G w * gg (dg G w) < 4 / 3 := by
  classical
  have hxC : x ∈ co G := mem_co.2 h.two_le_max
  have hnn : ∀ w, 0 ≤ (lf G w : ℝ) * gg (dg G w) := fun w => mul_nonneg (Nat.cast_nonneg _) (gg_nonneg _)
  by_cases hW : ∀ w ∈ co G, lf G w = 0
  · rw [Finset.sum_eq_zero]
    · norm_num
    · intro w hw; rw [hW w (Finset.mem_of_mem_erase hw)]; simp
  · push Not at hW
    obtain ⟨w, hw, hw0⟩ := hW
    have hsz : sz (cg G) < sz G := sz_lt cg_le (v := w) (by have := dg_cg hw; omega)
    have hr := h.three_le
    have hr2 : ((r - 2 : ℕ) : ℝ) = r - 2 := by push_cast [Nat.cast_sub (by omega : 2 ≤ r)]; ring
    have hx0 : 0 < dg (cg G) x := by have := h.dg_cg_ge hxC; omega
    have h1 := h.ih _ hsz h.cg_conn _ h.cg_big x hx0
    rw [hr2] at h1
    have h2 := h.R_cg
    have h3 := h.lt
    rw [← Finset.add_sum_erase _ _ hxC] at h2
    have hd := dg_cg hxC
    have hl := h.lf_le_one x
    rcases (by omega : lf G x = 0 ∨ lf G x = 1) with h0 | h0
    · rw [h0] at hd h2
      rw [show dg (cg G) x = dg G x by omega] at h1
      push_cast at h2
      linarith
    · rw [h0] at hd h2
      rw [show dg (cg G) x = dg G x - 1 by omega] at h1
      have h4 : ee (dg G x) ≤ 3 / 4 * gg (dg G x) := by
        obtain ⟨a, b, ha, hab, ha2, hb2, ha1, hg, he, -⟩ := roots h.two_le_max
        have hb : 0 < b := ha.trans hab
        rw [hg, he, mul_one_div, le_div_iff₀ hb]
        nlinarith
      unfold ee at h4
      push_cast at h2
      linarith

end Cex

end RandicRadius
