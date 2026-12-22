import GraphConjectures.RandicRadius.Pack

/-!
# Two lower bounds for the Randić index of the remaining graphs
-/

open Finset SimpleGraph

namespace RandicRadius

variable {V : Type*} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}

theorem swap_cg (f : V → V → ℝ) :
    ∑ u ∈ co G, ∑ v ∈ nb (cg G) u, f u v = ∑ u ∈ co G, ∑ v ∈ nb (cg G) u, f v u := by
  refine Finset.sum_comm' fun u v => ?_
  rw [mem_nb, mem_nb]
  constructor
  · rintro ⟨_, h⟩; exact ⟨h.symm, h.2.2⟩
  · rintro ⟨h, _⟩; exact ⟨h.2.2, h.symm⟩

namespace Cex
variable {r : ℕ} {x : V}

theorem two_R (h : Cex G r x) : 2 * R G = ∑ u ∈ co G, ∑ v ∈ nb (cg G) u, gg (dg G u) * gg (dg G v) +
    2 * ∑ w ∈ co G, lf G w * gg (dg G w) := by
  have h1 : 2 * R G = ∑ u, ∑ v ∈ nb G u, gg (dg G u) * gg (dg G v) := by unfold R; ring
  have h2 : ∑ u, ∑ v ∈ nb G u, gg (dg G u) * gg (dg G v) =
      ∑ u, ∑ v ∈ nb G u \ nb (cg G) u, gg (dg G u) * gg (dg G v) +
        ∑ u, ∑ v ∈ nb (cg G) u, gg (dg G u) * gg (dg G v) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => (Finset.sum_sdiff (nb_mono cg_le u)).symm
  have h3 : ∑ u, ∑ v ∈ nb (cg G) u, gg (dg G u) * gg (dg G v) =
      ∑ u ∈ co G, ∑ v ∈ nb (cg G) u, gg (dg G u) * gg (dg G v) := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_).symm
    rw [nb_cg_not hu, Finset.sum_empty]
  rw [h1, h2, h3, h.sum_pendant]; ring

theorem gg_core (h : Cex G r x) {u : V} (hu : u ∈ co G) : √5 * gg (dg G u) ≤ 1 ∧
    1 ≤ √(dg G x : ℝ) * gg (dg G u) ∧ (dg G u : ℝ) * gg (dg G u) ^ 2 = 1 ∧ 0 < gg (dg G u) ∧ gg (dg G u) ≤ 1 / 2 := by
  have h5 := h.core_five hu
  have hx := h.max u
  have h0 : 0 < dg G u := by omega
  have p := gg_pos h0
  have e := sqrt_mul_gg h0
  refine ⟨?_, ?_, ?_, p, ?_⟩
  · rw [← e]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast h5)) p.le
  · rw [← e]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast hx)) p.le
  · rw [gg_sq]
    have : (0 : ℝ) < dg G u := by exact_mod_cast h0
    field_simp
  · rw [← gg4]; exact gg_anti (by norm_num) (by omega)

/-- The first bound: `s (Δ + 5) R ≥ √5 Δ N + |W| (Δ + 5 - √5)`, where `s = √Δ`. -/
theorem first_bound (h : Cex G r x) :
    √5 * dg G x * (co G).card + (∑ w ∈ co G, (lf G w : ℝ)) * ((dg G x : ℝ) + 5 - √5) ≤
      √(dg G x : ℝ) * ((dg G x : ℝ) + 5) * R G := by
  set s := √(dg G x : ℝ) with hs
  set c := √(5 : ℝ) with hc
  set D : ℝ := (dg G x : ℝ) with hD
  have hxC : x ∈ co G := mem_co.2 h.two_le_max
  have hc2 : c ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hc0 : 0 < c := by positivity
  have hD5 : (5 : ℝ) ≤ D := by rw [hD]; exact_mod_cast h.core_five hxC
  have hs2 : s ^ 2 = D := Real.sq_sqrt (by linarith)
  have hs0 : 0 < s := Real.sqrt_pos.2 (by linarith)
  -- the edges between core vertices
  have h1 : ∀ u ∈ co G, ∀ v ∈ nb (cg G) u, c * s * (gg (dg G u) ^ 2 + gg (dg G v) ^ 2) ≤
      (D + 5) * (gg (dg G u) * gg (dg G v)) := by
    intro u hu v hv
    have hvC : v ∈ co G := by rw [nb_cg hu] at hv; exact (Finset.mem_inter.1 hv).2
    obtain ⟨a1, a2, -, -, -⟩ := h.gg_core hu
    obtain ⟨b1, b2, -, -, -⟩ := h.gg_core hvC
    have := mul_nonneg (by linarith : 0 ≤ s * gg (dg G v) - c * gg (dg G u))
      (by linarith : 0 ≤ s * gg (dg G u) - c * gg (dg G v))
    rw [← hs2, ← hc2]
    nlinarith
  have h2 : c * s * (2 * ∑ u ∈ co G, (dg (cg G) u : ℝ) * gg (dg G u) ^ 2) ≤
      (D + 5) * ∑ u ∈ co G, ∑ v ∈ nb (cg G) u, gg (dg G u) * gg (dg G v) := by
    have e1 : ∑ u ∈ co G, ∑ v ∈ nb (cg G) u, (gg (dg G u) ^ 2 + gg (dg G v) ^ 2) =
        2 * ∑ u ∈ co G, (dg (cg G) u : ℝ) * gg (dg G u) ^ 2 := by
      simp_rw [Finset.sum_add_distrib]
      rw [swap_cg fun u v => gg (dg G v) ^ 2, ← two_mul]
      congr 1
      exact Finset.sum_congr rfl fun u _ => by rw [Finset.sum_const, nsmul_eq_mul]; rfl
    rw [← e1, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun v hv => h1 u hu v hv
  have h3 : ∑ u ∈ co G, (dg (cg G) u : ℝ) * gg (dg G u) ^ 2 =
      (co G).card - ∑ u ∈ co G, lf G u * gg (dg G u) ^ 2 := by
    rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
    push_cast
    refine Finset.sum_congr rfl fun u hu => ?_
    have e := (h.gg_core hu).2.2.1
    have e' : (dg (cg G) u : ℝ) + lf G u = dg G u := by exact_mod_cast dg_cg hu
    rw [← add_mul, e', e]
  -- the pendant edges
  have h4 : (∑ w ∈ co G, (lf G w : ℝ)) * (D + 5 - c) ≤
      ∑ w ∈ co G, lf G w * (s * (D + 5) * gg (dg G w) - c * D * gg (dg G w) ^ 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    obtain ⟨a1, a2, -, a4, a5⟩ := h.gg_core hw
    set g := gg (dg G w)
    have e : s * (D + 5) * g - c * D * g ^ 2 - (D + 5 - c) = (s * g - 1) * ((D + 5) - c * (s * g + 1)) := by
      rw [← hs2]; ring
    have hc3 : c ≤ 9 / 4 := by nlinarith
    have hsg : s * g ≤ s / 2 := by nlinarith
    have hpos : 0 ≤ (D + 5) - c * (s * g + 1) := by
      have : c * (s * g + 1) ≤ 9 / 4 * (s / 2 + 1) := by
        apply mul_le_mul hc3 (by linarith) (by positivity) (by norm_num)
      nlinarith [sq_nonneg (s - 9 / 16)]
    nlinarith [mul_nonneg (by linarith : 0 ≤ s * g - 1) hpos]
  have h5 : ∑ w ∈ co G, lf G w * (s * (D + 5) * gg (dg G w) - c * D * gg (dg G w) ^ 2) =
      s * (D + 5) * ∑ w ∈ co G, lf G w * gg (dg G w) - c * D * ∑ w ∈ co G, lf G w * gg (dg G w) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  have h6 := h.two_R
  rw [h3] at h2
  have h7 := mul_le_mul_of_nonneg_left h2 hs0.le
  have h8 : s * (c * s * (2 * ((co G).card - ∑ u ∈ co G, lf G u * gg (dg G u) ^ 2))) =
      2 * (c * D * (co G).card - c * D * ∑ u ∈ co G, lf G u * gg (dg G u) ^ 2) := by rw [← hs2]; ring
  rw [h8] at h7
  have h9 : ∑ u ∈ co G, ∑ v ∈ nb (cg G) u, gg (dg G u) * gg (dg G v) =
      2 * R G - 2 * ∑ w ∈ co G, lf G w * gg (dg G w) := by linarith
  rw [h9] at h7
  linarith

end Cex

end RandicRadius
