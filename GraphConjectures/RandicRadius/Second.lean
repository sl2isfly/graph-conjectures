import GraphConjectures.RandicRadius.Bounds

/-!
# The second lower bound

Deleting an edge between two core vertices increases the Randić index if a vertex `x` of maximum degree is not affected.  The
sum of these inequalities shows that most degrees are large.
-/

open Finset SimpleGraph

namespace RandicRadius

variable {V : Type*} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}

/-- the core neighbours of `u` different from `x` -/
noncomputable def n0 (G : SimpleGraph V) (x u : V) : Finset V := (nb (cg G) u).erase x

noncomputable def tau (G : SimpleGraph V) (x u : V) : ℝ := ∑ y ∈ n0 G x u, gg (dg G y)

noncomputable def sig (G : SimpleGraph V) (u : V) : ℝ := ∑ y ∈ nb G u, gg (dg G y)

theorem mem_n0 {x u y : V} : y ∈ n0 G x u ↔ y ≠ x ∧ G.Adj u y ∧ u ∈ co G ∧ y ∈ co G := by
  unfold n0; rw [Finset.mem_erase, mem_nb]; exact Iff.rfl

theorem swap_n0 (x : V) (f : V → V → ℝ) :
    ∑ u ∈ (co G).erase x, ∑ v ∈ n0 G x u, f u v = ∑ u ∈ (co G).erase x, ∑ v ∈ n0 G x u, f v u := by
  refine Finset.sum_comm' fun u v => ?_
  rw [mem_n0, mem_n0, Finset.mem_erase, Finset.mem_erase]
  constructor
  · rintro ⟨⟨h1, _⟩, h3, h4, h5, h6⟩; exact ⟨⟨h1, h4.symm, h6, h5⟩, h3, h6⟩
  · rintro ⟨⟨h1, h2, h3, h4⟩, h5, _⟩; exact ⟨⟨h1, h4⟩, h5, h2.symm, h4, h3⟩

/-- change of the Randić index when one edge is deleted -/
theorem R_edge {u y : V} (h : G.Adj u y) : R G - R (star G u {y}) =
    gg (dg G u) * gg (dg G y) - DD (dg G y) * (sig G y - gg (dg G u)) - DD (dg G u) * (sig G u - gg (dg G y)) := by
  have hyN : ({y} : Finset V) ⊆ nb G u := by rw [Finset.singleton_subset_iff, mem_nb]; exact h
  rw [R_star hyN, Finset.sum_singleton, Finset.card_singleton]
  have e1 : ∑ w ∈ (nb G y).erase u, (gg (dg (star G u {y}) w) + gg (dg G w)) / 2 = sig G y - gg (dg G u) := by
    unfold sig
    rw [← Finset.add_sum_erase _ _ (mem_nb.2 h.symm), add_sub_cancel_left]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [Finset.mem_erase, mem_nb] at hw
    rw [dg_star_other (by rw [Finset.mem_singleton]; exact hw.2.ne') hw.1]; ring
  have e2 : ∑ w ∈ nb G u \ {y}, gg (dg G w) = sig G u - gg (dg G y) := by
    unfold sig
    rw [← Finset.sum_sdiff hyN, Finset.sum_singleton]; ring
  rw [e1, e2]; rfl

/-- `√d - √(d-1) - 1/(2√d) ≥ 1/(8 d √d)` -/
theorem ee_sub {d : ℕ} (hd : 2 ≤ d) : gg d * gg d ^ 2 / 8 ≤ ee d - gg d / 2 := by
  obtain ⟨a, b, ha, hab, ha2, hb2, -, hg, he, -⟩ := roots hd
  have hb : 0 < b := ha.trans hab
  have e1 : (b - a) * (b + a) = 1 := by nlinarith
  have e2 : 1 / (2 * b) ≤ b - a := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have e3 : b - a - 1 / b / 2 = (b - a) ^ 2 / (2 * b) := by
    field_simp; nlinarith
  have e4 : 1 / b * (1 / b) ^ 2 / 8 = (1 / (2 * b)) ^ 2 / (2 * b) := by field_simp; norm_num
  rw [hg, he, e3, e4]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply pow_le_pow_left₀ (by positivity) e2

/-- the inequality for one edge; `a = 1/√p`, `b = 1/√q`, `5 ≤ p, q ≤ D` -/
theorem per_edge {a b D : ℝ} (ha : 0 < a) (hb : 0 < b) (hD : 0 < D) (h1 : 1 ≤ D * a ^ 2) (h2 : 1 ≤ D * b ^ 2) :
    (a ^ 2 + b ^ 2) / 3 - 287 / 10000 * D * (a * b * (a ^ 2 + b ^ 2)) ≤ a * b := by
  set ν := D * (a * b) with hν
  have hν1 : 1 ≤ ν := by
    have h3 : 1 * 1 ≤ (D * a ^ 2) * (D * b ^ 2) := mul_le_mul h1 h2 zero_le_one (by linarith)
    have h4 : (D * a ^ 2) * (D * b ^ 2) = ν ^ 2 := by rw [hν]; ring
    have h5 : 0 < ν := by positivity
    nlinarith
  have hS : D * (a ^ 2 + b ^ 2) ≤ ν ^ 2 + 1 := by
    have := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)
    have e : (D * a ^ 2 - 1) * (D * b ^ 2 - 1) = ν ^ 2 - D * (a ^ 2 + b ^ 2) + 1 := by rw [hν]; ring
    linarith
  have hS0 : 0 < D * (a ^ 2 + b ^ 2) := by positivity
  have cubic : (ν ^ 2 + 1) * (1 / 3 - 287 / 10000 * ν) ≤ ν := by
    nlinarith [mul_nonneg (sub_nonneg.2 hν1) (sq_nonneg (ν - 5.62)), sq_nonneg (ν - 5.62)]
  have main : D * (a ^ 2 + b ^ 2) * (1 / 3 - 287 / 10000 * ν) ≤ ν := by
    rcases le_total 0 (1 / 3 - 287 / 10000 * ν) with h | h
    · exact (mul_le_mul_of_nonneg_right hS h).trans cubic
    · have := mul_nonpos_of_nonneg_of_nonpos hS0.le h
      linarith
  have e1 : D * ((a ^ 2 + b ^ 2) / 3 - 287 / 10000 * D * (a * b * (a ^ 2 + b ^ 2))) =
      D * (a ^ 2 + b ^ 2) * (1 / 3 - 287 / 10000 * ν) := by rw [hν]; ring
  have e2 : D * (a * b) = ν := rfl
  exact le_of_mul_le_mul_left (by rw [e1, e2]; exact main) hD

namespace Cex
variable {r : ℕ} {x : V}

theorem n0_sub {u : V} : n0 G x u ⊆ nb (cg G) u := Finset.erase_subset _ _

/-- the number of core neighbours different from `x` -/
theorem n0_card (h : Cex G r x) {u : V} (hu : u ∈ co G) :
    ((n0 G x u).card : ℝ) + (if x ∈ nb G u then 1 else 0) + lf G u = dg G u := by
  classical
  have hxC : x ∈ co G := mem_co.2 h.two_le_max
  have h1 := dg_cg hu
  have h2 : (n0 G x u).card + (if x ∈ nb G u then 1 else 0) = dg (cg G) u := by
    unfold n0 dg
    split_ifs with hux
    · exact Finset.card_erase_add_one (mem_nb.2 ⟨mem_nb.1 hux, hu, hxC⟩)
    · rw [Finset.erase_eq_of_notMem fun hh => hux (mem_nb.2 (cg_le (mem_nb.1 hh))), add_zero]
  rw [← h1, ← h2]
  split_ifs <;> push_cast <;> ring

/-- the neighbours of `u`: core vertices different from `x`, leaves, and perhaps `x` -/
theorem sig_eq (h : Cex G r x) {u : V} (hu : u ∈ co G) :
    sig G u = tau G x u + lf G u + if x ∈ nb G u then gg (dg G x) else 0 := by
  classical
  have hxC : x ∈ co G := mem_co.2 h.two_le_max
  have e1 : sig G u = ∑ y ∈ nb (cg G) u, gg (dg G y) + ∑ y ∈ (nb G u).filter fun y => dg G y = 1, gg (dg G y) := by
    unfold sig
    rw [← Finset.sum_filter_add_sum_filter_not (nb G u) (fun y => y ∈ co G), Finset.filter_mem_eq_inter, nb_cg hu]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext y; rw [Finset.mem_filter, Finset.mem_filter, mem_co]
    constructor
    · rintro ⟨a, b⟩; exact ⟨a, by have := dg_pos (mem_nb.1 a).symm; omega⟩
    · rintro ⟨a, b⟩; exact ⟨a, by omega⟩
  have e2 : ∑ y ∈ (nb G u).filter fun y => dg G y = 1, gg (dg G y) = lf G u := by
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ)), Finset.sum_const, nsmul_eq_mul, mul_one]
    · rfl
    · intro y hy; rw [Finset.mem_filter] at hy; rw [hy.2, gg_one]
  have e3 : ∑ y ∈ nb (cg G) u, gg (dg G y) = tau G x u + if x ∈ nb G u then gg (dg G x) else 0 := by
    unfold tau n0
    split_ifs with hux
    · rw [← Finset.sum_erase_add _ _ (mem_nb.2 ⟨mem_nb.1 hux, hu, hxC⟩ : x ∈ nb (cg G) u)]
    · rw [Finset.erase_eq_of_notMem fun hh => hux (mem_nb.2 (cg_le (mem_nb.1 hh))), add_zero]
  rw [e1, e2, e3]; ring

/-- `T = ∑_{u ≠ x} τ_u /(d_u √d_u) ≤ 16/3` -/
theorem T_le (h : Cex G r x) :
    ∑ u ∈ (co G).erase x, tau G x u * gg (dg G u) * gg (dg G u) ^ 2 ≤ 16 / 3 := by
  classical
  -- the inequality for one edge
  have h1 : ∀ u ∈ (co G).erase x, ∀ y ∈ n0 G x u,
      gg (dg G u) * gg (dg G y) + DD (dg G y) * gg (dg G u) + DD (dg G u) * gg (dg G y) ≤
        DD (dg G y) * sig G y + DD (dg G u) * sig G u := by
    intro u hu y hy
    rw [Finset.mem_erase] at hu
    rw [mem_n0] at hy
    have h2 := h.edge_lt hy.2.1 (mem_co.1 hu.2) (mem_co.1 hy.2.2.2) hu.1.symm hy.1.symm
    have h3 := R_edge hy.2.1
    linarith
  -- summation
  have h2 : ∑ u ∈ (co G).erase x, (gg (dg G u) + 2 * DD (dg G u)) * tau G x u ≤
      ∑ u ∈ (co G).erase x, 2 * ((n0 G x u).card * (DD (dg G u) * sig G u)) := by
    have a1 := Finset.sum_le_sum fun u hu => Finset.sum_le_sum (h1 u hu)
    have a2 : ∑ u ∈ (co G).erase x, ∑ y ∈ n0 G x u,
        (gg (dg G u) * gg (dg G y) + DD (dg G y) * gg (dg G u) + DD (dg G u) * gg (dg G y)) =
        ∑ u ∈ (co G).erase x, (gg (dg G u) + 2 * DD (dg G u)) * tau G x u := by
      simp_rw [Finset.sum_add_distrib]
      rw [swap_n0 x fun u y => DD (dg G y) * gg (dg G u), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      unfold tau
      rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
    have a3 : ∑ u ∈ (co G).erase x, ∑ y ∈ n0 G x u, (DD (dg G y) * sig G y + DD (dg G u) * sig G u) =
        ∑ u ∈ (co G).erase x, 2 * ((n0 G x u).card * (DD (dg G u) * sig G u)) := by
      simp_rw [Finset.sum_add_distrib]
      rw [swap_n0 x fun u y => DD (dg G y) * sig G y, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    rw [a2, a3] at a1
    exact a1
  -- estimate for one vertex
  have h3 : ∀ u ∈ (co G).erase x, tau G x u * gg (dg G u) * gg (dg G u) ^ 2 / 4 - lf G u * gg (dg G u) ≤
      (gg (dg G u) + 2 * DD (dg G u)) * tau G x u - 2 * ((n0 G x u).card * (DD (dg G u) * sig G u)) := by
    intro u hu
    rw [Finset.mem_erase] at hu
    have hd := h.core_five hu.2
    have hc := h.n0_card hu.2
    have hs := h.sig_eq hu.2
    have hD := DD_nonneg (d := dg G u) (by omega)
    have hg := gg_sub (dg G u) (by omega)
    have he := ee_sub (d := dg G u) (by omega)
    have he2 := half_gg_le_ee (d := dg G u) (by omega)
    have hl := h.lf_le_one u
    have hτ0 : 0 ≤ tau G x u := Finset.sum_nonneg fun y _ => gg_nonneg _
    have hτ : (n0 G x u).card * gg (dg G x) ≤ tau G x u := by
      unfold tau
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun y hy => gg_anti ?_ (h.max y)
      rw [mem_n0] at hy; exact dg_pos hy.2.1.symm
    -- `n σ ≤ d τ + (d - 1) ε`
    have key : (n0 G x u).card * sig G u ≤ dg G u * tau G x u + ((dg G u : ℝ) - 1) * lf G u := by
      have hd1 : (5 : ℝ) ≤ dg G u := by exact_mod_cast hd
      have hn0 : (0 : ℝ) ≤ (n0 G x u).card := Nat.cast_nonneg _
      have hl' : (lf G u : ℝ) = 0 ∨ (lf G u : ℝ) = 1 := by
        rcases (by omega : lf G u = 0 ∨ lf G u = 1) with h0 | h0 <;> simp [h0]
      rw [hs]
      split_ifs at hc ⊢ with hux
      · rcases hl' with h0 | h0 <;> rw [h0] at hc ⊢ <;> nlinarith
      · rcases hl' with h0 | h0 <;> rw [h0] at hc ⊢ <;> nlinarith
    have key2 := mul_le_mul_of_nonneg_left key hD
    have e1 : ((dg G u : ℝ) - 1) * DD (dg G u) = gg (dg G u) - ee (dg G u) := by linarith
    have e2 : DD (dg G u) * (dg G u * tau G x u + ((dg G u : ℝ) - 1) * lf G u) =
        (gg (dg G u) - ee (dg G u)) * (tau G x u + lf G u) + DD (dg G u) * tau G x u := by
      rw [← e1]; ring
    rw [e2] at key2
    have hln : (0 : ℝ) ≤ lf G u := Nat.cast_nonneg _
    have f1 := mul_le_mul_of_nonneg_right he hτ0
    have f2 := mul_le_mul_of_nonneg_right he2 hln
    nlinarith
  have h4 := Finset.sum_le_sum h3
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_div] at h4
  have h5 := h.sum_W
  linarith

/-- splitting off the edges at `x` -/
theorem two_R' (h : Cex G r x) : 2 * R G = ∑ u ∈ (co G).erase x, gg (dg G u) * tau G x u +
    2 * ∑ v ∈ nb (cg G) x, gg (dg G x) * gg (dg G v) + 2 * ∑ w ∈ co G, lf G w * gg (dg G w) := by
  classical
  have hxC : x ∈ co G := mem_co.2 h.two_le_max
  rw [h.two_R, ← Finset.add_sum_erase _ _ hxC]
  have h1 : ∀ u ∈ (co G).erase x, ∑ v ∈ nb (cg G) u, gg (dg G u) * gg (dg G v) =
      gg (dg G u) * tau G x u + if x ∈ nb G u then gg (dg G u) * gg (dg G x) else 0 := by
    intro u hu
    rw [Finset.mem_erase] at hu
    unfold tau n0
    split_ifs with hux
    · rw [← Finset.sum_erase_add _ _ (mem_nb.2 ⟨mem_nb.1 hux, hu.2, hxC⟩ : x ∈ nb (cg G) u), Finset.mul_sum]
    · rw [Finset.erase_eq_of_notMem fun hh => hux (mem_nb.2 (cg_le (mem_nb.1 hh))), add_zero, Finset.mul_sum]
  have h2 : ((co G).erase x).filter (fun u => x ∈ nb G u) = nb (cg G) x := by
    ext u; rw [Finset.mem_filter, Finset.mem_erase, mem_nb, mem_nb]
    constructor
    · rintro ⟨⟨_, a⟩, b⟩; exact ⟨b.symm, hxC, a⟩
    · intro a; exact ⟨⟨a.1.ne', a.2.2⟩, a.1.symm⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_filter, h2]
  have h3 : ∑ u ∈ nb (cg G) x, gg (dg G u) * gg (dg G x) = ∑ v ∈ nb (cg G) x, gg (dg G x) * gg (dg G v) :=
    Finset.sum_congr rfl fun u _ => mul_comm _ _
  rw [h3]; ring

/-- The second bound. -/
theorem second_bound (h : Cex G r x) (hD : 81 ≤ dg G x) :
    ((co G).card - 1 : ℝ) / 3 + √(dg G x : ℝ) / √5 - (dg G x : ℝ) / 15 -
      287 / 10000 * dg G x * (16 / 3) ≤ R G := by
  classical
  have hxC : x ∈ co G := mem_co.2 h.two_le_max
  set D : ℝ := (dg G x : ℝ) with hDdef
  have hD81 : (81 : ℝ) ≤ D := by rw [hDdef]; exact_mod_cast hD
  have hD0 : 0 < D := by linarith
  -- the inequality for all edges that do not contain `x`
  have h1 : ∀ u ∈ (co G).erase x, ∀ y ∈ n0 G x u,
      (gg (dg G u) ^ 2 + gg (dg G y) ^ 2) / 3 - 287 / 10000 * D *
        (gg (dg G u) * gg (dg G y) * gg (dg G u) ^ 2 + gg (dg G u) * gg (dg G y) * gg (dg G y) ^ 2) ≤
      gg (dg G u) * gg (dg G y) := by
    intro u hu y hy
    rw [Finset.mem_erase] at hu
    rw [mem_n0] at hy
    have big : ∀ w ∈ co G, 1 ≤ D * gg (dg G w) ^ 2 := by
      intro w hw
      have e := (h.gg_core hw).2.2.1
      have : (dg G w : ℝ) ≤ D := by rw [hDdef]; exact_mod_cast h.max w
      nlinarith [sq_nonneg (gg (dg G w))]
    have := per_edge (h.gg_core hu.2).2.2.2.1 (h.gg_core hy.2.2.2).2.2.2.1 hD0 (big u hu.2) (big y hy.2.2.2)
    linarith
  have h2 : 2 / 3 * ∑ u ∈ (co G).erase x, (n0 G x u).card * gg (dg G u) ^ 2 -
      287 / 10000 * D * (2 * ∑ u ∈ (co G).erase x, tau G x u * gg (dg G u) * gg (dg G u) ^ 2) ≤
      ∑ u ∈ (co G).erase x, gg (dg G u) * tau G x u := by
    have a1 := Finset.sum_le_sum fun u hu => Finset.sum_le_sum (h1 u hu)
    have a2 : ∑ u ∈ (co G).erase x, ∑ y ∈ n0 G x u, gg (dg G u) * gg (dg G y) =
        ∑ u ∈ (co G).erase x, gg (dg G u) * tau G x u :=
      Finset.sum_congr rfl fun u _ => by unfold tau; rw [Finset.mul_sum]
    have b1 : ∑ u ∈ (co G).erase x, ∑ y ∈ n0 G x u, (gg (dg G u) ^ 2 + gg (dg G y) ^ 2) =
        2 * ∑ u ∈ (co G).erase x, (n0 G x u).card * gg (dg G u) ^ 2 := by
      simp_rw [Finset.sum_add_distrib]
      rw [swap_n0 x fun u y => gg (dg G y) ^ 2, ← two_mul]
      congr 1
      exact Finset.sum_congr rfl fun u _ => by rw [Finset.sum_const, nsmul_eq_mul]
    have b2 : ∑ u ∈ (co G).erase x, ∑ y ∈ n0 G x u,
        (gg (dg G u) * gg (dg G y) * gg (dg G u) ^ 2 + gg (dg G u) * gg (dg G y) * gg (dg G y) ^ 2) =
        2 * ∑ u ∈ (co G).erase x, tau G x u * gg (dg G u) * gg (dg G u) ^ 2 := by
      simp_rw [Finset.sum_add_distrib]
      rw [swap_n0 x fun u y => gg (dg G u) * gg (dg G y) * gg (dg G y) ^ 2, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      unfold tau
      rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    have a3 : ∑ u ∈ (co G).erase x, ∑ y ∈ n0 G x u,
        ((gg (dg G u) ^ 2 + gg (dg G y) ^ 2) / 3 - 287 / 10000 * D *
          (gg (dg G u) * gg (dg G y) * gg (dg G u) ^ 2 + gg (dg G u) * gg (dg G y) * gg (dg G y) ^ 2)) =
        (∑ u ∈ (co G).erase x, ∑ y ∈ n0 G x u, (gg (dg G u) ^ 2 + gg (dg G y) ^ 2)) / 3 - 287 / 10000 * D *
          ∑ u ∈ (co G).erase x, ∑ y ∈ n0 G x u,
            (gg (dg G u) * gg (dg G y) * gg (dg G u) ^ 2 + gg (dg G u) * gg (dg G y) * gg (dg G y) ^ 2) := by
      rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [a3, a2, b1, b2] at a1
    linarith
  -- the number of vertices
  have h3 : ∑ u ∈ (co G).erase x, (n0 G x u).card * gg (dg G u) ^ 2 =
      ((co G).card - 1) - ∑ u ∈ (co G).erase x, lf G u * gg (dg G u) ^ 2 - ∑ u ∈ nb (cg G) x, gg (dg G u) ^ 2 := by
    have e0 : ((co G).card : ℝ) - 1 = ∑ _u ∈ (co G).erase x, (1 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have := Finset.card_erase_add_one hxC
      have : (((co G).erase x).card : ℝ) + 1 = (co G).card := by exact_mod_cast this
      linarith
    have e1 : ∑ u ∈ nb (cg G) x, gg (dg G u) ^ 2 =
        ∑ u ∈ (co G).erase x, if x ∈ nb G u then gg (dg G u) ^ 2 else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext u; rw [Finset.mem_filter, Finset.mem_erase, mem_nb, mem_nb]
      constructor
      · intro a; exact ⟨⟨a.1.ne', a.2.2⟩, a.1.symm⟩
      · rintro ⟨⟨_, a⟩, b⟩; exact ⟨b.symm, hxC, a⟩
    rw [e0, e1, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu' := Finset.mem_erase.1 hu
    have a1 := h.n0_card hu'.2
    have a2 := (h.gg_core hu'.2).2.2.1
    split_ifs at a1 ⊢ with hux
    · have : ((n0 G x u).card : ℝ) = dg G u - lf G u - 1 := by linarith
      rw [this]; linarith
    · have : ((n0 G x u).card : ℝ) = dg G u - lf G u := by linarith
      rw [this]; linarith
  -- the edges at `x`
  have hc2 : √5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
  have hc0 : 0 < √(5 : ℝ) := by positivity
  have hgx := h.gg_core hxC
  have hgx9 : gg (dg G x) ≤ 1 / 9 := by
    have := gg_anti (by norm_num : 0 < 81) hD
    have e : gg 81 = 1 / 9 := by
      unfold gg; rw [show ((81 : ℕ) : ℝ) = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have h4 : ((dg G x : ℝ)) * (gg (dg G x) / √5 - 1 / 15) ≤
      ∑ v ∈ nb (cg G) x, (gg (dg G x) * gg (dg G v) - gg (dg G v) ^ 2 / 3) := by
    have a1 : ∀ v ∈ nb (cg G) x, gg (dg G x) / √5 - 1 / 15 ≤ gg (dg G x) * gg (dg G v) - gg (dg G v) ^ 2 / 3 := by
      intro v hv
      have hvC : v ∈ co G := by rw [nb_cg hxC] at hv; exact (Finset.mem_inter.1 hv).2
      have b1 := (h.gg_core hvC).1
      have b0 := (h.gg_core hvC).2.2.2.1
      set t : ℝ := 1 / √5 with ht
      have ht2 : t ^ 2 = 1 / 5 := by rw [ht, div_pow, hc2]; norm_num
      have ht0 : 0 < t := by positivity
      have b2 : gg (dg G v) ≤ t := by rw [ht, le_div_iff₀ hc0]; linarith
      have b3 : 1 / 3 ≤ t := by nlinarith
      have e : gg (dg G x) / √5 = gg (dg G x) * t := by rw [ht]; ring
      rw [e]
      nlinarith [mul_nonneg (sub_nonneg.2 b2) (by linarith : 0 ≤ (t + gg (dg G v)) / 3 - gg (dg G x))]
    have a2 : gg (dg G x) / √5 - 1 / 15 ≤ 0 := by
      have : (1 : ℝ) ≤ √5 := by nlinarith
      have hc22 : (2 : ℝ) ≤ √5 := by nlinarith
      have : gg (dg G x) / √5 ≤ 1 / 9 / 2 := by
        apply div_le_div₀ (by norm_num) hgx9 (by norm_num) hc22
      linarith
    have a3 := Finset.sum_le_sum a1
    rw [Finset.sum_const, nsmul_eq_mul] at a3
    have a4 : ((nb (cg G) x).card : ℝ) ≤ dg G x := by exact_mod_cast dg_mono cg_le x
    exact (mul_le_mul_of_nonpos_right a4 a2).trans a3
  have h5 : (dg G x : ℝ) * (gg (dg G x) / √5 - 1 / 15) = √(dg G x : ℝ) / √5 - (dg G x : ℝ) / 15 := by
    rw [← nat_mul_gg]; ring
  rw [h5, Finset.sum_sub_distrib, ← Finset.sum_div] at h4
  -- the pendant edges
  have h6 : (∑ u ∈ (co G).erase x, lf G u * gg (dg G u) ^ 2) / 3 ≤ ∑ w ∈ co G, lf G w * gg (dg G w) := by
    rw [← Finset.add_sum_erase _ _ hxC, Finset.sum_div]
    have : ∑ u ∈ (co G).erase x, lf G u * gg (dg G u) ^ 2 / 3 ≤ ∑ u ∈ (co G).erase x, lf G u * gg (dg G u) := by
      refine Finset.sum_le_sum fun u hu => ?_
      have hu' := Finset.mem_erase.1 hu
      obtain ⟨-, -, -, a1, a2⟩ := h.gg_core hu'.2
      have a3 : (0 : ℝ) ≤ lf G u := Nat.cast_nonneg _
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith) a3
    have : 0 ≤ (lf G x : ℝ) * gg (dg G x) := mul_nonneg (Nat.cast_nonneg _) (gg_nonneg _)
    linarith
  have h7 := h.T_le
  have h8 := h.two_R'
  have h9 := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ 287 / 10000 * D)
  rw [h3] at h2
  linarith

end Cex

end RandicRadius
