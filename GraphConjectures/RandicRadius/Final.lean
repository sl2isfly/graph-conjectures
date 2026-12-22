import GraphConjectures.RandicRadius.Second

/-!
# There is no counterexample
-/

open Finset SimpleGraph

namespace RandicRadius

variable {V : Type*} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}

/-! ### Arithmetic; `s = √Δ`, `c = √5` -/

section arith
variable {s c : ℝ}

theorem ar_k2 (hs : 2.449 ≤ s) (hs' : s ≤ 9) (hc : 2.236 ≤ c) (k : ℕ) (hk : 2 ≤ k) :
    (s ^ 2 + 5) * ((3 / 2 * k + 2) * s + s ^ 2) ≤ c * s ^ 2 * (s ^ 2 + 7 * k - 5) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = 2 + j := ⟨k - 2, by omega⟩
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  push_cast
  have h1 : (s ^ 2 + 5) * (5 + s) ≤ c * (s * (s ^ 2 + 9)) := by
    have : 2.236 * (s * (s ^ 2 + 9)) ≤ c * (s * (s ^ 2 + 9)) := mul_le_mul_of_nonneg_right hc (by positivity)
    nlinarith [mul_nonneg (sub_nonneg.2 hs) (by nlinarith [sq_nonneg (s - 1)] : 0 ≤ 1.236 * s ^ 2 - 1.973 * s + 10.292)]
  have h2 : (s ^ 2 + 5) * (3 / 2) ≤ c * (s * 7) := by
    have : 2.236 * (s * 7) ≤ c * (s * 7) := mul_le_mul_of_nonneg_right hc (by positivity)
    nlinarith [mul_nonneg (by linarith : 0 ≤ s - 0.51) (by linarith : 0 ≤ 9.92 - s)]
  have h3 := mul_le_mul_of_nonneg_right h2 hj
  have h4 := mul_le_mul_of_nonneg_left (add_le_add h1 h3) (by linarith : 0 ≤ s)
  nlinarith

theorem ar_k1 (hs : 2.449 ≤ s) (hc : 2.236 ≤ c) (hc' : c ≤ 2.2361) :
    (s ^ 2 + 5) * (7 / 2 * s + s ^ 2) ≤ c * s ^ 2 * (s ^ 2 + 5) + 2 * (s ^ 2 + 5 - c) := by
  have h1 : 2.236 * (s ^ 2 * (s ^ 2 + 5)) ≤ c * (s ^ 2 * (s ^ 2 + 5)) := mul_le_mul_of_nonneg_right hc (by positivity)
  have h2 : 0.8 ≤ 1.236 * s ^ 2 - 3.5 * s + 2 := by nlinarith
  have h3 : 10 * 0.8 ≤ (s ^ 2 + 5) * (1.236 * s ^ 2 - 3.5 * s + 2) := by
    apply mul_le_mul _ h2 (by norm_num) (by positivity)
    nlinarith
  nlinarith

theorem ar_c1 (hs : 2.449 ≤ s) (hc : 2.236 ≤ c) :
    (s ^ 2 + 5) * (s + s ^ 2) ≤ c * s ^ 2 * (s ^ 2 + 1) := by
  have h1 : 2.236 * (s * (s ^ 2 + 1)) ≤ c * (s * (s ^ 2 + 1)) := mul_le_mul_of_nonneg_right hc (by positivity)
  have h2 : (s ^ 2 + 5) * (1 + s) ≤ c * (s * (s ^ 2 + 1)) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hs) (by nlinarith : 0 ≤ 1.236 * s ^ 2 + 2.026 * s + 2.198)]
  have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ s)
  nlinarith

theorem ar_c2 (hs : 2.6457 ≤ s) (hc : 2.236 ≤ c) :
    (s ^ 2 + 5) * (s + s ^ 2) ≤ c * s ^ 2 * s ^ 2 + 1 * (s ^ 2 + 5 - c) := by
  have h0 : 1 ≤ s ^ 4 := one_le_pow₀ (by linarith)
  have h1 : 2.236 * (s ^ 4 - 1) ≤ c * (s ^ 4 - 1) := mul_le_mul_of_nonneg_right hc (by linarith)
  have h2 : 0 ≤ 1.236 * s ^ 4 - s ^ 3 - 4 * s ^ 2 - 5 * s + 2.764 := by
    have p : 0 ≤ (s - 2.6457) * (1.236 * s ^ 3 + 2.27 * s ^ 2 + 2.005 * s + 0.3) :=
      mul_nonneg (by linarith) (by positivity)
    nlinarith [sq_nonneg s, mul_nonneg (sub_nonneg.2 hs) (by linarith : (0 : ℝ) ≤ s)]
  nlinarith

theorem ar_d1 (hs : 2.6457 ≤ s) (hc : 2.236 ≤ c) :
    (s ^ 2 + 5) * (2 * s + s ^ 2) ≤ c * s ^ 2 * (s ^ 2 + 2) + 1 * (s ^ 2 + 5 - c) := by
  have h0 : 1 ≤ s ^ 2 * (s ^ 2 + 2) := by nlinarith
  have h1 : 2.236 * (s ^ 2 * (s ^ 2 + 2) - 1) ≤ c * (s ^ 2 * (s ^ 2 + 2) - 1) :=
    mul_le_mul_of_nonneg_right hc (by linarith)
  have h2 : 0 ≤ 1.236 * s ^ 4 - 2 * s ^ 3 + 0.472 * s ^ 2 - 10 * s + 2.764 := by
    have p : 0 ≤ (s - 2.6457) * (1.236 * s ^ 3 + 1.27 * s ^ 2 + 3.832 * s + 0.1) :=
      mul_nonneg (by linarith) (by positivity)
    nlinarith [sq_nonneg s, mul_nonneg (sub_nonneg.2 hs) (by linarith : (0 : ℝ) ≤ s)]
  nlinarith

theorem ar_d2 (hs : 2.828 ≤ s) (hc : 2.236 ≤ c) :
    (s ^ 2 + 5) * (2 * s + s ^ 2) ≤ c * s ^ 2 * (s ^ 2 + 1) + 2 * (s ^ 2 + 5 - c) := by
  have h0 : 2 ≤ s ^ 2 * (s ^ 2 + 1) := by nlinarith
  have h1 : 2.236 * (s ^ 2 * (s ^ 2 + 1) - 2) ≤ c * (s ^ 2 * (s ^ 2 + 1) - 2) :=
    mul_le_mul_of_nonneg_right hc (by linarith)
  have h2 : 0 ≤ 1.236 * s ^ 4 - 2 * s ^ 3 - 0.764 * s ^ 2 - 10 * s + 5.528 := by
    have p : 0 ≤ (s - 2.828) * (1.236 * s ^ 3 + 1.495 * s ^ 2 + 3.464 * s - 0.21) :=
      mul_nonneg (by linarith) (by nlinarith [sq_nonneg s, pow_nonneg (by linarith : 0 ≤ s) 3])
    nlinarith [sq_nonneg s, mul_nonneg (sub_nonneg.2 hs) (by linarith : (0 : ℝ) ≤ s)]
  nlinarith

theorem lb {a D : ℝ} (hs2 : s ^ 2 = D) (hs : 0 < s) (ha : a ^ 2 ≤ D) : a ≤ s := by
  rw [← hs2] at ha
  exact le_of_sq_le_sq ha hs.le

theorem ub {a D : ℝ} (hs2 : s ^ 2 = D) (ha0 : 0 ≤ a) (ha : D ≤ a ^ 2) : s ≤ a := by
  rw [← hs2] at ha
  exact le_of_sq_le_sq ha ha0

end arith

namespace Cex
variable {r : ℕ} {x : V}

/-- the number of vertices of the core -/
theorem card_ge (h : Cex G r x) {T : Finset V} {k : ℕ} (hT : T.card = k + 1) (hTC : T ⊆ co G) (hxT : x ∈ T)
    (hsep : ∀ p ∈ T, ∀ q ∈ T, p ≠ q → 3 ≤ (cg G).dist p q) :
    dg (cg G) x + 1 + 7 * k ≤ (co G).card + 5 := by
  classical
  have h1 := pack_count hTC hsep
  rw [← Finset.add_sum_erase _ _ hxT] at h1
  have hcard : (T.erase x).card = k := by
    have : (T.erase x).card + 1 = T.card := Finset.card_erase_add_one hxT
    omega
  have hc2 : √5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
  have hc0 : 0 < √(5 : ℝ) := by positivity
  have hc3 : √(5 : ℝ) < 2.2361 := by nlinarith
  have hc4 : 2.236 < √(5 : ℝ) := by nlinarith
  have h2 : ∀ p ∈ T.erase x, (7 : ℝ) - 2 * √5 * (lf G p * gg (dg G p)) ≤ ((dg (cg G) p + 1 : ℕ) : ℝ) := by
    intro p hp
    have hpC := hTC (Finset.mem_of_mem_erase hp)
    have a1 := dg_cg hpC
    have a2 := h.lf_le_one p
    rcases (by omega : lf G p = 0 ∨ lf G p = 1) with h0 | h0
    · have a3 := h.core_six hpC h0
      rw [h0]
      have : (7 : ℝ) ≤ ((dg (cg G) p + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 7 ≤ dg (cg G) p + 1)
      push_cast at this ⊢
      linarith
    · have a3 := h.core_five hpC
      have e : dg (cg G) p + 1 = dg G p := by omega
      rw [e, h0]
      push_cast
      rw [one_mul]
      obtain ⟨-, -, b3, b4, -⟩ := h.gg_core hpC
      rcases (by omega : dg G p = 5 ∨ dg G p = 6 ∨ 7 ≤ dg G p) with h5 | h5 | h5
      · rw [h5] at b3 b4 ⊢
        push_cast at b3 ⊢
        have : 1 ≤ √5 * gg 5 := by
          have := sqrt_mul_gg (n := 5) (by norm_num)
          push_cast at this; linarith
        linarith
      · rw [h5] at b3 b4 ⊢
        push_cast at b3 ⊢
        have : (0.4 : ℝ) ≤ gg 6 := by nlinarith
        nlinarith
      · have : (7 : ℝ) ≤ dg G p := by exact_mod_cast h5
        nlinarith [mul_pos hc0 b4]
  have h3 := Finset.sum_le_sum h2
  rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul, ← Finset.mul_sum] at h3
  have h4 : ∑ p ∈ T.erase x, (lf G p : ℝ) * gg (dg G p) < 4 / 3 := by
    refine lt_of_le_of_lt ?_ h.sum_W
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase _ hTC)
      fun p _ _ => mul_nonneg (Nat.cast_nonneg _) (gg_nonneg _)
  have h5 : (7 * k : ℝ) - 6 < ((∑ p ∈ T.erase x, (dg (cg G) p + 1) : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    have : 2 * √5 * ∑ p ∈ T.erase x, (lf G p : ℝ) * gg (dg G p) < 6 := by nlinarith
    linarith
  have h6 : 7 * k < (∑ p ∈ T.erase x, (dg (cg G) p + 1)) + 6 := by
    have : ((7 * k : ℕ) : ℝ) < ((∑ p ∈ T.erase x, (dg (cg G) p + 1) + 6 : ℕ) : ℝ) := by
      push_cast at h5 ⊢; linarith
    exact_mod_cast this
  omega

/-- `|W|` -/
noncomputable def MM (G : SimpleGraph V) : ℕ := ∑ w ∈ co G, lf G w

/-- The first bound together with the assumption that `G` is a counterexample. -/
theorem star_bound (h : Cex G r x) {ρ : ℝ} (hr : (r : ℝ) / 2 - 1 ≤ ρ) {N M : ℕ} (hN : N ≤ (co G).card)
    (hM : M ≤ MM G) : ∃ s c : ℝ, s ^ 2 = dg G x ∧ 0 < s ∧ 2.236 ≤ c ∧ c ≤ 2.2361 ∧
      c * s ^ 2 * N + M * (s ^ 2 + 5 - c) < (s ^ 2 + 5) * (ρ * s + s ^ 2) := by
  have hxC : x ∈ co G := mem_co.2 h.two_le_max
  have h5 : (5 : ℝ) ≤ dg G x := by exact_mod_cast h.core_five hxC
  have hc2 : √5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
  have hc0 : 0 < √(5 : ℝ) := by positivity
  have hs2 : √(dg G x : ℝ) ^ 2 = dg G x := Real.sq_sqrt (by linarith)
  have hs0 : 0 < √(dg G x : ℝ) := Real.sqrt_pos.2 (by linarith)
  refine ⟨√(dg G x : ℝ), √5, hs2, hs0, by nlinarith, by nlinarith, ?_⟩
  have h1 := h.first_bound
  have h2 := h.lt
  have hM' : (∑ w ∈ co G, (lf G w : ℝ)) = (MM G : ℝ) := by unfold MM; push_cast; rfl
  rw [hM'] at h1
  rw [hs2]
  set s := √(dg G x : ℝ)
  set c := √(5 : ℝ)
  set D : ℝ := (dg G x : ℝ)
  have hc3 : c < 2.2361 := by nlinarith
  have hNR : (N : ℝ) ≤ (co G).card := by exact_mod_cast hN
  have hMR : (M : ℝ) ≤ MM G := by exact_mod_cast hM
  have a1 : c * D * N ≤ c * D * (co G).card := mul_le_mul_of_nonneg_left hNR (by positivity)
  have a2 : M * (D + 5 - c) ≤ (MM G : ℝ) * (D + 5 - c) := mul_le_mul_of_nonneg_right hMR (by linarith)
  have a3 : s * (D + 5) * R G < s * (D + 5) * (ρ + s) := by
    apply mul_lt_mul_of_pos_left _ (by positivity)
    linarith
  have a4 : s * (D + 5) * (ρ + s) = (D + 5) * (ρ * s + D) := by rw [← hs2]; ring
  linarith

theorem lf_le_MM {T : Finset V} (hT : T ⊆ co G) : ∑ w ∈ T, lf G w ≤ MM G :=
  Finset.sum_le_sum_of_subset hT

theorem lf_pos_of_leaf {w y : V} (hy : nb G y = {w}) : 1 ≤ lf G w := by
  unfold lf
  exact Finset.card_pos.2 ⟨y, Finset.mem_filter.2 ⟨mem_nb.2 (leaf_adj hy).symm, leaf_dg hy⟩⟩

set_option maxHeartbeats 1000000 in
/-- There is no counterexample. -/
theorem false_of (h : Cex G r x) (hW : lf G x = 1 → ∀ u, dg G u = dg G x → lf G u = 1) : False := by
  classical
  have hxC : x ∈ co G := mem_co.2 h.two_le_max
  have hx5 := h.core_five hxC
  have hdx := dg_cg hxC
  have hlx := h.lf_le_one x
  obtain ⟨T, k, hT, hTC, hxT, hsep, hcov, hrk⟩ := h.pack
  have hN := h.card_ge hT hTC hxT hsep
  have hrR : (r : ℝ) ≤ 3 * k + 6 := by exact_mod_cast hrk
  have hcount1 : dg (cg G) x + 1 ≤ (co G).card := by
    have := pack_count (G := G) (T := {x}) (by simpa using hxC) (by
      intro p hp q hq hpq
      rw [Finset.mem_singleton] at hp hq
      exact absurd (hp.trans hq.symm) hpq)
    simpa using this
  -- the maximum degree is at least six, and at least seven if `x` has a leaf
  have hx6 : 6 + lf G x ≤ dg G x := by
    rcases (by omega : lf G x = 0 ∨ lf G x = 1) with h0 | h0
    · have := h.core_six hxC h0; omega
    · obtain ⟨v, hv, hv0⟩ : ∃ v ∈ co G, lf G v = 0 := by
        by_contra hcon
        push Not at hcon
        have h1 := h.sum_W
        have h2 : ∀ w ∈ (co G).erase x, gg (dg G x) ≤ lf G w * gg (dg G w) := by
          intro w hw
          have hw' := Finset.mem_of_mem_erase hw
          have : lf G w = 1 := by have := hcon w hw'; have := h.lf_le_one w; omega
          rw [this]; push_cast; rw [one_mul]
          exact gg_anti (by have := h.core_five hw'; omega) (h.max w)
        have h3 := Finset.sum_le_sum h2
        rw [Finset.sum_const, nsmul_eq_mul] at h3
        have h4 : (dg G x : ℝ) - 1 ≤ (((co G).erase x).card : ℝ) := by
          have : ((co G).erase x).card + 1 = (co G).card := Finset.card_erase_add_one hxC
          have : ((dg G x : ℕ) : ℝ) ≤ ((((co G).erase x).card + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : dg G x ≤ ((co G).erase x).card + 1)
          push_cast at this; linarith
        have g0 := gg_nonneg (dg G x)
        have h5 := mul_le_mul_of_nonneg_right h4 g0
        have h6 := nat_mul_gg (dg G x)
        have h7 := (h.gg_core hxC).2.2.2.2
        have h8 : (2.2 : ℝ) ≤ √(dg G x : ℝ) := by
          apply Real.le_sqrt_of_sq_le
          have : (5 : ℝ) ≤ dg G x := by exact_mod_cast hx5
          linarith
        linarith
      have h1 := h.core_six hv hv0
      have h2 := h.max v
      have h3 : dg G v ≠ dg G x := fun hh => by have := hW h0 v hh; omega
      omega
  rcases Nat.lt_or_ge (dg G x) 81 with h81 | h81
  swap
  · -- large maximum degree
    have h1 := h.second_bound h81
    have h2 := h.lt
    have hD : (81 : ℝ) ≤ dg G x := by exact_mod_cast h81
    have hc2 : √5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
    have hc0 : 0 < √(5 : ℝ) := by positivity
    have hs2 : √(dg G x : ℝ) ^ 2 = dg G x := Real.sq_sqrt (by linarith)
    have hs9 : (9 : ℝ) ≤ √(dg G x : ℝ) := Real.le_sqrt_of_sq_le (by linarith)
    have h3 : 0.4472 * √(dg G x : ℝ) ≤ √(dg G x : ℝ) / √5 := by
      rw [le_div_iff₀ hc0]
      have : √(5 : ℝ) ≤ 2.2361 := by nlinarith
      nlinarith
    have h4 : (dg G x : ℝ) + 7 * k ≤ (co G).card + 5 := by
      exact_mod_cast (by omega : dg G x + 7 * k ≤ (co G).card + 5)
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    nlinarith
  have hD80 : (dg G x : ℝ) ≤ 80 := by exact_mod_cast (by omega : dg G x ≤ 80)
  have hD6 : (6 : ℝ) ≤ dg G x := by exact_mod_cast (by omega : 6 ≤ dg G x)
  rcases (by omega : 2 ≤ k ∨ k = 1 ∨ k = 0) with hk | hk | hk
  · -- `k ≥ 2`
    obtain ⟨s, c, hs2, hs0, hc, hc', hlt⟩ := h.star_bound (ρ := 3 / 2 * k + 2) (N := (co G).card) (M := 0)
      (by linarith) le_rfl (Nat.zero_le _)
    have h1 : (dg G x : ℝ) + 7 * k - 5 ≤ (co G).card := by
      have : ((dg G x + 7 * k : ℕ) : ℝ) ≤ (((co G).card + 5 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : dg G x + 7 * k ≤ (co G).card + 5)
      push_cast at this; linarith
    have h2 := ar_k2 (s := s) (c := c) (lb hs2 hs0 (by norm_num; linarith)) (ub hs2 (by norm_num) (by norm_num; linarith)) hc k hk
    have h3 : c * s ^ 2 * (s ^ 2 + 7 * k - 5) ≤ c * s ^ 2 * (co G).card :=
      mul_le_mul_of_nonneg_left (by rw [hs2]; exact h1) (by positivity)
    push_cast at hlt
    linarith
  · -- `k = 1`
    subst hk
    obtain ⟨p, hp⟩ : ∃ p, T.erase x = {p} := Finset.card_eq_one.1 (by
      have : (T.erase x).card + 1 = T.card := Finset.card_erase_add_one hxT
      omega)
    have hpT : p ∈ T.erase x := by rw [hp]; simp
    have hpC := hTC (Finset.mem_of_mem_erase hpT)
    have hpx := Finset.ne_of_mem_erase hpT
    have h1 := pack_count hTC hsep
    rw [← Finset.add_sum_erase _ _ hxT, hp, Finset.sum_singleton] at h1
    have h2 := lf_le_MM hTC
    rw [← Finset.add_sum_erase _ _ hxT, hp, Finset.sum_singleton] at h2
    have hdp := dg_cg hpC
    have hlp := h.lf_le_one p
    have hp5 := h.core_five hpC
    have hp6 : lf G p = 0 → 6 ≤ dg G p := h.core_six hpC
    obtain ⟨s, c, hs2, hs0, hc, hc', hlt⟩ := h.star_bound (ρ := 7 / 2) (N := (co G).card) (M := MM G)
      (by push_cast at hrR; linarith) le_rfl le_rfl
    have h3 := ar_k1 (s := s) (c := c) (lb hs2 hs0 (by norm_num; linarith)) hc hc'
    -- `N ≥ Δ + 5 + e` and `|W| ≥ 2 - e` for some `e ≥ 0`
    obtain ⟨e, he1, he2⟩ : ∃ e : ℕ, dg G x + 5 + e ≤ (co G).card ∧ 2 ≤ MM G + e := by
      rcases (by omega : lf G x = 0 ∨ lf G x = 1) with a | a <;>
        rcases (by omega : lf G p = 0 ∨ lf G p = 1) with b | b
      · have := hp6 b; exact ⟨2, by omega, by omega⟩
      · exact ⟨1, by omega, by omega⟩
      · have := hp6 b; exact ⟨1, by omega, by omega⟩
      · exact ⟨0, by omega, by omega⟩
    have he1R : s ^ 2 + 5 + e ≤ (co G).card := by rw [hs2]; exact_mod_cast he1
    have he2R : (2 : ℝ) ≤ MM G + e := by exact_mod_cast he2
    have heR : (0 : ℝ) ≤ e := Nat.cast_nonneg _
    have b1 : c * s ^ 2 * (s ^ 2 + 5 + e) ≤ c * s ^ 2 * (co G).card :=
      mul_le_mul_of_nonneg_left he1R (by positivity)
    have hsD : 0 ≤ s ^ 2 := sq_nonneg s
    have b2 : (2 - e) * (s ^ 2 + 5 - c) ≤ (MM G : ℝ) * (s ^ 2 + 5 - c) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have b4 : 2.236 * s ^ 2 ≤ c * s ^ 2 := mul_le_mul_of_nonneg_right hc hsD
    have b3 : 0 ≤ (e : ℝ) * (c * s ^ 2 - (s ^ 2 + 5 - c)) := mul_nonneg heR (by linarith)
    linarith
  · -- `k = 0`: all core vertices have distance at most two from `x`
    subst hk
    have hTx : T = {x} := by
      obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hT
      rw [ha, Finset.mem_singleton] at hxT
      rw [ha, hxT]
    have hnear : ∀ y ∈ co G, (cg G).dist x y ≤ 2 := by
      intro y hy
      obtain ⟨p, hp, hd⟩ := hcov y hy
      rw [hTx, Finset.mem_singleton] at hp
      rw [← hp]; exact hd
    have hMx : lf G x ≤ MM G := by
      have := lf_le_MM (G := G) (T := {x}) (by simpa using hxC)
      simpa using this
    rcases Nat.lt_or_ge r 5 with hr5 | hr5
    · have hr4 : (r : ℝ) ≤ 4 := by exact_mod_cast (by omega : r ≤ 4)
      obtain ⟨s, c, hs2, hs0, hc, hc', hlt⟩ := h.star_bound (ρ := 1) (N := dg (cg G) x + 1) (M := lf G x)
        (by linarith) hcount1 hMx
      rcases (by omega : lf G x = 0 ∨ lf G x = 1) with a | a
      · have h1 := ar_c1 (s := s) (c := c) (lb hs2 hs0 (by norm_num; linarith)) hc
        have e : ((dg (cg G) x + 1 : ℕ) : ℝ) = s ^ 2 + 1 := by
          rw [hs2]; exact_mod_cast (by omega : dg (cg G) x + 1 = dg G x + 1)
        rw [e, a] at hlt
        push_cast at hlt
        linarith
      · have hD7 : (7 : ℝ) ≤ dg G x := by exact_mod_cast (by omega : 7 ≤ dg G x)
        have h1 := ar_c2 (s := s) (c := c) (lb hs2 hs0 (by norm_num; linarith)) hc
        have e : ((dg (cg G) x + 1 : ℕ) : ℝ) = s ^ 2 := by
          rw [hs2]; exact_mod_cast (by omega : dg (cg G) x + 1 = dg G x)
        rw [e, a] at hlt
        push_cast at hlt
        linarith
    · -- there is a leaf at distance three from `x`
      obtain ⟨y, hy, hry⟩ := h.big x x (IsC.self h.pos)
      rw [DC_self] at hry
      have hF := h.cg_conn
      have hyC : y ∉ co G := by
        intro hyC
        have h1 := hnear y hyC
        have h2 := (hF x y (h.cg_pos hxC) (h.cg_pos hyC)).dist_anti cg_le
        omega
      obtain ⟨w, hw, hyw⟩ := h.leaf_nbr hy hyC
      have hwd : 2 ≤ G.dist x w := by
        have := dist_adj' (y := x) (leaf_adj hyw); omega
      have hwx : w ≠ x := by rintro rfl; rw [SimpleGraph.dist_self] at hwd; omega
      have hwN : ¬ G.Adj x w := fun hh => by rw [dist_eq_one_iff_adj.2 hh] at hwd; omega
      have hlw : lf G w = 1 := by
        have := lf_pos_of_leaf hyw; have := h.lf_le_one w; omega
      have hM2 : lf G x + 1 ≤ MM G := by
        have := lf_le_MM (G := G) (T := {x, w}) (by
          intro z hz; rw [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption)
        rw [Finset.sum_pair hwx.symm, hlw] at this
        exact this
      have hN2 : dg (cg G) x + 2 ≤ (co G).card := by
        have h1 : (insert w (insert x (nb (cg G) x))).card = dg (cg G) x + 2 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem (by simp)]
          · rfl
          · rw [Finset.mem_insert, mem_nb]
            rintro (hh | hh)
            · exact hwx hh
            · exact hwN hh.1
        rw [← h1]
        refine Finset.card_le_card fun z hz => ?_
        rw [Finset.mem_insert, Finset.mem_insert, mem_nb] at hz
        rcases hz with rfl | rfl | hz
        · exact hw
        · exact hxC
        · exact hz.2.2
      have hr6 : (r : ℝ) / 2 - 1 ≤ 2 := by push_cast at hrR; linarith
      -- the general bound for `N` core vertices and `M` leaves
      have use : ∀ N M : ℕ, N ≤ (co G).card → M ≤ MM G → ∃ s c : ℝ, s ^ 2 = dg G x ∧ 0 < s ∧ 2.236 ≤ c ∧
          c ≤ 2.2361 ∧ c * s ^ 2 * N + M * (s ^ 2 + 5 - c) < (s ^ 2 + 5) * (2 * s + s ^ 2) :=
        fun N M hN hM => h.star_bound hr6 hN hM
      -- a centre at which all distances are at most two
      have centre : ∀ c ∈ co G, (∀ y ∈ co G, G.dist c y ≤ 2) → (∀ w' ∈ co G, lf G w' = 1 → G.dist c w' ≤ 1) → False := by
        intro c hcC h1 h2
        obtain ⟨y', hy', hr'⟩ := h.big c c (IsC.self (by rw [mem_co] at hcC; omega))
        rw [DC_self] at hr'
        by_cases hy'C : y' ∈ co G
        · have := h1 y' hy'C; omega
        · obtain ⟨w', hw', hyw'⟩ := h.leaf_nbr hy' hy'C
          have h3 : lf G w' = 1 := by
            have := lf_pos_of_leaf hyw'; have := h.lf_le_one w'; omega
          have h4 := h2 w' hw' h3
          have h5 := dist_adj' (y := c) (leaf_adj hyw')
          omega
      have near2 : ∀ c ∈ co G, ∀ y ∈ co G, (co G).card < dg (cg G) c + dg (cg G) y + 2 → G.dist c y ≤ 2 := by
        intro c hc y hy hlt
        by_contra hcon
        have hne : c ≠ y := by rintro rfl; rw [SimpleGraph.dist_self] at hcon; omega
        have := h.common hc hy hne (by omega)
        omega
      rcases (by omega : lf G x = 0 ∨ lf G x = 1) with a | a
      · rcases (by omega : 7 ≤ dg G x ∨ dg G x = 6) with h7 | h7
        · obtain ⟨s, c, hs2, hs0, hc, hc', hlt⟩ := use (dg G x + 2) 1 (by omega) (by omega)
          have hD7 : (7 : ℝ) ≤ dg G x := by exact_mod_cast h7
          have h1 := ar_d1 (s := s) (c := c) (lb hs2 hs0 (by norm_num; linarith)) hc
          push_cast at hlt
          rw [← hs2] at hlt
          linarith
        · by_cases h9 : 9 ≤ (co G).card
          · obtain ⟨s, c, hs2, hs0, hc, hc', hlt⟩ := use 9 1 h9 (by omega)
            rw [h7] at hs2; push_cast at hs2 hlt
            rw [hs2] at hlt
            have := ub hs2 (by norm_num : (0 : ℝ) ≤ 2.45) (by norm_num)
            linarith
          · by_cases hM : 2 ≤ MM G
            · obtain ⟨s, c, hs2, hs0, hc, hc', hlt⟩ := use 8 2 (by omega) hM
              rw [h7] at hs2; push_cast at hs2 hlt
              rw [hs2] at hlt
              have := ub hs2 (by norm_num : (0 : ℝ) ≤ 2.45) (by norm_num)
              linarith
            · -- eight core vertices and one leaf, at `w`
              have honly : ∀ w' ∈ co G, w' ≠ w → lf G w' = 0 := by
                intro w' hw' hne
                have := lf_le_MM (G := G) (T := {w, w'}) (by
                  intro z hz; rw [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl <;> assumption)
                rw [Finset.sum_pair hne.symm, hlw] at this
                omega
              refine centre w hw (fun y hy => ?_) fun w' hw' hl' => ?_
              · by_cases hyw' : y = w
                · rw [hyw', SimpleGraph.dist_self]; omega
                · have h1 := honly y hy hyw'
                  have h2 := h.core_six hy h1
                  have h3 := dg_cg hy
                  have h4 := h.dg_cg_ge hw
                  exact near2 w hw y hy (by omega)
              · by_cases hne : w' = w
                · rw [hne, SimpleGraph.dist_self]; omega
                · have := honly w' hw' hne; omega
      · rcases (by omega : 8 ≤ dg G x ∨ dg G x = 7) with h8 | h8
        · obtain ⟨s, c, hs2, hs0, hc, hc', hlt⟩ := use (dg G x + 1) 2 (by omega) (by omega)
          have hD8 : (8 : ℝ) ≤ dg G x := by exact_mod_cast h8
          have h1 := ar_d2 (s := s) (c := c) (lb hs2 hs0 (by norm_num; linarith)) hc
          push_cast at hlt
          rw [← hs2] at hlt
          linarith
        · by_cases h9 : 9 ≤ (co G).card
          · obtain ⟨s, c, hs2, hs0, hc, hc', hlt⟩ := use 9 2 h9 (by omega)
            rw [h8] at hs2; push_cast at hs2 hlt
            rw [hs2] at hlt
            have := ub hs2 (by norm_num : (0 : ℝ) ≤ 2.65) (by norm_num)
            linarith
          · by_cases hM : 3 ≤ MM G
            · obtain ⟨s, c, hs2, hs0, hc, hc', hlt⟩ := use 8 3 (by omega) hM
              rw [h8] at hs2; push_cast at hs2 hlt
              rw [hs2] at hlt
              have := ub hs2 (by norm_num : (0 : ℝ) ≤ 2.65) (by norm_num)
              linarith
            · -- eight core vertices and two leaves, at `x` and `w`
              have honly : ∀ w' ∈ co G, w' ≠ w → w' ≠ x → lf G w' = 0 := by
                intro w' hw' hne hne'
                have := lf_le_MM (G := G) (T := {x, w, w'}) (by
                  intro z hz
                  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl | rfl <;> assumption)
                rw [Finset.sum_insert (by
                  rw [Finset.mem_insert, Finset.mem_singleton, not_or]
                  exact ⟨hwx.symm, fun hh => hne' hh.symm⟩), Finset.sum_pair hne.symm, hlw] at this
                omega
              -- a common neighbour of `x` and `w`
              obtain ⟨c, hxc, hdc⟩ := step (hF x w (h.cg_pos hxC) (h.cg_pos hw)) hwx.symm
              have hd2 := hnear w hw
              have hcw : c ≠ w := by rintro rfl; exact hwN hxc.1
              have hcw' : (cg G).Adj c w := by
                rw [← dist_eq_one_iff_adj]
                have := (hF c w (dg_pos hxc.symm) (h.cg_pos hw)).pos_dist_of_ne hcw
                omega
              have hcC : c ∈ co G := hxc.2.2
              have hlc := honly c hcC hcw hxc.1.ne'
              have h6 := h.core_six hcC hlc
              have hdc' := dg_cg hcC
              refine centre c hcC (fun y hy => ?_) fun w' hw' hl' => ?_
              · have h4 := h.dg_cg_ge hy
                exact near2 c hcC y hy (by omega)
              · by_cases hne : w' = w
                · rw [hne, dist_eq_one_iff_adj.2 hcw'.1]
                · by_cases hne' : w' = x
                  · rw [hne', dist_eq_one_iff_adj.2 hxc.1.symm]
                  · have := honly w' hw' hne hne'; omega

theorem false (h : Cex G r x) : False := by
  by_cases hex : ∃ x', dg G x' = dg G x ∧ lf G x' = 0
  · obtain ⟨x', h1, h2⟩ := hex
    exact (h.congr_max h1).false_of fun hh => by omega
  · push Not at hex
    refine h.false_of fun _ u hu => ?_
    have := hex u hu; have := h.lf_le_one u; omega

end Cex

/-- **Main theorem**: `R(G) ≥ r/2 + √Δ - 1` if every centre (vertex or midpoint of an edge) has distance at least `r/2` from some
vertex. -/
theorem good : ∀ (n : ℕ) (G : SimpleGraph V), sz G = n → Good G := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G hn hc r hb x hx
    by_contra hcon
    push Not at hcon
    obtain ⟨x', -, hx'⟩ := Finset.exists_max_image Finset.univ (dg G) ⟨x, Finset.mem_univ x⟩
    have h1 := hx' x (Finset.mem_univ x)
    have h2 : √(dg G x : ℝ) ≤ √(dg G x' : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast h1)
    exact Cex.false (G := G) (r := r) (x := x') {
      conn := hc
      big := hb
      max := fun u => hx' u (Finset.mem_univ u)
      pos := by omega
      lt := by linarith
      ih := fun H hH => ih (sz H) (hn ▸ hH) H rfl }

end RandicRadius
