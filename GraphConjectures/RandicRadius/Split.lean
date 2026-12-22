import GraphConjectures.RandicRadius.Cut

/-!
# The minimal counterexample has no cut vertices of small degree and no bridges
-/

open Finset SimpleGraph

namespace RandicRadius

variable {V : Type*} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}

theorem Big.le {r s : ℕ} (h : Big G r) (hs : s ≤ r) : Big G s := fun a b hab => by
  obtain ⟨y, hy, hr⟩ := h a b hab; exact ⟨y, hy, hs.trans hr⟩

section
variable {v x₀ u₀ : V} {A B : Finset V}

theorem plus_dg_pos {y : V} (h : Sep G v A B) (hv : G.Adj v x₀)
    (hy : 0 < dg G y) (hyA : y ∈ A ∨ y = v) : 0 < dg (plus G v x₀ A) y := by
  rcases hyA with h1 | rfl
  · unfold dg; rw [plus_side h h1]; exact hy
  · exact dg_pos (v := x₀) ⟨hv, by simp, by simp⟩

theorem plus_big_left (h : Sep G v A B) (hc : Conn G) (hx : x₀ ∈ B) (hv : G.Adj v x₀) {t : V} (ht : t ∈ A)
    (ht0 : 0 < dg G t) : Big (plus G v x₀ A) (G.dist v t + 1) := by
  have hcp := plus_conn h hc hx hv
  have hl := plus_leaf h hx hv
  have h1 : 0 < dg (plus G v x₀ A) x₀ := by rw [leaf_dg hl]; exact Nat.one_pos
  have h2 := plus_dg_pos h hv ht0 (Or.inl ht)
  have h3 := plus_dg_pos h hv (dg_pos hv) (Or.inr rfl)
  have hne : t ≠ x₀ := by rintro rfl; exact Finset.disjoint_left.1 h.disj ht hx
  have h4 := dist_leaf hl (hcp x₀ t h1 h2) hne
  have h5 := (hcp v t h3 h2).dist_anti (plus_le (G := G))
  exact (Big_of_dist hcp h1 h2).le (by omega)

/-- The radius of `B⁺`. -/
theorem plus_big_right (h : Sep G v A B) (hc : Conn G) {r : ℕ} (hb : Big G r) (hu : u₀ ∈ A) (hv : G.Adj v u₀)
    (hx : x₀ ∈ B) (hxv : G.Adj v x₀) {t s : V} (_ht : t ∈ A) (htmax : ∀ y ∈ A, 0 < dg G y → G.dist v y ≤ G.dist v t)
    (hs : s ∈ B) (hs0 : 0 < dg G s) (hst : G.dist v t ≤ G.dist v s) :
    Big (plus G v u₀ B) (r + 1 - G.dist v t) := by
  set K := plus G v u₀ B with hK
  have hS := h.symm
  have hcK : Conn K := plus_conn hS hc hu hv
  have hl : nb K u₀ = {v} := plus_leaf hS hu hv
  have hv0 : 0 < dg G v := dg_pos hv
  have hvK : 0 < dg K v := plus_dg_pos hS hv hv0 (Or.inr rfl)
  have hKG : K ≤ G := plus_le
  have hu0 : 0 < dg G u₀ := dg_pos hv.symm
  have hh : 1 ≤ G.dist v t := by
    have h1 := htmax u₀ hu hu0
    rw [dist_eq_one_iff_adj.2 hv] at h1; exact h1
  have hdv : 2 ≤ dg K v := by
    rw [hK, plus_dg_centre hS hu hv]
    have : 0 < (nb G v ∩ B).card := Finset.card_pos.2 ⟨x₀, Finset.mem_inter.2 ⟨mem_nb.2 hxv, hx⟩⟩
    omega
  intro P Q hPQ
  by_contra hcon
  push Not at hcon
  have hr : G.dist v t ≤ r := by have := hcon v hvK; omega
  have hM : ∀ y, 0 < dg K y → DC K P Q y ≤ r - G.dist v t := fun y hy => by have := hcon y hy; omega
  obtain ⟨P', Q', h1, h2, h3⟩ := centre_off_leaf hcK hl hdv hPQ hM
  obtain ⟨P'', Q'', g1, g2, g3⟩ := half_steps hcK h1 hvK (G.dist v t - 1)
  have hsK : 0 < dg K s := plus_dg_pos hS hv hs0 (Or.inl hs)
  have far : DC K P'' Q'' v + 2 * G.dist v t + 1 ≤ r := by
    rcases g3 with g3 | g3
    · omega
    · -- the centre is `v`
      have h5 := g2 s
      have h6 := h2 s hsK
      have h7 : 2 * G.dist v s ≤ DC K P'' Q'' s := by
        have h8 := (hcK v s hvK hsK).dist_anti hKG
        have h9 : P'' = v ∧ Q'' = v := by
          have hne : P'' = Q'' := by
            by_contra hh; unfold DC at g3; rw [ite_eq_right hh] at g3; omega
          subst hne
          rw [DC_self] at g3
          have : P'' = v := ((hcK P'' v g1.left hvK).dist_eq_zero_iff).1 (by omega)
          exact ⟨this, this⟩
        rw [h9.1, h9.2, DC_self]; omega
      omega
  obtain ⟨y, hy, hry⟩ := hb P'' Q'' (g1.mono hKG)
  have near : 0 < dg K y → False := fun hyK => by
    have h4 := DC_mono hKG hcK g1 hyK
    have h5 := g2 y
    have h6 := h2 y hyK
    omega
  rcases h.cover y hy with rfl | hyA | hyB
  · exact near hvK
  · have h4 := DC_tri (a := P'') (b := Q'') (hc v y hv0 hy)
    have h5 := htmax y hyA hy
    have h6 := DC_mono hKG hcK g1 hvK
    omega
  · exact near (plus_dg_pos hS hv hy (Or.inl hyB))

theorem Sep.exists_nbr (h : Sep G v A B) (hc : Conn G) (hv : 0 < dg G v) :
    ∀ (n : ℕ) (a : V), a ∈ A → 0 < dg G a → G.dist a v = n → ∃ u ∈ A, G.Adj v u := by
  intro n
  induction n with
  | zero =>
    intro a ha ha0 hd
    have := ((hc a v ha0 hv).dist_eq_zero_iff).1 hd
    subst this; exact absurd ha h.vA
  | succ n ih =>
    intro a ha ha0 hd
    have hne : a ≠ v := by rintro rfl; exact h.vA ha
    obtain ⟨w, hw, hdw⟩ := step (hc a v ha0 hv) hne
    rcases h.side ha hw with h1 | rfl
    · exact ih w h1 (dg_pos hw.symm) (by omega)
    · exact ⟨a, ha, hw.symm⟩

theorem Sep.dg_eq (h : Sep G v A B) : dg G v = (nb G v ∩ A).card + (nb G v ∩ B).card := by
  rw [← Finset.card_union_of_disjoint (h.disj.mono Finset.inter_subset_right Finset.inter_subset_right),
    ← Finset.inter_union_distrib_left]
  unfold dg
  congr 1
  ext w; rw [Finset.mem_inter, Finset.mem_union, mem_nb]
  constructor
  · intro hw
    rcases h.cover w (dg_pos hw.symm) with h1 | h1
    · exact absurd h1 hw.ne'
    · exact ⟨hw, h1⟩
  · exact fun hw => hw.1

theorem sqrt_two : √(2 : ℝ) = 2 * gg 2 := by
  have := nat_mul_gg 2; push_cast at this; exact this.symm

/-- estimate for bridges -/
theorem num_bridge (h : Sep G v A B) (hu : u₀ ∈ A) (hv : G.Adj v u₀) (hx : x₀ ∈ B) (hxv : G.Adj v x₀)
    (hq : (nb G v ∩ B).card = 1) (hd : 2 ≤ dg G v) :
    R (plus G v x₀ A) + R (plus G v u₀ B) - √2 ≤ R G := by
  have h1 := h.R_eq
  have h2 := plus_R h hx hxv
  have h3 := plus_R h.symm hu hv
  have h4 := h.dg_eq
  rw [hq] at h3 h4
  rw [← h4] at h2
  have h5 : SS G v B ≤ 1 := by
    unfold SS
    calc ∑ u ∈ nb G v ∩ B, gg (dg G u) ≤ ∑ _u ∈ nb G v ∩ B, (1 : ℝ) := Finset.sum_le_sum fun u _ => gg_le_one _
      _ = 1 := by rw [Finset.sum_const, hq]; simp
  have h6 : gg (dg G v) ≤ gg 2 := gg_anti (by norm_num) hd
  rw [sqrt_two]
  norm_num at h3
  nlinarith

/-- estimate for cut vertices whose neighbours have at least the same degree -/
theorem num_cut (h : Sep G v A B) (hu : u₀ ∈ A) (hv : G.Adj v u₀) (hx : x₀ ∈ B) (hxv : G.Adj v x₀)
    (hmin : ∀ w, G.Adj v w → dg G v ≤ dg G w) :
    R (plus G v x₀ A) + R (plus G v u₀ B) - √2 ≤ R G := by
  have h1 := h.R_eq
  have h2 := plus_R h hx hxv
  have h3 := plus_R h.symm hu hv
  have h4 := h.dg_eq
  have hd0 : 0 < dg G v := dg_pos hv
  have side : ∀ C : Finset V, SS G v C ≤ (nb G v ∩ C).card * gg (dg G v) := by
    intro C
    unfold SS
    calc ∑ u ∈ nb G v ∩ C, gg (dg G u) ≤ ∑ _u ∈ nb G v ∩ C, gg (dg G v) := by
          refine Finset.sum_le_sum fun u hu => gg_anti hd0 (hmin u ?_)
          exact mem_nb.1 (Finset.mem_inter.1 hu).1
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have sA := side A
  have sB := side B
  set p := (nb G v ∩ A).card with hp
  set q := (nb G v ∩ B).card with hq
  have hp1 : 1 ≤ p := Finset.card_pos.2 ⟨u₀, Finset.mem_inter.2 ⟨mem_nb.2 hv, hu⟩⟩
  have hq1 : 1 ≤ q := Finset.card_pos.2 ⟨x₀, Finset.mem_inter.2 ⟨mem_nb.2 hxv, hx⟩⟩
  have a1 : gg (dg G v) ≤ gg (p + 1) := gg_anti (by omega) (by omega)
  have b1 : gg (dg G v) ≤ gg (q + 1) := gg_anti (by omega) (by omega)
  have a2 : gg (p + 1) ≤ gg 2 := gg_anti (by norm_num) (by omega)
  have b2 : gg (q + 1) ≤ gg 2 := gg_anti (by norm_num) (by omega)
  have a3 : ((p : ℝ) + 1) * gg (p + 1) ^ 2 = 1 := by
    rw [gg_sq]; push_cast; field_simp
  have b3 : ((q : ℝ) + 1) * gg (q + 1) ^ 2 = 1 := by
    rw [gg_sq]; push_cast; field_simp
  have c3 : ((p : ℝ) + q) * gg (dg G v) ^ 2 = 1 := by
    rw [gg_sq, h4]; push_cast
    have : (0 : ℝ) < (p : ℝ) + q := by positivity
    field_simp
  have two : gg 2 ^ 2 = 1 / 2 := by rw [gg_sq]; norm_num
  have two1 := gg_nonneg 2
  have two2 := gg_le_one 2
  set a := gg (p + 1)
  set b := gg (q + 1)
  set g := gg (dg G v)
  set c := gg 2
  have hpR : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hqR : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have e1 : p * g * a ≤ p / 2 * (g ^ 2 + a ^ 2) := by nlinarith [mul_nonneg hpR (sq_nonneg (g - a))]
  have e2 : q * g * b ≤ q / 2 * (g ^ 2 + b ^ 2) := by nlinarith [mul_nonneg hqR (sq_nonneg (g - b))]
  have e3 : (1 - c) ^ 2 ≤ (1 - a) ^ 2 := by apply pow_le_pow_left₀ <;> linarith
  have e4 : (1 - c) ^ 2 ≤ (1 - b) ^ 2 := by apply pow_le_pow_left₀ <;> linarith
  -- the main inequality
  have e5 : p * g * a + q * g * b + a + b ≤ 1 + 2 * c := by nlinarith
  have f1 : (p * g) * (g - a) ≤ SS G v A * (g - a) := mul_le_mul_of_nonpos_right sA (by linarith)
  have f2 : (q * g) * (g - b) ≤ SS G v B * (g - b) := mul_le_mul_of_nonpos_right sB (by linarith)
  rw [sqrt_two]
  nlinarith

end

namespace Cex
variable {r : ℕ} {x : V}

theorem cut_aux (h : Cex G r x) {v x₀ u₀ : V} {A B : Finset V} (hS : Sep G v A B) (hu : u₀ ∈ A) (hv : G.Adj v u₀)
    (hx : x₀ ∈ B) (hxv : G.Adj v x₀) (hA : ∀ y ∈ A, 0 < dg G y) (hB : ∀ y ∈ B, 0 < dg G y)
    (hszA : sz (plus G v x₀ A) < sz G) (hszB : sz (plus G v u₀ B) < sz G)
    (hΔ : x ≠ v ∨ (nb G v ∩ A).card = 1 ∨ (nb G v ∩ B).card = 1)
    (hnum : R (plus G v x₀ A) + R (plus G v u₀ B) - √2 ≤ R G) {t s : V} (ht : t ∈ A)
    (htmax : ∀ y ∈ A, 0 < dg G y → G.dist v y ≤ G.dist v t) (hs : s ∈ B) (hst : G.dist v t ≤ G.dist v s) :
    False := by
  have hSs := hS.symm
  have c1 := plus_conn hS h.conn hx hxv
  have c2 := plus_conn hSs h.conn hu hv
  have i1 := h.ih _ hszA c1 _ (plus_big_left hS h.conn hx hxv ht (hA t ht))
  have i2 := h.ih _ hszB c2 _ (plus_big_right hS h.conn h.big hu hv hx hxv ht htmax hs (hB s hs) hst)
  have d1 := plus_dg_centre hS hx hxv
  have d2 := plus_dg_centre hSs hu hv
  have p1 : 1 ≤ (nb G v ∩ A).card := Finset.card_pos.2 ⟨u₀, Finset.mem_inter.2 ⟨mem_nb.2 hv, hu⟩⟩
  have q1 : 1 ≤ (nb G v ∩ B).card := Finset.card_pos.2 ⟨x₀, Finset.mem_inter.2 ⟨mem_nb.2 hxv, hx⟩⟩
  have hd := hS.dg_eq
  have key : ∃ yA yB, 2 ≤ dg (plus G v x₀ A) yA ∧ 2 ≤ dg (plus G v u₀ B) yB ∧
      (dg (plus G v x₀ A) yA = dg G x ∨ dg (plus G v u₀ B) yB = dg G x) := by
    have hx2 : 2 ≤ dg G x := by have := h.max v; omega
    by_cases hxv' : x = v
    · refine ⟨v, v, by omega, by omega, ?_⟩
      rcases hΔ with h1 | h1 | h1
      · exact absurd hxv' h1
      · right; rw [hxv']; omega
      · left; rw [hxv']; omega
    · rcases hS.cover x h.pos with h1 | h1 | h1
      · exact absurd h1 hxv'
      · have e : dg (plus G v x₀ A) x = dg G x := by unfold dg; rw [plus_side hS h1]
        exact ⟨x, v, by omega, by omega, Or.inl e⟩
      · have e : dg (plus G v u₀ B) x = dg G x := by unfold dg; rw [plus_side hSs h1]
        exact ⟨v, x, by omega, by omega, Or.inr e⟩
  obtain ⟨yA, yB, k1, k2, k3⟩ := key
  have j1 := i1 yA (by omega)
  have j2 := i2 yB (by omega)
  have hlt := h.lt
  have s1 : √(2 : ℝ) ≤ √(dg (plus G v x₀ A) yA : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast k1)
  have s2 : √(2 : ℝ) ≤ √(dg (plus G v u₀ B) yB : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast k2)
  have cast1 : (r : ℝ) + 1 - G.dist v t ≤ ((r + 1 - G.dist v t : ℕ) : ℝ) := by
    have : r + 1 ≤ (r + 1 - G.dist v t) + G.dist v t := by omega
    have : ((r + 1 : ℕ) : ℝ) ≤ ((r + 1 - G.dist v t : ℕ) : ℝ) + (G.dist v t : ℝ) := by exact_mod_cast this
    push_cast at this; linarith
  push_cast at j1
  rcases k3 with k3 | k3
  · rw [k3] at j1 s1; linarith
  · rw [k3] at j2 s2; linarith

/-- The reduction at a vertex `v` that separates `A` from `B`. -/
theorem cut (h : Cex G r x) {v x₀ u₀ : V} {A B : Finset V} (hS : Sep G v A B) (hu : u₀ ∈ A) (hv : G.Adj v u₀)
    (hx : x₀ ∈ B) (hxv : G.Adj v x₀) (hA : ∀ y ∈ A, 0 < dg G y) (hB : ∀ y ∈ B, 0 < dg G y)
    (hszA : sz (plus G v x₀ A) < sz G) (hszB : sz (plus G v u₀ B) < sz G)
    (hΔ : x ≠ v ∨ (nb G v ∩ A).card = 1 ∨ (nb G v ∩ B).card = 1)
    (hnum : R (plus G v x₀ A) + R (plus G v u₀ B) - √2 ≤ R G) : False := by
  obtain ⟨t, ht, htmax⟩ := Finset.exists_max_image A (fun y => G.dist v y) ⟨u₀, hu⟩
  obtain ⟨s, hs, hsmax⟩ := Finset.exists_max_image B (fun y => G.dist v y) ⟨x₀, hx⟩
  rcases le_total (G.dist v t) (G.dist v s) with h1 | h1
  · exact h.cut_aux hS hu hv hx hxv hA hB hszA hszB hΔ hnum ht (fun y hy _ => htmax y hy) hs h1
  · exact h.cut_aux hS.symm hx hxv hu hv hB hA hszB hszA (by tauto) (by linarith) hs (fun y hy _ => hsmax y hy) ht h1

end Cex

end RandicRadius
