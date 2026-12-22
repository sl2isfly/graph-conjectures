import Mathlib

/-!
# The Randić index as a quadratic form

For a graph `G` on a finite vertex type let `R G = ∑_{uv ∈ E} 1/√(d_u d_v)`.  All graphs that occur in the proof are
spanning subgraphs of one graph; deleted vertices stay as isolated vertices.
-/

open Finset SimpleGraph

namespace RandicRadius

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- the neighbours of `v` -/
noncomputable def nb (G : SimpleGraph V) (v : V) : Finset V := by
  classical exact Finset.univ.filter fun w => G.Adj v w

@[simp] theorem mem_nb {G : SimpleGraph V} {v w : V} : w ∈ nb G v ↔ G.Adj v w := by
  classical simp [nb]

/-- the degree -/
noncomputable def dg (G : SimpleGraph V) (v : V) : ℕ := (nb G v).card

/-- `1/√n` -/
noncomputable def gg (n : ℕ) : ℝ := 1 / √(n : ℝ)

/-- the Randić index -/
noncomputable def R (G : SimpleGraph V) : ℝ := (∑ u, ∑ v ∈ nb G u, gg (dg G u) * gg (dg G v)) / 2

theorem gg_zero : gg 0 = 0 := by simp [gg]
theorem gg_one : gg 1 = 1 := by simp [gg]
theorem gg_nonneg (n : ℕ) : 0 ≤ gg n := by unfold gg; positivity
theorem gg_pos {n : ℕ} (h : 0 < n) : 0 < gg n := by
  unfold gg; have : (0 : ℝ) < n := by exact_mod_cast h
  positivity
theorem gg_anti {m n : ℕ} (h : 0 < m) (hmn : m ≤ n) : gg n ≤ gg m := by
  unfold gg
  have h1 : (0 : ℝ) < m := by exact_mod_cast h
  have h2 : (m : ℝ) ≤ n := by exact_mod_cast hmn
  exact one_div_le_one_div_of_le (Real.sqrt_pos.2 h1) (Real.sqrt_le_sqrt h2)
theorem gg_le_one (n : ℕ) : gg n ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · rw [h, gg_zero]; norm_num
  · rw [← gg_one]; exact gg_anti Nat.one_pos h
theorem gg_sq (n : ℕ) : gg n ^ 2 = 1 / n := by
  unfold gg
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), one_pow]
theorem sqrt_mul_gg {n : ℕ} (h : 0 < n) : √(n : ℝ) * gg n = 1 := by
  unfold gg
  have h1 : (0 : ℝ) < n := by exact_mod_cast h
  field_simp
theorem nat_mul_gg (n : ℕ) : (n : ℝ) * gg n = √(n : ℝ) := by
  unfold gg
  rcases Nat.eq_zero_or_pos n with h | h
  · simp [h]
  · have h1 : (0 : ℝ) < n := by exact_mod_cast h
    rw [mul_one_div, Real.div_sqrt]

theorem adj_ne {G : SimpleGraph V} {u v : V} (h : G.Adj u v) : u ≠ v := h.ne

theorem dg_pos {G : SimpleGraph V} {u v : V} (h : G.Adj u v) : 0 < dg G u :=
  Finset.card_pos.2 ⟨v, mem_nb.2 h⟩

theorem exists_adj {G : SimpleGraph V} {u : V} (h : 0 < dg G u) : ∃ v, G.Adj u v := by
  obtain ⟨v, hv⟩ := Finset.card_pos.1 h; exact ⟨v, mem_nb.1 hv⟩

theorem nb_mono {G H : SimpleGraph V} (h : H ≤ G) (u : V) : nb H u ⊆ nb G u := fun _ hv =>
  mem_nb.2 (h (mem_nb.1 hv))

theorem dg_mono {G H : SimpleGraph V} (h : H ≤ G) (u : V) : dg H u ≤ dg G u :=
  Finset.card_le_card (nb_mono h u)

theorem sum_swap (G : SimpleGraph V) (f : V → V → ℝ) :
    ∑ u, ∑ v ∈ nb G u, f u v = ∑ u, ∑ v ∈ nb G u, f v u := by
  refine Finset.sum_comm' fun u v => ?_
  simp [G.adj_comm]

/-- The difference of the Randić indices of a graph and a spanning subgraph. -/
theorem R_sub {G H : SimpleGraph V} (h : H ≤ G) :
    R G - R H = (∑ u, ∑ v ∈ nb G u \ nb H u, gg (dg G u) * gg (dg G v)) / 2 -
      ∑ u, (gg (dg H u) - gg (dg G u)) * ∑ v ∈ nb H u, (gg (dg H v) + gg (dg G v)) / 2 := by
  have h1 : ∑ u, ∑ v ∈ nb G u, gg (dg G u) * gg (dg G v) =
      ∑ u, ∑ v ∈ nb G u \ nb H u, gg (dg G u) * gg (dg G v) +
        ∑ u, ∑ v ∈ nb H u, gg (dg G u) * gg (dg G v) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => (Finset.sum_sdiff (nb_mono h u)).symm
  have h2 : ∑ u, ∑ v ∈ nb H u, (gg (dg H u) * gg (dg H v) - gg (dg G u) * gg (dg G v)) =
      2 * ∑ u, (gg (dg H u) - gg (dg G u)) * ∑ v ∈ nb H u, (gg (dg H v) + gg (dg G v)) / 2 := by
    have e : ∀ u v, gg (dg H u) * gg (dg H v) - gg (dg G u) * gg (dg G v) =
        (gg (dg H u) - gg (dg G u)) * ((gg (dg H v) + gg (dg G v)) / 2) +
        (gg (dg H v) - gg (dg G v)) * ((gg (dg H u) + gg (dg G u)) / 2) := by intro u v; ring
    simp_rw [e, Finset.sum_add_distrib]
    rw [sum_swap H fun u v => (gg (dg H v) - gg (dg G v)) * ((gg (dg H u) + gg (dg G u)) / 2)]
    rw [two_mul]
    simp_rw [Finset.mul_sum]
  have h3 : ∑ u, ∑ v ∈ nb H u, (gg (dg H u) * gg (dg H v) - gg (dg G u) * gg (dg G v)) =
      ∑ u, ∑ v ∈ nb H u, gg (dg H u) * gg (dg H v) - ∑ u, ∑ v ∈ nb H u, gg (dg G u) * gg (dg G v) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_sub_distrib _ _
  unfold R
  linarith

/-- `G` without the edges from `v` to `S` -/
def star (G : SimpleGraph V) (v : V) (S : Finset V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ ¬(a = v ∧ b ∈ S) ∧ ¬(b = v ∧ a ∈ S)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun a h => G.loopless.irrefl a h.1⟩

theorem star_le (G : SimpleGraph V) (v : V) (S : Finset V) : star G v S ≤ G := fun _ _ h => h.1

section star
variable {G : SimpleGraph V} {v : V} {S : Finset V}

theorem star_adj {a b : V} : (star G v S).Adj a b ↔ G.Adj a b ∧ ¬(a = v ∧ b ∈ S) ∧ ¬(b = v ∧ a ∈ S) := Iff.rfl

theorem nb_star_center (hS : S ⊆ nb G v) : nb (star G v S) v = nb G v \ S := by
  have hv : v ∉ S := fun h => (mem_nb.1 (hS h)).ne rfl
  ext w
  rw [mem_nb, star_adj, Finset.mem_sdiff, mem_nb]
  constructor
  · rintro ⟨h1, h2, _⟩; exact ⟨h1, fun h => h2 ⟨rfl, h⟩⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 h.2, fun h => hv h.2⟩

theorem nb_star_mem {u : V} (hu : u ∈ S) (huv : u ≠ v) : nb (star G v S) u = (nb G u).erase v := by
  ext w
  rw [mem_nb, star_adj, Finset.mem_erase, mem_nb]
  constructor
  · rintro ⟨h1, _, h3⟩; exact ⟨fun h => h3 ⟨h, hu⟩, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨h2, fun h => huv h.1, fun h => h1 h.1⟩

theorem nb_star_other {u : V} (hu : u ∉ S) (huv : u ≠ v) : nb (star G v S) u = nb G u := by
  ext w
  rw [mem_nb, star_adj, mem_nb]
  constructor
  · rintro ⟨h1, _⟩; exact h1
  · intro h; exact ⟨h, fun h => huv h.1, fun h => hu h.2⟩

theorem dg_star_center (hS : S ⊆ nb G v) : dg (star G v S) v = dg G v - S.card := by
  unfold dg; rw [nb_star_center hS, Finset.card_sdiff_of_subset hS]

theorem dg_star_mem (hS : S ⊆ nb G v) {u : V} (hu : u ∈ S) : dg (star G v S) u = dg G u - 1 := by
  have h := mem_nb.1 (hS hu)
  unfold dg; rw [nb_star_mem hu h.ne', Finset.card_erase_of_mem (mem_nb.2 h.symm)]

theorem dg_star_other {u : V} (hu : u ∉ S) (huv : u ≠ v) : dg (star G v S) u = dg G u := by
  unfold dg; rw [nb_star_other hu huv]

/-- `D d = 1/√(d-1) - 1/√d` -/
noncomputable def DD (d : ℕ) : ℝ := gg (d - 1) - gg d

/-- The change of the Randić index when the edges from `v` to `S` are deleted. -/
theorem R_star (hS : S ⊆ nb G v) :
    R G - R (star G v S) = ∑ u ∈ S, (gg (dg G v) * gg (dg G u) -
      DD (dg G u) * ∑ y ∈ (nb G u).erase v, (gg (dg (star G v S) y) + gg (dg G y)) / 2) -
      (gg (dg G v - S.card) - gg (dg G v)) * ∑ y ∈ nb G v \ S, gg (dg G y) := by
  have hv : v ∉ S := fun h => (mem_nb.1 (hS h)).ne rfl
  have hne : ∀ u ∈ S, u ≠ v := fun u hu h => hv (h ▸ hu)
  rw [R_sub (star_le G v S)]
  have split : ∀ f : V → ℝ, (∀ u, u ∉ S → u ≠ v → f u = 0) → ∑ u, f u = ∑ u ∈ S, f u + f v := by
    intro f hf
    rw [← Finset.sum_subset (Finset.subset_univ (insert v S)), Finset.sum_insert hv, add_comm]
    intro u _ hu
    rw [Finset.mem_insert, not_or] at hu
    exact hf u hu.2 hu.1
  rw [split, split]
  · have a1 : ∑ u ∈ S, ∑ w ∈ nb G u \ nb (star G v S) u, gg (dg G u) * gg (dg G w) =
        ∑ u ∈ S, gg (dg G v) * gg (dg G u) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have : nb G u \ nb (star G v S) u = {v} := by
        rw [nb_star_mem hu (hne u hu)]
        ext w
        simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton, not_and]
        constructor
        · rintro ⟨h1, h2⟩
          by_contra h
          exact h2 h h1
        · rintro rfl
          exact ⟨mem_nb.2 (mem_nb.1 (hS hu)).symm, fun h => absurd rfl h⟩
      rw [this, Finset.sum_singleton, mul_comm]
    have a2 : ∑ w ∈ nb G v \ nb (star G v S) v, gg (dg G v) * gg (dg G w) =
        ∑ u ∈ S, gg (dg G v) * gg (dg G u) := by
      rw [nb_star_center hS, Finset.sdiff_sdiff_eq_self hS]
    have a3 : ∑ u ∈ S, (gg (dg (star G v S) u) - gg (dg G u)) *
        ∑ y ∈ nb (star G v S) u, (gg (dg (star G v S) y) + gg (dg G y)) / 2 =
        ∑ u ∈ S, DD (dg G u) * ∑ y ∈ (nb G u).erase v, (gg (dg (star G v S) y) + gg (dg G y)) / 2 := by
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [dg_star_mem hS hu, nb_star_mem hu (hne u hu)]; rfl
    have a4 : ∑ y ∈ nb (star G v S) v, (gg (dg (star G v S) y) + gg (dg G y)) / 2 =
        ∑ y ∈ nb G v \ S, gg (dg G y) := by
      rw [nb_star_center hS]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [Finset.mem_sdiff, mem_nb] at hy
      rw [dg_star_other hy.2 hy.1.ne']; ring
    rw [a1, a2, a3, a4, dg_star_center hS, Finset.sum_sub_distrib]
    ring
  · intro u hu huv
    rw [dg_star_other hu huv]; ring
  · intro u hu huv
    rw [nb_star_other hu huv, Finset.sdiff_self, Finset.sum_empty]

end star

/-- twice the number of edges -/
noncomputable def sz (G : SimpleGraph V) : ℕ := ∑ v, dg G v

theorem sz_lt {G H : SimpleGraph V} (h : H ≤ G) {v : V} (hv : dg H v < dg G v) : sz H < sz G :=
  Finset.sum_lt_sum (fun u _ => dg_mono h u) ⟨v, Finset.mem_univ v, hv⟩

/-- `R(G) ≥ √Δ` -/
theorem R_ge_sqrt (G : SimpleGraph V) {x : V} (hx : ∀ u, dg G u ≤ dg G x) :
    √(dg G x : ℝ) ≤ R G := by
  -- double counting: the edges at `N(x)`
  have hg : ∀ u v, G.Adj u v → gg (dg G u) * gg (dg G x) ≤ gg (dg G u) * gg (dg G v) := fun u v h =>
    mul_le_mul_of_nonneg_left (gg_anti (dg_pos h.symm) (hx v)) (gg_nonneg _)
  have hnn : ∀ u v, 0 ≤ gg (dg G u) * gg (dg G v) := fun u v => mul_nonneg (gg_nonneg _) (gg_nonneg _)
  have h1 : ∑ u ∈ insert x (nb G x), ∑ v ∈ nb G u, gg (dg G u) * gg (dg G v) ≤ 2 * R G := by
    unfold R
    rw [mul_div_cancel₀ _ (two_ne_zero)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun u _ _ => Finset.sum_nonneg fun v _ => hnn u v
  rw [Finset.sum_insert (by simp)] at h1
  have h2 : ∀ u ∈ nb G x, √(dg G u : ℝ) * gg (dg G x) ≤ ∑ v ∈ nb G u, gg (dg G u) * gg (dg G v) := by
    intro u _
    calc √(dg G u : ℝ) * gg (dg G x) = ∑ _v ∈ nb G u, gg (dg G u) * gg (dg G x) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
          congr 1; exact (nat_mul_gg _).symm
      _ ≤ _ := Finset.sum_le_sum fun v hv => hg u v (mem_nb.1 hv)
  have h3 : ∑ u ∈ nb G x, 2 * gg (dg G x) ≤
      ∑ v ∈ nb G x, gg (dg G x) * gg (dg G v) + ∑ u ∈ nb G x, √(dg G u : ℝ) * gg (dg G x) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u hu => ?_
    have hu0 : 0 < dg G u := dg_pos (mem_nb.1 hu).symm
    have e := sqrt_mul_gg hu0
    have p1 := gg_pos hu0
    have p2 : 2 ≤ gg (dg G u) + √(dg G u : ℝ) := by
      have p0 := Real.sqrt_nonneg (dg G u : ℝ)
      by_contra hcon
      push Not at hcon
      nlinarith [sq_nonneg (gg (dg G u) - √(dg G u : ℝ))]
    have p3 := gg_nonneg (dg G x)
    nlinarith
  have h4 := Finset.sum_le_sum h2
  rw [Finset.sum_const, nsmul_eq_mul] at h3
  have h5 : ((nb G x).card : ℝ) * (2 * gg (dg G x)) = 2 * √(dg G x : ℝ) := by
    rw [← nat_mul_gg]; unfold dg; ring
  linarith

end RandicRadius
