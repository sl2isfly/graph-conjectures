import GraphConjectures.TreePath.Sorted

/-!
# The path maximises the hitting time asymmetry index among all trees

Conjectures 7.1 and 7.2 of S. Tamura, J. L. Palacios and A. Petojević, *The hitting time asymmetry index of
graphs*, arXiv:2612.03860 (December 2026).
-/

open Finset SimpleGraph

namespace TreePath

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The transmission `Tr(v) = ∑_w d(v, w)` of a vertex. -/
noncomputable def Tr (G : SimpleGraph V) (v : V) : ℤ := ∑ w, (G.dist v w : ℤ)

/-- **Conjecture 7.2.**  Let `T` be a tree with `n` vertices, `t₀ ≤ … ≤ tₙ₋₁` its transmissions and
`p₀ ≤ … ≤ pₙ₋₁` those of the path.  For `2 k ≤ n` the sum of the `k` largest minus the sum of the `k` smallest
transmissions is maximal for the path: `∑_{i<k} (t_{n-1-i} - t_i) ≤ ∑_{i<k} (p_{n-1-i} - p_i)`. -/
theorem conjecture_7_2 {T : SimpleGraph V} (hT : T.IsTree) {n k : ℕ} (hk : 2 * k ≤ n)
    (σ : Fin n ≃ V) (_hσ : Monotone fun i => Tr T (σ i))
    (τ : Fin n ≃ Fin n) (hτ : Monotone fun i => Tr (pathGraph n) (τ i)) :
    spread (fun i => Tr T (σ i)) k ≤ spread (fun i => Tr (pathGraph n) (τ i)) k := by
  have hn : Fintype.card V = n := by rw [← Fintype.card_congr σ, Fintype.card_fin]
  obtain ⟨X, Y, hd, hX, hY, h1⟩ := spread_eq (Tr T) σ hk
  have h2 := sum_sub_sum_le hT (by rw [hn]; exact hk) hd hX hY
  rw [hn] at h2
  obtain ⟨X', Y', _, hX', hY', h3⟩ := path_attains hk
  have h4 := sub_le_spread (k := k) (fun i => Tr (pathGraph n) (τ i)) hτ
    (S := X'.map τ.symm.toEmbedding) (S' := Y'.map τ.symm.toEmbedding)
    (by rw [Finset.card_map]; exact hX') (by rw [Finset.card_map]; exact hY')
  rw [Finset.sum_map, Finset.sum_map] at h4
  simp only [Equiv.coe_toEmbedding, Equiv.apply_symm_apply] at h4
  rw [h1]
  unfold Tr at *
  linarith

theorem exists_sorting {n : ℕ} (hn : Fintype.card V = n) (a : V → ℤ) :
    ∃ σ : Fin n ≃ V, Monotone fun i => a (σ i) := by
  let e : Fin n ≃ V := (Fintype.equivFinOfCardEq hn).symm
  exact ⟨(Tuple.sort (a ∘ e)).trans e, Tuple.monotone_sort (a ∘ e)⟩

/-- **Conjecture 7.1**, inequality, in terms of transmissions: `∑_{u,v} |Tr(u) - Tr(v)|` is maximal for the path. -/
theorem sum_abs_Tr_le {T : SimpleGraph V} (hT : T.IsTree) {n : ℕ} (hn : Fintype.card V = n) :
    ∑ u, ∑ v, |Tr T u - Tr T v| ≤
      ∑ i, ∑ j, |Tr (pathGraph n) i - Tr (pathGraph n) j| := by
  obtain ⟨σ, hσ⟩ := exists_sorting hn (Tr T)
  obtain ⟨τ, hτ⟩ := exists_sorting (V := Fin n) (Fintype.card_fin n) (Tr (pathGraph n))
  have e1 : ∑ u, ∑ v, |Tr T u - Tr T v| = ∑ i, ∑ j, |Tr T (σ i) - Tr T (σ j)| := by
    rw [← Equiv.sum_comp σ]
    exact Finset.sum_congr rfl fun i _ => (Equiv.sum_comp σ fun v => |Tr T (σ i) - Tr T v|).symm
  have e2 : ∑ i, ∑ j, |Tr (pathGraph n) i - Tr (pathGraph n) j| =
      ∑ i, ∑ j, |Tr (pathGraph n) (τ i) - Tr (pathGraph n) (τ j)| := by
    rw [← Equiv.sum_comp τ]
    exact Finset.sum_congr rfl fun i _ =>
      (Equiv.sum_comp τ fun v => |Tr (pathGraph n) (τ i) - Tr (pathGraph n) v|).symm
  rw [e1, e2, sum_abs_eq_spread _ hσ, sum_abs_eq_spread _ hτ]
  have hD : ∀ k, 2 * k ≤ n → spread (fun i => Tr T (σ i)) k ≤ spread (fun i => Tr (pathGraph n) (τ i)) k :=
    fun k hk => conjecture_7_2 hT hk σ hσ τ hτ
  rcases Nat.eq_zero_or_pos (n / 2) with h0 | hpos
  · have hne : Nonempty V := hT.connected.nonempty
    have : 0 < n := by rw [← hn]; exact Fintype.card_pos
    have hn1 : n = 1 := by omega
    subst hn1; simp
  · obtain ⟨m, hm⟩ : ∃ m, n / 2 = m + 1 := ⟨n / 2 - 1, by omega⟩
    rw [hm, Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 : ∑ k ∈ Finset.range m, spread (fun i => Tr T (σ i)) (k + 1) ≤
        ∑ k ∈ Finset.range m, spread (fun i => Tr (pathGraph n) (τ i)) (k + 1) := by
      refine Finset.sum_le_sum fun k hk => hD (k + 1) ?_
      rw [Finset.mem_range] at hk; omega
    have h2 := hD (m + 1) (by omega)
    have h3 : (0 : ℤ) ≤ (n : ℤ) - 1 - 2 * ((m + 1 : ℕ) : ℤ) + 2 := by push_cast; omega
    nlinarith [mul_le_mul_of_nonneg_left h2 h3]

/-! ### Hitting times of the simple random walk -/

/-- `H u v` is the expected number of steps in which the simple random walk on `G`, started in `u`, reaches `v`:
`H v v = 0`, and `H u v` is one plus the average of `H w v` over the neighbours `w` of `u ≠ v`. -/
def IsHittingTime (G : SimpleGraph V) [DecidableRel G.Adj] (H : V → V → ℝ) : Prop :=
  (∀ v, H v v = 0) ∧
    ∀ u v, u ≠ v → H u v = 1 + (∑ w ∈ G.neighborFinset u, H w v) / G.degree u

/-- maximum principle -/
theorem max_principle {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {v : V} {g : V → ℝ}
    (h0 : g v = 0) (hg : ∀ u, u ≠ v → g u = (∑ w ∈ G.neighborFinset u, g w) / G.degree u) (u : V) : g u ≤ 0 := by
  classical
  have : Nonempty V := ⟨v⟩
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ g ⟨v, Finset.mem_univ v⟩
  -- among the maximisers one that is closest to `v`
  obtain ⟨b, hb, hbmin⟩ := Finset.exists_min_image (Finset.univ.filter fun x => g x = g a) (fun x => G.dist x v)
    ⟨a, by simp⟩
  rw [Finset.mem_filter] at hb
  have hbv : b = v := by
    by_contra hne
    obtain ⟨w, hadj, hd⟩ := exists_step hG hne
    have hdeg : 0 < G.degree b := (G.degree_pos_iff_exists_adj b).2 ⟨w, hadj⟩
    have h1 := hg b hne
    have h2 : ∑ x ∈ G.neighborFinset b, (g a - g x) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
      rw [hb.2, eq_div_iff (by positivity)] at h1
      linarith
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => sub_nonneg.2 (ha x (Finset.mem_univ x))).1 h2 w
      ((G.mem_neighborFinset b w).2 hadj)
    have h4 := hbmin w (Finset.mem_filter.2 ⟨Finset.mem_univ w, by linarith⟩)
    omega
  have h1 := ha u (Finset.mem_univ u)
  rw [← hb.2, hbv, h0] at h1
  exact h1

/-- sum of the distance changes over the neighbours of a vertex of a tree -/
theorem sum_dist_nbr {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (u v : V) :
    ∑ w ∈ T.neighborFinset u, ((T.dist w v : ℤ) - T.dist u v) =
      if u = v then (T.degree u : ℤ) else T.degree u - 2 := by
  split_ifs with h
  · subst h
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℤ))]
    · simp
    · intro w hw
      have : T.dist w u = 1 := dist_eq_one_iff_adj.2 ((T.mem_neighborFinset u w).1 hw).symm
      rw [this]; simp
  · obtain ⟨p, hp, hd⟩ := exists_step hT.connected h
    have hpm : p ∈ T.neighborFinset u := (T.mem_neighborFinset u p).2 hp
    rw [← Finset.add_sum_erase _ _ hpm, Finset.sum_congr rfl (g := fun _ => (1 : ℤ))]
    · have h1 := Finset.card_erase_add_one hpm
      rw [T.card_neighborFinset_eq_degree] at h1
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      omega
    · intro w hw
      rw [Finset.mem_erase, T.mem_neighborFinset] at hw
      have h2 := hT.dist_eq_dist_add_one_of_adj v hw.2
      rw [dist_comm (u := v), dist_comm (u := v)] at h2
      rcases h2 with h2 | h2
      · exact absurd (parent_unique hT (c := v) hw.2 hp (by omega) (by omega)) hw.1
      · omega

/-- The hitting times of a tree: `H u v = (n - 1) d(u, v) + Tr(v) - Tr(u)`. -/
theorem hitting_eq {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {H : V → V → ℝ}
    (hH : IsHittingTime T H) (u v : V) :
    H u v = ((Fintype.card V : ℝ) - 1) * T.dist u v + Tr T v - Tr T u := by
  set h0 : V → V → ℝ := fun u v => ((Fintype.card V : ℝ) - 1) * T.dist u v + Tr T v - Tr T u with hh0
  -- `h0` satisfies the equations
  have hsol : ∀ u v, u ≠ v → h0 u v = 1 + (∑ w ∈ T.neighborFinset u, h0 w v) / T.degree u := by
    intro u v huv
    have hdeg : 0 < T.degree u := by
      obtain ⟨w, hw, _⟩ := exists_step hT.connected huv
      exact (T.degree_pos_iff_exists_adj u).2 ⟨w, hw⟩
    have h1 : ∑ w ∈ T.neighborFinset u, ((T.dist w v : ℤ) - T.dist u v) = T.degree u - 2 := by
      rw [sum_dist_nbr hT, ite_eq_right huv]
    have h2 : ∑ w ∈ T.neighborFinset u, (Tr T w - Tr T u) =
        ((Fintype.card V : ℤ) - 1) * (T.degree u - 2) + T.degree u := by
      unfold Tr
      have : ∀ w ∈ T.neighborFinset u, (∑ x, (T.dist w x : ℤ) - ∑ x, (T.dist u x : ℤ)) =
          ∑ x, ((T.dist w x : ℤ) - T.dist u x) := fun w _ => (Finset.sum_sub_distrib _ _).symm
      rw [Finset.sum_congr rfl this, Finset.sum_comm, Finset.sum_congr rfl fun x _ => sum_dist_nbr hT u x,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ u), ite_eq_left rfl]
      rw [Finset.sum_congr rfl (g := fun _ => (T.degree u : ℤ) - 2)
        fun x hx => ite_eq_right (Finset.ne_of_mem_erase hx).symm]
      rw [Finset.sum_const, nsmul_eq_mul]
      have h3 := Finset.card_erase_add_one (Finset.mem_univ u)
      rw [Finset.card_univ] at h3
      have h4 : (((Finset.univ : Finset V).erase u).card : ℤ) = Fintype.card V - 1 := by omega
      rw [h4]; ring
    have h1' : ∑ w ∈ T.neighborFinset u, ((T.dist w v : ℝ) - T.dist u v) = T.degree u - 2 := by exact_mod_cast h1
    have h2' : ∑ w ∈ T.neighborFinset u, ((Tr T w : ℝ) - Tr T u) =
        ((Fintype.card V : ℝ) - 1) * (T.degree u - 2) + T.degree u := by exact_mod_cast h2
    have h3 : ∑ w ∈ T.neighborFinset u, (h0 w v - h0 u v) = -T.degree u := by
      have : ∀ w ∈ T.neighborFinset u, h0 w v - h0 u v =
          ((Fintype.card V : ℝ) - 1) * ((T.dist w v : ℝ) - T.dist u v) - ((Tr T w : ℝ) - Tr T u) := by
        intro w _; simp only [hh0]; ring
      rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.mul_sum, h1', h2']; ring
    rw [Finset.sum_sub_distrib, Finset.sum_const, T.card_neighborFinset_eq_degree, nsmul_eq_mul] at h3
    have hd : (0 : ℝ) < T.degree u := by exact_mod_cast hdeg
    field_simp
    linarith
  -- uniqueness
  have hvv : h0 v v = 0 := by simp [hh0]
  have huv : h0 u v = ((Fintype.card V : ℝ) - 1) * T.dist u v + Tr T v - Tr T u := rfl
  rw [← huv]
  clear_value h0
  have a1 := max_principle hT.connected (v := v) (g := fun x => H x v - h0 x v)
    (by simp only [hH.1 v, hvv, sub_zero]) (fun x hx => by
      have e := Finset.sum_sub_distrib (s := T.neighborFinset x) (fun w => H w v) (fun w => h0 w v)
      rw [e, hH.2 x v hx, hsol x v hx]; ring) u
  have a2 := max_principle hT.connected (v := v) (g := fun x => h0 x v - H x v)
    (by simp only [hH.1 v, hvv, sub_zero]) (fun x hx => by
      have e := Finset.sum_sub_distrib (s := T.neighborFinset x) (fun w => h0 w v) (fun w => H w v)
      rw [e, hH.2 x v hx, hsol x v hx]; ring) u
  linarith

theorem abs_hitting {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {H : V → V → ℝ}
    (hH : IsHittingTime T H) :
    ∑ u, ∑ v, |H u v - H v u| = 2 * ((∑ u, ∑ v, |Tr T u - Tr T v| : ℤ) : ℝ) := by
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [hitting_eq hT hH u v, hitting_eq hT hH v u, dist_comm (u := v) (v := u)]
  have : ((Fintype.card V : ℝ) - 1) * T.dist u v + Tr T v - Tr T u -
      (((Fintype.card V : ℝ) - 1) * T.dist u v + Tr T u - Tr T v) = (-2) * ((Tr T u : ℝ) - Tr T v) := by ring
  rw [this, abs_mul]; norm_num

theorem path_isTree {n : ℕ} (hn : n ≠ 0) : (pathGraph n).IsTree := isTree_pathGraph.2 hn

/-- **Conjecture 7.1** (inequality).  Let `H` and `P` be the hitting times of the simple random walk on a tree `T`
with `n` vertices and on the path with `n` vertices.  Then `∑_{u,v} |H u v - H v u| ≤ ∑_{i,j} |P i j - P j i|`:
among all trees with `n` vertices the hitting time asymmetry index is maximal for the path. -/
theorem conjecture_7_1 {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {n : ℕ}
    (hn : Fintype.card V = n) [DecidableRel (pathGraph n).Adj] {H : V → V → ℝ} (hH : IsHittingTime T H)
    {P : Fin n → Fin n → ℝ} (hP : IsHittingTime (pathGraph n) P) :
    ∑ u, ∑ v, |H u v - H v u| ≤ ∑ i, ∑ j, |P i j - P j i| := by
  have hne : Nonempty V := hT.connected.nonempty
  have hn0 : n ≠ 0 := by rw [← hn]; exact Fintype.card_ne_zero
  rw [abs_hitting hT hH, abs_hitting (path_isTree hn0) hP]
  have := sum_abs_Tr_le hT hn
  have h2 : ((∑ u, ∑ v, |Tr T u - Tr T v| : ℤ) : ℝ) ≤
      ((∑ i, ∑ j, |Tr (pathGraph n) i - Tr (pathGraph n) j| : ℤ) : ℝ) := by exact_mod_cast this
  linarith

#print axioms conjecture_7_2
#print axioms conjecture_7_1

end TreePath
