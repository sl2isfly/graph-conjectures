import GraphConjectures.TreePath.Induction

/-! # The path attains the value `pathVal` -/

open Finset SimpleGraph

namespace TreePath

theorem path_walk_bound {n : ℕ} {u v : Fin n} (w : (pathGraph n).Walk u v) :
    (v : ℕ) ≤ u + w.length ∧ (u : ℕ) ≤ v + w.length := by
  induction w with
  | nil => simp
  | cons h p ih =>
    rw [pathGraph_adj] at h
    simp only [Walk.length_cons]
    omega

theorem path_connected {n : ℕ} (hn : n ≠ 0) : (pathGraph n).Connected := connected_pathGraph.2 hn

theorem path_dist_le {n : ℕ} : ∀ (d : ℕ) (u v : Fin n), (u : ℕ) + d = v → (pathGraph n).dist u v ≤ d := by
  intro d
  induction d with
  | zero =>
    intro u v h
    have : u = v := Fin.ext (by omega)
    subst this; simp
  | succ d ih =>
    intro u v h
    have hv := v.2
    let w : Fin n := ⟨u + d, by omega⟩
    have h1 := ih u w rfl
    have h2 : (pathGraph n).dist w v = 1 := by
      rw [dist_eq_one_iff_adj, pathGraph_adj]; left; simp only [w]; omega
    have h3 : (pathGraph n).dist u v ≤ (pathGraph n).dist u w + (pathGraph n).dist w v :=
      (path_connected (by omega)).dist_triangle
    omega

theorem path_dist {n : ℕ} (u v : Fin n) : ((pathGraph n).dist u v : ℤ) = |(u : ℤ) - v| := by
  have hn : n ≠ 0 := by have := u.2; omega
  obtain ⟨p, hp⟩ := (path_connected hn).exists_walk_length_eq_dist u v
  have h1 := path_walk_bound p
  rcases le_total (u : ℕ) v with h | h
  · have h2 := path_dist_le (v - u) u v (by omega)
    rw [abs_of_nonpos (by omega)]; omega
  · have h2 := path_dist_le (u - v) v u (by omega)
    rw [dist_comm] at h2
    rw [abs_of_nonneg (by omega)]; omega

/-- transmission of the vertex `i` of the path with `n` vertices -/
def ptr (n i : ℕ) : ℤ := ∑ j ∈ Finset.range n, |(i : ℤ) - j|

theorem two_ptr (n i : ℕ) (h : i < n) :
    2 * ptr n i = i * (i + 1) + ((n : ℤ) - 1 - i) * (n - i) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = i + 1 + m := ⟨n - (i + 1), by omega⟩
  unfold ptr
  rw [Finset.sum_range_add]
  have h1 : ∀ i : ℕ, 2 * ∑ j ∈ Finset.range (i + 1), |(i : ℤ) - j| = i * (i + 1) := by
    intro i
    have e : ∑ j ∈ Finset.range (i + 1), |(i : ℤ) - j| = ∑ j ∈ Finset.range (i + 1), ((i : ℤ) - j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      exact abs_of_nonneg (by omega)
    rw [e, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have g := Finset.sum_range_id_mul_two (i + 1)
    have g' : (∑ j ∈ Finset.range (i + 1), (j : ℤ)) * 2 = (i + 1) * i := by
      have : ((∑ j ∈ Finset.range (i + 1), j : ℕ) : ℤ) * 2 = ((i + 1) * (i + 1 - 1) : ℕ) := by exact_mod_cast g
      rw [Nat.add_sub_cancel] at this
      push_cast at this; exact this
    push_cast; linarith
  have h2 : 2 * ∑ j ∈ Finset.range m, |(i : ℤ) - ((i + 1 + j : ℕ) : ℤ)| = m * (m + 1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih (by omega), abs_of_nonpos (by push_cast; omega)]
      push_cast; ring
  rw [mul_add, h1, h2]; push_cast; ring

theorem ptr_shift (n i : ℕ) (h : i < n) : ptr (n + 2) (i + 1) = ptr n i + (n + 1) := by
  have h1 := two_ptr (n + 2) (i + 1) (by omega)
  have h2 := two_ptr n i h
  push_cast at h1
  nlinarith

/-- the `k` outermost vertices -/
def Xs (n k : ℕ) : Finset ℕ := Finset.range ((k + 1) / 2) ∪ Finset.Ico (n - k / 2) n

/-- `k` consecutive vertices in the middle -/
def Ys (n k : ℕ) : Finset ℕ := Finset.Ico ((n - k + 1) / 2) ((n - k + 1) / 2 + k)

theorem Xs_card {n k : ℕ} (h : 2 * k ≤ n) : (Xs n k).card = k := by
  unfold Xs
  rw [Finset.card_union_of_disjoint, Finset.card_range, Nat.card_Ico]
  · omega
  · rw [Finset.disjoint_left]; intro a h1 h2
    rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega

theorem Ys_card (n k : ℕ) : (Ys n k).card = k := by unfold Ys; simp

theorem Xs_Ys_disjoint {n k : ℕ} (h : 2 * k ≤ n) : Disjoint (Xs n k) (Ys n k) := by
  rw [Finset.disjoint_left]; intro a h1 h2
  unfold Xs at h1; unfold Ys at h2
  rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at h1
  rw [Finset.mem_Ico] at h2
  omega

theorem Xs_lt {n k a : ℕ} (h : 2 * k ≤ n) (ha : a ∈ Xs n k) : a < n := by
  unfold Xs at ha
  rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at ha
  omega

theorem Ys_lt {n k a : ℕ} (h : 2 * k ≤ n) (ha : a ∈ Ys n k) : a < n := by
  unfold Ys at ha
  rw [Finset.mem_Ico] at ha
  omega

theorem sum_Xs {n k : ℕ} (h : 2 * k ≤ n) (g : ℕ → ℤ) :
    ∑ a ∈ Xs (n + 2) (k + 2), g a = g 0 + g (n + 1) + ∑ a ∈ Xs n k, g (a + 1) := by
  have e : Xs (n + 2) (k + 2) = insert 0 (insert (n + 1) ((Xs n k).image (· + 1))) := by
    ext a
    simp only [Xs, Finset.mem_union, Finset.mem_range, Finset.mem_Ico, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro ha
      rcases Nat.eq_zero_or_pos a with h0 | h0
      · exact Or.inl h0
      · right
        by_cases h1 : a = n + 1
        · exact Or.inl h1
        · right; exact ⟨a - 1, by omega, by omega⟩
    · rintro (h1 | h1 | ⟨b, hb, rfl⟩) <;> omega
  rw [e, Finset.sum_insert, Finset.sum_insert, Finset.sum_image]
  · ring
  · intro a _ b _ hab; exact Nat.succ_injective hab
  · intro hmem
    rw [Finset.mem_image] at hmem
    obtain ⟨b, hb, hb'⟩ := hmem
    have := Xs_lt h hb; omega
  · intro hmem
    rw [Finset.mem_insert, Finset.mem_image] at hmem
    rcases hmem with h1 | ⟨b, _, hb'⟩ <;> omega

theorem sum_Ys {n k : ℕ} (h : 2 * k ≤ n) (g : ℕ → ℤ) :
    ∑ a ∈ Ys (n + 2) (k + 2), g a =
      g ((n - k + 1) / 2) + g ((n - k + 1) / 2 + k + 1) + ∑ a ∈ Ys n k, g (a + 1) := by
  have e : Ys (n + 2) (k + 2) =
      insert ((n - k + 1) / 2) (insert ((n - k + 1) / 2 + k + 1) ((Ys n k).image (· + 1))) := by
    ext a
    simp only [Ys, Finset.mem_Ico, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro ha
      by_cases h0 : a = (n - k + 1) / 2
      · exact Or.inl h0
      · right
        by_cases h1 : a = (n - k + 1) / 2 + k + 1
        · exact Or.inl h1
        · right; exact ⟨a - 1, by omega, by omega⟩
    · rintro (h1 | h1 | ⟨b, hb, rfl⟩) <;> omega
  rw [e, Finset.sum_insert, Finset.sum_insert, Finset.sum_image]
  · ring
  · intro a _ b _ hab; exact Nat.succ_injective hab
  · intro hmem
    rw [Finset.mem_image] at hmem
    obtain ⟨b, hb, hb'⟩ := hmem
    unfold Ys at hb; rw [Finset.mem_Ico] at hb; omega
  · intro hmem
    rw [Finset.mem_insert, Finset.mem_image] at hmem
    rcases hmem with h1 | ⟨b, hb, hb'⟩
    · omega
    · unfold Ys at hb; rw [Finset.mem_Ico] at hb; omega

theorem step_path {n k : ℕ} (h : 2 * k ≤ n) :
    ptr (n + 2) 0 + ptr (n + 2) (n + 1) - ptr (n + 2) ((n - k + 1) / 2) - ptr (n + 2) ((n - k + 1) / 2 + k + 1) =
      stepVal ((n + 2 : ℕ) : ℤ) (n - k) := by
  have h1 := two_ptr (n + 2) 0 (by omega)
  have h2 := two_ptr (n + 2) (n + 1) (by omega)
  have h5 := two_stepVal ((n + 2 : ℕ) : ℤ) (n - k)
  obtain ⟨a, ha⟩ : ∃ a, a = (n - k + 1) / 2 := ⟨_, rfl⟩
  rw [← ha]
  have h3 := two_ptr (n + 2) a (by omega)
  have h4 := two_ptr (n + 2) (a + k + 1) (by omega)
  rcases (by omega : n = k + 2 * a ∨ n + 1 = k + 2 * a) with hn | hn
  · have hz : (n : ℤ) = k + 2 * a := by exact_mod_cast hn
    have e3 : ((n : ℤ) - k) % 2 = 0 := by omega
    rw [e3] at h5
    push_cast at *
    rw [hz] at *
    nlinarith
  · have hz : (n : ℤ) = k + 2 * a - 1 := by
      have : (n : ℤ) + 1 = k + 2 * a := by exact_mod_cast hn
      linarith
    have e3 : ((n : ℤ) - k) % 2 = 1 := by omega
    rw [e3] at h5
    push_cast at *
    rw [hz] at *
    nlinarith

theorem path_value : ∀ (k n : ℕ), 2 * k ≤ n →
    ∑ a ∈ Xs n k, ptr n a - ∑ a ∈ Ys n k, ptr n a = pathVal n k
  | 0, n, _ => by simp [Xs, Ys, pathVal]
  | 1, n, h => by
    have e1 : Xs n 1 = {0} := by
      ext a; simp only [Xs, Finset.mem_union, Finset.mem_range, Finset.mem_Ico, Finset.mem_singleton]; omega
    have e2 : Ys n 1 = {n / 2} := by
      ext a; simp only [Ys, Finset.mem_Ico, Finset.mem_singleton]; omega
    rw [e1, e2, Finset.sum_singleton, Finset.sum_singleton]
    simp only [pathVal]
    have h1 := two_ptr n 0 (by omega)
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      have g1 : (2 * (j + 1)) / 2 = j + 1 := by omega
      have h2 := two_ptr (2 * (j + 1)) (j + 1) (by omega)
      have g2 : (2 * (j + 1) - 1) ^ 2 / 4 = j ^ 2 + j := by
        have : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
        rw [this]
        have : (2 * j + 1) ^ 2 = 4 * (j ^ 2 + j) + 1 := by ring
        omega
      rw [g1, g2]; push_cast at *; nlinarith
    · have g1 : (2 * m + 1) / 2 = m := by omega
      have h2 := two_ptr (2 * m + 1) m (by omega)
      have g2 : (2 * m + 1 - 1) ^ 2 / 4 = m ^ 2 := by
        have : 2 * m + 1 - 1 = 2 * m := by omega
        rw [this]
        have : (2 * m) ^ 2 = 4 * m ^ 2 := by ring
        omega
      rw [g1, g2]; push_cast at *; nlinarith
  | k + 2, n, h => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hk : 2 * k ≤ m := by omega
    have ih := path_value k m hk
    rw [sum_Xs hk, sum_Ys hk]
    have h1 : ∑ a ∈ Xs m k, ptr (m + 2) (a + 1) = ∑ a ∈ Xs m k, ptr m a + k * (m + 1) := by
      rw [Finset.sum_congr rfl fun a ha => ptr_shift m a (Xs_lt hk ha), Finset.sum_add_distrib,
        Finset.sum_const, Xs_card hk, nsmul_eq_mul]
    have h2 : ∑ a ∈ Ys m k, ptr (m + 2) (a + 1) = ∑ a ∈ Ys m k, ptr m a + k * (m + 1) := by
      rw [Finset.sum_congr rfl fun a ha => ptr_shift m a (Ys_lt hk ha), Finset.sum_add_distrib,
        Finset.sum_const, Ys_card, nsmul_eq_mul]
    have h3 := step_path hk
    have h4 : pathVal (m + 2) (k + 2) = stepVal ((m + 2 : ℕ) : ℤ) (m - k) + pathVal m k := by
      simp only [pathVal, Nat.add_sub_cancel]
      congr 2; push_cast; ring
    rw [h1, h2, h4]; linarith

/-- transfer from `ℕ` to `Fin n` -/
theorem sum_fin {n : ℕ} (S : Finset ℕ) (hS : ∀ a ∈ S, a < n) :
    ∑ x ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) ∈ S), ∑ w, ((pathGraph n).dist x w : ℤ) =
      ∑ a ∈ S, ptr n a := by
  have h1 : ∀ x : Fin n, ∑ w, ((pathGraph n).dist x w : ℤ) = ptr n x := by
    intro x
    unfold ptr
    rw [← Fin.sum_univ_eq_sum_range (fun j => |((x : ℕ) : ℤ) - j|) n]
    exact Finset.sum_congr rfl fun w _ => path_dist x w
  rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_filter,
    Fin.sum_univ_eq_sum_range (fun a => if a ∈ S then ptr n a else 0) n, ← Finset.sum_filter]
  congr 1
  ext a
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨hS a h, h⟩⟩

theorem card_fin {n : ℕ} (S : Finset ℕ) (hS : ∀ a ∈ S, a < n) :
    (Finset.univ.filter (fun i : Fin n => (i : ℕ) ∈ S)).card = S.card := by
  rw [← Finset.card_image_of_injective _ Fin.val_injective]
  congr 1
  ext a
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hx
  · intro h; exact ⟨⟨a, hS a h⟩, h, rfl⟩

/-- The path attains the bound. -/
theorem path_attains {n k : ℕ} (h : 2 * k ≤ n) :
    ∃ X Y : Finset (Fin n), Disjoint X Y ∧ X.card = k ∧ Y.card = k ∧
      ∑ x ∈ X, ∑ w, ((pathGraph n).dist x w : ℤ) - ∑ y ∈ Y, ∑ w, ((pathGraph n).dist y w : ℤ) = pathVal n k := by
  refine ⟨Finset.univ.filter fun i => (i : ℕ) ∈ Xs n k, Finset.univ.filter fun i => (i : ℕ) ∈ Ys n k, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro a h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact Finset.disjoint_left.1 (Xs_Ys_disjoint h) h1.2 h2.2
  · rw [card_fin _ fun a ha => Xs_lt h ha, Xs_card h]
  · rw [card_fin _ fun a ha => Ys_lt h ha, Ys_card]
  · rw [sum_fin _ fun a ha => Xs_lt h ha, sum_fin _ fun a ha => Ys_lt h ha, path_value k n h]

end TreePath
