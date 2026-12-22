import GraphConjectures.TreePath.PathGraph

/-! # Sorted sequences: from sets to the numbers `t₁ ≤ t₂ ≤ … ≤ tₙ` -/

open Finset

namespace TreePath

/-- `∑_{i<k} (t_{n-1-i} - t_i)`: the sum of the `k` largest minus the sum of the `k` smallest members of the
increasing sequence `t`. -/
def spread {n : ℕ} (t : Fin n → ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), (t i.rev - t i)

theorem card_filter_lt {n k : ℕ} (h : k ≤ n) :
    (Finset.univ.filter fun i : Fin n => (i : ℕ) < k).card = k := by
  have := card_fin (n := n) (Finset.range k) (fun a ha => by rw [Finset.mem_range] at ha; omega)
  simpa using this

/-- the sum over the first `k` terms is minimal among all sums of `k` terms -/
theorem first_min {n k : ℕ} (t : Fin n → ℤ) (ht : Monotone t) {S : Finset (Fin n)} (hS : S.card = k) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), t i ≤ ∑ i ∈ S, t i := by
  classical
  have hkn : k ≤ n := by rw [← hS]; exact (Finset.card_le_univ S).trans (by simp)
  set A : Finset (Fin n) := Finset.univ.filter fun i : Fin n => (i : ℕ) < k with hA
  have hAk : A.card = k := card_filter_lt hkn
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · subst h0
    rw [Finset.card_eq_zero] at hS hAk
    rw [hS, hAk]
  have e1 : ∑ i ∈ A, t i = ∑ i ∈ A \ S, t i + ∑ i ∈ A ∩ S, t i := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A S), Finset.sdiff_union_inter]
  have e2 : ∑ i ∈ S, t i = ∑ i ∈ S \ A, t i + ∑ i ∈ A ∩ S, t i := by
    rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter S A), Finset.sdiff_union_inter]
  have e3 : (A \ S).card = (S \ A).card := by
    have h1 := Finset.card_sdiff_add_card_inter A S
    have h2 := Finset.card_sdiff_add_card_inter S A
    rw [Finset.inter_comm] at h2; omega
  let p : Fin n := ⟨k - 1, by omega⟩
  have h1 : ∑ i ∈ A \ S, t i ≤ (A \ S).card * t p := by
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun i hi => ht ?_
    have : (i : ℕ) < k := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hi).1).2
    rw [Fin.le_def]; simp only [p]; omega
  have h2 : (S \ A).card * t p ≤ ∑ i ∈ S \ A, t i := by
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun i hi => ht ?_
    have : ¬ (i : ℕ) < k := fun h => (Finset.mem_sdiff.1 hi).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    rw [Fin.le_def]; simp only [p]; omega
  rw [e3] at h1
  rw [e1, e2]; linarith

/-- the sum over the last `k` terms is maximal among all sums of `k` terms -/
theorem last_max {n k : ℕ} (t : Fin n → ℤ) (ht : Monotone t) {S : Finset (Fin n)} (hS : S.card = k) :
    ∑ i ∈ S, t i ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), t i.rev := by
  have h := first_min (k := k) (fun i => -t i.rev)
    (fun i j hij => neg_le_neg (ht (Fin.rev_le_rev.2 hij))) (S := S.map Fin.revPerm.toEmbedding)
    (by rw [Finset.card_map]; exact hS)
  rw [Finset.sum_map] at h
  simp only [Equiv.coe_toEmbedding, Fin.revPerm_apply, Fin.rev_rev, Finset.sum_neg_distrib] at h
  linarith

theorem sub_le_spread {n k : ℕ} (t : Fin n → ℤ) (ht : Monotone t) {S S' : Finset (Fin n)}
    (hS : S.card = k) (hS' : S'.card = k) : ∑ i ∈ S, t i - ∑ i ∈ S', t i ≤ spread t k := by
  unfold spread
  rw [Finset.sum_sub_distrib]
  have h1 := last_max t ht hS
  have h2 := first_min t ht hS'
  linarith

/-- For a monotone enumeration `σ` of the values of `a`, `spread` is a difference of sums over disjoint sets. -/
theorem spread_eq {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ} (a : V → ℤ) (σ : Fin n ≃ V) (h : 2 * k ≤ n) :
    ∃ X Y : Finset V, Disjoint X Y ∧ X.card = k ∧ Y.card = k ∧
      spread (fun i => a (σ i)) k = ∑ x ∈ X, a x - ∑ y ∈ Y, a y := by
  set A : Finset (Fin n) := Finset.univ.filter fun i : Fin n => (i : ℕ) < k with hA
  have hAk : A.card = k := card_filter_lt (by omega)
  refine ⟨A.map (Fin.revPerm.trans σ).toEmbedding, A.map σ.toEmbedding, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro v h1 h2
    rw [Finset.mem_map] at h1 h2
    obtain ⟨i, hi, hiv⟩ := h1
    obtain ⟨j, hj, hjv⟩ := h2
    rw [← hjv] at hiv
    have e : i.rev = j := σ.injective hiv
    rw [hA, Finset.mem_filter] at hi hj
    have := congrArg Fin.val e
    rw [Fin.val_rev] at this
    omega
  · rw [Finset.card_map, hAk]
  · rw [Finset.card_map, hAk]
  · unfold spread
    rw [Finset.sum_sub_distrib, Finset.sum_map, Finset.sum_map]
    rfl

/-- The sum of all differences of an increasing sequence is a combination of the numbers `spread t k` with
non-negative coefficients. -/
theorem sum_abs_eq {n : ℕ} (t : Fin n → ℤ) (ht : Monotone t) :
    ∑ i, ∑ j, |t i - t j| = 2 * ∑ i : Fin n, (2 * (i : ℤ) + 1 - n) * t i := by
  let s : Fin n → Fin n → ℤ := fun i j => if j < i then 1 else if i < j then -1 else 0
  have h1 : ∀ i j, |t i - t j| = (t i - t j) * s i j := by
    intro i j
    simp only [s]
    rcases lt_trichotomy i j with h | h | h
    · rw [ite_eq_right (not_lt.2 h.le), ite_eq_left h, abs_of_nonpos (by linarith [ht h.le])]; ring
    · subst h; simp
    · rw [ite_eq_left h, abs_of_nonneg (by linarith [ht h.le])]; ring
  have h2 : ∀ i j, s j i = - s i j := by
    intro i j
    simp only [s]
    rcases lt_trichotomy i j with h | h | h
    · have h' := not_lt.2 h.le
      simp [h, h']
    · subst h; simp
    · have h' := not_lt.2 h.le
      simp [h, h']
  have h3 : ∀ i, ∑ j, s i j = 2 * (i : ℤ) + 1 - n := by
    intro i
    have : ∀ j, s i j = (if j < i then (1 : ℤ) else 0) - if i < j then (1 : ℤ) else 0 := by
      intro j; simp only [s]
      rcases lt_trichotomy i j with h | h | h
      · rw [ite_eq_right (not_lt.2 h.le), ite_eq_left h, ite_eq_right (not_lt.2 h.le), ite_eq_left h]; ring
      · subst h; simp
      · rw [ite_eq_left h, ite_eq_left h, ite_eq_right (not_lt.2 h.le)]; ring
    rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
    have c1 : (Finset.univ.filter fun j => j < i).card = i := by
      have : (Finset.univ.filter fun j => j < i) = Finset.Iio i := by ext; simp
      rw [this, Fin.card_Iio]
    have c2 : (Finset.univ.filter fun j => i < j).card = n - 1 - i := by
      have : (Finset.univ.filter fun j => i < j) = Finset.Ioi i := by ext; simp
      rw [this, Fin.card_Ioi]
    rw [c1, c2]
    have := i.2
    push_cast [Nat.cast_sub (by omega : (i : ℕ) ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n)]; ring
  calc ∑ i, ∑ j, |t i - t j| = ∑ i, ∑ j, (t i * s i j - t j * s i j) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [h1]; ring
    _ = ∑ i, ∑ j, t i * s i j - ∑ i, ∑ j, t j * s i j := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_sub_distrib _ _
    _ = ∑ i, ∑ j, t i * s i j + ∑ i, ∑ j, t i * s i j := by
        have : ∑ i, ∑ j, t j * s i j = - ∑ i, ∑ j, t i * s i j := by
          rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ => by rw [h2]; ring
        rw [this]; ring
    _ = 2 * ∑ i : Fin n, (2 * (i : ℤ) + 1 - n) * t i := by
        rw [← two_mul]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum, h3]; ring

/-- the `i`-th difference `t_{n-1-i} - t_i`, extended by zero -/
def gap {n : ℕ} (t : Fin n → ℤ) (i : ℕ) : ℤ :=
  if h : i < n then t (Fin.rev ⟨i, h⟩) - t ⟨i, h⟩ else 0

theorem spread_eq_sum_gap {n : ℕ} (t : Fin n → ℤ) {k : ℕ} (hk : k ≤ n) :
    spread t k = ∑ i ∈ Finset.range k, gap t i := by
  unfold spread
  rw [Finset.sum_filter]
  have h1 : ∀ i : Fin n, (if (i : ℕ) < k then t i.rev - t i else 0) =
      (fun a : ℕ => if a < k then gap t a else 0) i := by
    intro i
    simp only [gap, i.2, dite_eq_left]
  rw [Finset.sum_congr rfl fun i _ => h1 i, Fin.sum_univ_eq_sum_range (fun a => if a < k then gap t a else 0) n,
    ← Finset.sum_filter]
  congr 1
  ext a; rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]; omega

theorem abel (N : ℤ) (g : ℕ → ℤ) (m : ℕ) :
    ∑ i ∈ Finset.range m, (N - 2 * i) * g i =
      (N - 2 * m) * ∑ i ∈ Finset.range m, g i + 2 * ∑ k ∈ Finset.range m, ∑ i ∈ Finset.range (k + 1), g i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun k => ∑ i ∈ Finset.range (k + 1), g i) m,
      Finset.sum_range_succ g m]
    push_cast; ring

theorem sum_weights {n : ℕ} (t : Fin n → ℤ) :
    ∑ i : Fin n, (2 * (i : ℤ) + 1 - n) * t i =
      ∑ i ∈ Finset.range (n / 2), ((n : ℤ) - 1 - 2 * i) * gap t i := by
  -- twice the left side, symmetrised
  have h1 : 2 * ∑ i : Fin n, (2 * (i : ℤ) + 1 - n) * t i =
      ∑ i : Fin n, ((n : ℤ) - 1 - 2 * i) * (t i.rev - t i) := by
    have e : ∑ i : Fin n, (2 * (i : ℤ) + 1 - n) * t i = ∑ i : Fin n, ((n : ℤ) - 1 - 2 * i) * t i.rev := by
      rw [← Equiv.sum_comp Fin.revPerm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.revPerm_apply, Fin.val_rev]
      have := i.2
      push_cast [Nat.cast_sub (by omega : (i : ℕ) + 1 ≤ n)]; ring
    rw [two_mul]; nth_rewrite 2 [e]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ i : Fin n, ((n : ℤ) - 1 - 2 * i) * (t i.rev - t i) =
      ∑ i ∈ Finset.range n, ((n : ℤ) - 1 - 2 * i) * gap t i := by
    rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => ((n : ℤ) - 1 - 2 * i) * gap t i) n]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [gap, i.2, dite_eq_left]
  -- the two halves of the last sum are equal
  have h3 : ∑ i ∈ Finset.range n, ((n : ℤ) - 1 - 2 * i) * gap t i =
      2 * ∑ i ∈ Finset.range (n / 2), ((n : ℤ) - 1 - 2 * i) * gap t i := by
    have hsym : ∀ i < n, ((n : ℤ) - 1 - 2 * i) * gap t i =
        ((n : ℤ) - 1 - 2 * ((n - 1 - i : ℕ) : ℤ)) * gap t (n - 1 - i) := by
      intro i hi
      have hi' : n - 1 - i < n := by omega
      simp only [gap, hi, hi', dite_eq_left]
      have a1 : Fin.rev (⟨n - 1 - i, hi'⟩ : Fin n) = ⟨i, hi⟩ := by
        apply Fin.ext; rw [Fin.val_rev]; simp only; omega
      have a2 : Fin.rev (⟨i, hi⟩ : Fin n) = ⟨n - 1 - i, hi'⟩ := by
        apply Fin.ext; rw [Fin.val_rev]; simp only; omega
      rw [a1, a2]
      push_cast [Nat.cast_sub (by omega : i ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n)]; ring
    have hsplit : ∑ i ∈ Finset.range n, ((n : ℤ) - 1 - 2 * i) * gap t i =
        ∑ i ∈ Finset.range (n / 2), ((n : ℤ) - 1 - 2 * i) * gap t i +
        ∑ i ∈ Finset.Ico (n / 2) n, ((n : ℤ) - 1 - 2 * i) * gap t i :=
      (Finset.sum_range_add_sum_Ico _ (by omega)).symm
    have hrefl : ∑ i ∈ Finset.Ico (n / 2) n, ((n : ℤ) - 1 - 2 * i) * gap t i =
        ∑ i ∈ Finset.range (n - n / 2), ((n : ℤ) - 1 - 2 * i) * gap t i := by
      refine Finset.sum_nbij' (fun i => n - 1 - i) (fun i => n - 1 - i) ?_ ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; omega
      · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Ico]; omega
      · intro i hi; rw [Finset.mem_Ico] at hi; omega
      · intro i hi; rw [Finset.mem_range] at hi; omega
      · intro i hi; rw [Finset.mem_Ico] at hi; exact hsym i hi.2
    rcases Nat.even_or_odd' n with ⟨m, hm | hm⟩
    · have : n - n / 2 = n / 2 := by omega
      rw [hsplit, hrefl, this]; ring
    · have : n - n / 2 = n / 2 + 1 := by omega
      rw [hsplit, hrefl, this, Finset.sum_range_succ]
      have h0 : ((n : ℤ) - 1 - 2 * ((n / 2 : ℕ) : ℤ)) = 0 := by omega
      rw [h0]; ring
  linarith

/-- The sum of all absolute differences in terms of the numbers `spread t k`, `k ≤ n/2`. -/
theorem sum_abs_eq_spread {n : ℕ} (t : Fin n → ℤ) (ht : Monotone t) :
    ∑ i, ∑ j, |t i - t j| =
      2 * (((n : ℤ) - 1 - 2 * (n / 2 : ℕ)) * spread t (n / 2) +
        2 * ∑ k ∈ Finset.range (n / 2), spread t (k + 1)) := by
  rw [sum_abs_eq t ht, sum_weights, abel, spread_eq_sum_gap t (by omega)]
  congr 3
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [spread_eq_sum_gap t (by omega)]

end TreePath
