import GraphConjectures.TreePath.Branch

/-! # The extremal value `D_k(P_n)` and some arithmetic -/

namespace TreePath

/-- The contribution of the two outermost and the two innermost pairs on the path: `n s - (s² + 2 s + ε)/2`,
where `s = n - k` and `ε` is the parity of `s`. -/
def stepVal (n s : ℤ) : ℤ := (2 * n * s - s ^ 2 - 2 * s - s % 2) / 2

theorem two_stepVal (n s : ℤ) : 2 * stepVal n s = 2 * n * s - s ^ 2 - 2 * s - s % 2 := by
  unfold stepVal
  have h : (2 * n * s - s ^ 2 - 2 * s - s % 2) % 2 = 0 := by
    rcases Int.emod_two_eq_zero_or_one s with h | h
    · obtain ⟨t, ht⟩ : ∃ t, s = 2 * t := ⟨s / 2, by omega⟩
      rw [h, ht]
      have : 2 * n * (2 * t) - (2 * t) ^ 2 - 2 * (2 * t) - 0 = 2 * (2 * n * t - 2 * t ^ 2 - 2 * t) := by ring
      rw [this]; exact Int.mul_emod_right 2 _
    · obtain ⟨t, ht⟩ : ∃ t, s = 2 * t + 1 := ⟨s / 2, by omega⟩
      rw [h, ht]
      have : 2 * n * (2 * t + 1) - (2 * t + 1) ^ 2 - 2 * (2 * t + 1) - 1 =
          2 * (n * (2 * t + 1) - 2 * t ^ 2 - 4 * t - 2) := by ring
      rw [this]; exact Int.mul_emod_right 2 _
  omega

/-- `D_k(P_n)`, the sum of the `k` largest minus the sum of the `k` smallest transmissions of the path with
`n` vertices (see `PathGraph.lean`), given by a recursion. -/
def pathVal : ℕ → ℕ → ℤ
  | _, 0 => 0
  | n, 1 => ((n - 1) ^ 2 / 4 : ℕ)
  | n, k + 2 => stepVal n (n - (k + 2)) + pathVal (n - 2) k

theorem brA_diff (N : ℤ) (a : ℕ) : ∀ S, a ≤ S →
    brA N S (a + 1) = brA N S a + ((N * S - S ^ 2 - S) - (N * a - a ^ 2 - a)) := by
  refine Nat.le_induction ?_ ?_
  · have : brA N a (a + 1) = brA N a a := by
      unfold brA
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [min_eq_left (by push_cast; omega), min_eq_left (by omega)]
    rw [this]; ring
  · intro S hS ih
    have e : ∀ b, brA N (S + 1) b = brA N S b + min ((S : ℤ) + 1) b * (N - 2 * (S + 1)) := by
      intro b; unfold brA; rw [Finset.sum_range_succ]
    rw [e, e, ih, min_eq_right (by push_cast; omega), min_eq_right (by omega)]
    push_cast; ring

theorem brA_mono {n S : ℕ} (a : ℕ) (hS : S ≤ n / 2) : brA n S a ≤ brA n (n / 2) a := by
  unfold brA
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hS) fun i hi _ => ?_
  rw [Finset.mem_range] at hi
  refine mul_nonneg (le_min (by positivity) (by positivity)) ?_
  omega

theorem brA_le_pathVal : ∀ (k n : ℕ), 2 * k ≤ n → brA n (n / 2) k ≤ pathVal n k
  | 0, n, _ => by rw [brA_zero]; simp [pathVal]
  | 1, n, h => by
    rw [show (1 : ℕ) = 0 + 1 by rfl, brA_diff _ _ _ (Nat.zero_le _), brA_zero]
    simp only [pathVal, zero_add]
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      have e1 : (2 * (j + 1)) / 2 = j + 1 := by omega
      have e2 : (2 * (j + 1) - 1) ^ 2 / 4 = j ^ 2 + j := by
        have : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
        rw [this]
        have : (2 * j + 1) ^ 2 = 4 * (j ^ 2 + j) + 1 := by ring
        omega
      rw [e1, e2]; push_cast; nlinarith
    · have e1 : (2 * m + 1) / 2 = m := by omega
      have e2 : (2 * m + 1 - 1) ^ 2 / 4 = m ^ 2 := by
        have : 2 * m + 1 - 1 = 2 * m := by omega
        rw [this]
        have : (2 * m) ^ 2 = 4 * m ^ 2 := by ring
        omega
      rw [e1, e2]; push_cast; nlinarith
  | k + 2, n, h => by
    have ih := brA_le_pathVal k (n - 2) (by omega)
    obtain ⟨m', hm'⟩ : ∃ m', n / 2 = m' + 1 := ⟨n / 2 - 1, by omega⟩
    have hm2 : (n - 2) / 2 = m' := by omega
    have hcast : ((n - 2 : ℕ) : ℤ) = n - 2 := by omega
    rw [hm2, hcast] at ih
    rw [hm', brA_succ, brA_diff _ _ _ (by omega : k ≤ m')]
    simp only [pathVal]
    have hs := two_stepVal n (n - (k + 2))
    have hk : (k : ℤ) + 1 ≤ m' := by omega
    have hk0 : (0 : ℤ) ≤ k := by positivity
    have hε : ((n : ℤ) - (k + 2)) % 2 ≤ 1 := by omega
    suffices hh : 2 * (((n : ℤ) - 2) * m' - m' ^ 2 - m' - (((n : ℤ) - 2) * k - k ^ 2 - k) +
        ((n : ℤ) * (m' + 1 : ℕ) - ((m' + 1 : ℕ) : ℤ) ^ 2 - (m' + 1 : ℕ))) ≤ 2 * stepVal n (n - (k + 2)) by
      linarith
    rw [hs]
    set ε : ℤ := ((n : ℤ) - (k + 2)) % 2
    rcases (by omega : (n : ℤ) = 2 * (m' + 1) ∨ (n : ℤ) = 2 * (m' + 1) + 1) with hn | hn
    · rw [hn]; push_cast; nlinarith
    · rw [hn]; push_cast; nlinarith

/-- The arithmetic of the induction step (case in which `Y` contains two vertices of the path `Π`). -/
theorem arith_A {n k s i i' q z κ η m SQ TY E : ℤ} (hs : s = n - k) (hn : n = k + i + i' + q + z)
    (hq : 0 ≤ q) (hz : 0 ≤ z) (hκ : 0 ≤ κ) (hη : 0 ≤ η)
    (hk : κ + 1 + q ≤ k) (h0 : q = 0 → κ = 0 ∧ η = 0) (h1 : 1 ≤ q → 1 ≤ κ)
    (hSQ : 2 * SQ ≤ 2 * q * η + 2 * q * z + 2 * q * κ - κ ^ 2 + κ)
    (hTY : η ^ 2 + η + 2 * (m - η) ≤ 2 * TY) (hm : η ≤ m)
    (hE : E ≤ n * (i + i') - i ^ 2 - i - i' ^ 2 - i') :
    2 * E + 4 * SQ - 4 * TY + 4 * (m - η) + 2 * (k - κ - 1 - q) * (q + z) ≤
      2 * n * s - s ^ 2 - 2 * s - s % 2 := by
  have hε1 : s % 2 ≤ 1 := by omega
  obtain ⟨t, ht⟩ : ∃ t, k = κ + 1 + q + t := ⟨k - (κ + 1 + q), by ring⟩
  have ht0 : 0 ≤ t := by linarith
  have hs' : s = i + i' + q + z := by rw [hs, hn]; ring
  -- the difference of the two sides
  have key : 0 ≤ 2 * (η - q) ^ 2 + (q - κ) ^ 2 + κ ^ 2 - 2 * κ + 2 * η + 2 * κ * z + z ^ 2 +
      (i - i') ^ 2 - s % 2 := by
    have p2 : 0 ≤ 2 * κ * z := by positivity
    rcases hq.eq_or_lt with hq0 | hq1
    · obtain ⟨a, b⟩ := h0 hq0.symm
      subst a; subst b; subst hq0
      rcases hz.eq_or_lt with hz0 | hz1
      · subst hz0
        have : s % 2 ≤ (i - i') ^ 2 := by
          by_cases hii : i = i'
          · have : s % 2 = 0 := by omega
            rw [this]; positivity
          · have : 1 ≤ (i - i') ^ 2 := by
              have : 0 < (i - i') ^ 2 := by
                have : i - i' ≠ 0 := sub_ne_zero.2 hii
                positivity
              omega
            linarith
        nlinarith
      · nlinarith [sq_nonneg (i - i')]
    · have hκ1 := h1 (by omega)
      have h3 : 2 ≤ 2 * (η - q) ^ 2 + 2 * η := by
        rcases hη.eq_or_lt with hη0 | hη1
        · rw [← hη0]; nlinarith
        · nlinarith [sq_nonneg (η - q)]
      nlinarith [sq_nonneg (q - κ), sq_nonneg (κ - 1), sq_nonneg (i - i'), sq_nonneg z]
  have hns : n = k + s := by rw [hs]; ring
  have e : 2 * n * s - s ^ 2 - 2 * s - s % 2 -
      (2 * (n * (i + i') - i ^ 2 - i - i' ^ 2 - i') + 2 * (2 * q * η + 2 * q * z + 2 * q * κ - κ ^ 2 + κ) -
        2 * (η ^ 2 + η + 2 * (m - η)) + 4 * (m - η)) =
      2 * (η - q) ^ 2 + (q - κ) ^ 2 + κ ^ 2 - 2 * κ + 2 * η + 2 * κ * z + z ^ 2 +
      2 * t * (q + z) + (i - i') ^ 2 - s % 2 := by
    rw [hns, ht, hs']; ring
  have ht' : k - κ - 1 - q = t := by rw [ht]; ring
  rw [ht']
  linarith

/-- The arithmetic of the induction step when `Y` meets `Π` only in the root. -/
theorem arith_B {n k s i i' q z κ η m SQ TY E F : ℤ} (hs : s = n - k) (hn : n = k + i + i' + q + z)
    (hq : 0 ≤ q) (hz : 0 ≤ z) (hκ : 0 ≤ κ) (hη : 0 ≤ η)
    (hk : κ + 1 + q ≤ k) (h0 : q = 0 → κ = 0 ∧ η = 0) (h1 : 1 ≤ q → 1 ≤ κ)
    (hSQ : 2 * SQ ≤ 2 * q * η + 2 * q * z + 2 * q * κ - κ ^ 2 + κ)
    (hTY : η ^ 2 + η + 2 * (m - η) ≤ 2 * TY) (hm : η ≤ m) (hmk : m = k - 1) (hk2 : 2 ≤ k)
    (hE : E ≤ n * (i + i') - i ^ 2 - i - i' ^ 2 - i') :
    2 * (E - F) + 4 * SQ - 4 * (TY - 1) + 2 * F + 2 * (k - κ - 1 - q) * (q + z) ≤
      2 * n * s - s ^ 2 - 2 * s - s % 2 := by
  rcases hm.eq_or_lt with hmη | hmη
  · -- `Y \ Π` is a single chain
    have hq1 : 1 ≤ q := by
      by_contra hcon
      obtain ⟨_, b⟩ := h0 (by omega)
      omega
    have hκ1 := h1 hq1
    have hηk : q + κ ≤ η := by omega
    have hε1 : s % 2 ≤ 1 := by omega
    obtain ⟨t, ht⟩ : ∃ t, k = κ + 1 + q + t := ⟨k - (κ + 1 + q), by ring⟩
    have ht0 : 0 ≤ t := by linarith
    have hs' : s = i + i' + q + z := by rw [hs, hn]; ring
    have p2 : 0 ≤ 2 * κ * z := by positivity
    have p3 : κ ^ 2 ≤ (η - q) ^ 2 := by
      apply pow_le_pow_left₀ hκ; linarith
    have key : 4 ≤ 2 * (η - q) ^ 2 + (q - κ) ^ 2 + κ ^ 2 - 2 * κ + 2 * η + 2 * κ * z + z ^ 2 +
        (i - i') ^ 2 - s % 2 := by
      nlinarith [sq_nonneg (q - κ), sq_nonneg (i - i'), sq_nonneg z]
    have hns : n = k + s := by rw [hs]; ring
    have e : 2 * n * s - s ^ 2 - 2 * s - s % 2 -
        (2 * (n * (i + i') - i ^ 2 - i - i' ^ 2 - i') + 2 * (2 * q * η + 2 * q * z + 2 * q * κ - κ ^ 2 + κ) -
          2 * (η ^ 2 + η + 2 * (m - η))) =
        2 * (η - q) ^ 2 + (q - κ) ^ 2 + κ ^ 2 - 2 * κ + 2 * η + 2 * κ * z + z ^ 2 +
        2 * t * (q + z) + (i - i') ^ 2 - s % 2 := by
      rw [← hmη, hns, ht, hs']; ring
    have ht' : k - κ - 1 - q = t := by rw [ht]; ring
    rw [ht']
    linarith
  · have := arith_A hs hn hq hz hκ hη hk h0 h1 hSQ hTY hm hE
    linarith

end TreePath
