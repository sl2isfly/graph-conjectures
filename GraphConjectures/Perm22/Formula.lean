import GraphConjectures.Perm22.Transfer

/-!
# The closed formula

`count n` is a combination of the sums `Ge K = ∑_{j<K} (f_{2K-j} - f_j)/(2K-2j)` and `Go K = ∑_{j≤K} (f_{2K+1-j} - f_j)/(2K+1-2j)`, where
`f_j = (-1)^j d_j` and `d_j` is the number of derangements of `j` objects.
-/

namespace Perm22

open Polynomial

/-- `s_m` for `t₁ = X` and `t₂ = 1`. -/
noncomputable abbrev sX (m : ℕ) : MvPolynomial (Fin 2) ℚ[X] := s (X : ℚ[X]) 1 m

/-- The sum of the first `r` terms of the closed formula for index `M`. -/
def kap (M r : ℕ) : ℚ := ∑ j ∈ Finset.range r, ((f j : ℚ) - f (M - j)) / (M - 2 * j)

/-- The coefficient of `X^h` in `L (c^r s_m)`. -/
theorem coeff_L_c_pow_s (r m h : ℕ) : (L (c (X : ℚ[X]) 1 ^ r * sX m)).coeff h =
    if r ≤ h ∧ h ≤ r + m then ((f r : ℚ) - f (r + m + 1)) / (m + 1) else 0 := by
  have h1 := L_c_pow_s (X : ℚ[X]) 1 (by exact X_ne_C (1 : ℚ)) r m
  have h2 : (∑ i ∈ Finset.range (m + 1), (X : ℚ[X]) ^ i * 1 ^ (m - i)) = ∑ i ∈ Finset.range (m + 1), X ^ i :=
    Finset.sum_congr rfl fun i _ => by simp
  have h3 : ((m : ℚ[X]) + 1) = C ((m : ℚ) + 1) := by simp
  have h4 : ((f r : ℚ[X]) - f (r + m + 1)) = C ((f r : ℚ) - f (r + m + 1)) := by simp
  rw [h2, h3, h4, mul_one] at h1
  have h5 := congrArg (fun q : ℚ[X] => q.coeff h) h1
  simp only [coeff_C_mul, coeff_mul_C] at h5
  have h6 : (X ^ r * ∑ i ∈ Finset.range (m + 1), (X : ℚ[X]) ^ i).coeff h = if r ≤ h ∧ h ≤ r + m then 1 else 0 := by
    rw [coeff_X_pow_mul', finsetSum_coeff]
    by_cases hr : r ≤ h
    · simp only [hr, ite_true, true_and, coeff_X_pow, Finset.sum_ite_eq, Finset.mem_range]
      exact ite_congr (propext (by omega)) (fun _ => rfl) fun _ => rfl
    · simp [hr]
  rw [h6] at h5
  have h7 : ((m : ℚ) + 1) ≠ 0 := by positivity
  split_ifs at h5 ⊢ with h8
  · rw [eq_div_iff h7, mul_comm, h5, one_mul]
  · rw [zero_mul] at h5
    exact (mul_eq_zero.1 h5).resolve_left h7

theorem coeff_K (i d h : ℕ) : (L (sX i * sX (i + d))).coeff h = ∑ r ∈ Finset.range (i + 1),
    if r ≤ h ∧ h ≤ 2 * i + d - r then ((f r : ℚ) - f (2 * i + d + 1 - r)) / ((2 * i + d + 1 : ℕ) - 2 * r) else 0 := by
  rw [sX, sX, s_mul, map_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' : r ≤ i := by have := Finset.mem_range.1 hr; omega
  rw [coeff_L_c_pow_s]
  have e1 : r + (2 * (i - r) + d) = 2 * i + d - r := by omega
  have e2 : r + (2 * (i - r) + d) + 1 = 2 * i + d + 1 - r := by omega
  have e3 : ((2 * (i - r) + d : ℕ) : ℚ) + 1 = ((2 * i + d + 1 : ℕ) : ℚ) - 2 * r := by
    push_cast [Nat.cast_sub hr']; ring
  rw [e1, e3, show 2 * i + d - r + 1 = 2 * i + d + 1 - r by omega]

/-- The coefficients in the middle range. -/
theorem coeff_K_full {i d h : ℕ} (h1 : i ≤ h) (h2 : h ≤ i + d) :
    (L (sX i * sX (i + d))).coeff h = kap (2 * i + d + 1) (i + 1) := by
  rw [coeff_K, kap]
  refine Finset.sum_congr rfl fun r hr => ?_
  have := Finset.mem_range.1 hr
  rw [ite_eq_left ⟨by omega, by omega⟩]

/-- The coefficients next to the middle range. -/
theorem coeff_K_trunc {i d h : ℕ} (h1 : h + 1 = i ∨ h = i + d + 1) :
    (L (sX i * sX (i + d))).coeff h = kap (2 * i + d + 1) i := by
  rw [coeff_K, kap, Finset.sum_range_succ, ite_eq_right (by omega), add_zero]
  refine Finset.sum_congr rfl fun r hr => ?_
  have := Finset.mem_range.1 hr
  rw [ite_eq_left ⟨by omega, by omega⟩]

/-- The sum for even index. -/
def Ge (K : ℕ) : ℚ := ∑ j ∈ Finset.range K, ((f (2 * K - j) : ℚ) - f j) / (2 * K - 2 * j)

/-- The sum for odd index. -/
def Go (K : ℕ) : ℚ := ∑ j ∈ Finset.range (K + 1), ((f (2 * K + 1 - j) : ℚ) - f j) / (2 * K + 1 - 2 * j)

theorem kap_even (K : ℕ) : kap (2 * K) K = -Ge K := by
  rw [kap, Ge, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast; ring

theorem kap_odd (K : ℕ) : kap (2 * K + 1) (K + 1) = -Go K := by
  rw [kap, Go, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast; ring

theorem kap_odd' (K : ℕ) : kap (2 * K + 1) K = -Go K - (f K - f (K + 1)) := by
  have h := kap_odd K
  rw [kap, Finset.sum_range_succ, show 2 * K + 1 - K = K + 1 by omega] at h
  rw [← h, kap]; push_cast
  have : (2 * (K : ℚ) + 1 - 2 * K) = 1 := by ring
  rw [this]; ring

theorem kap_even' (K : ℕ) : kap (2 * (K + 1)) K = -Ge (K + 1) - (f K - f (K + 2)) / 2 := by
  have h := kap_even (K + 1)
  rw [kap, Finset.sum_range_succ, show 2 * (K + 1) - K = K + 2 by omega] at h
  rw [← h, kap]; push_cast
  have : (2 * ((K : ℚ) + 1) - 2 * K) = 2 := by ring
  rw [this]; ring

/-- `count n` is a coefficient of the generating polynomial. -/
theorem count_eq_coeff (k m : ℕ) (hkm : (k + m + 4 + 1) / 2 = k + 2) :
    (count (k + m + 4) : ℚ) = (-1) ^ (k + m) * (L (tau (X : ℚ[X]) 1 k * tau (X : ℚ[X]) 1 m)).coeff (k + 2) := by
  have h1 := congrArg (fun q : ℚ[X] => q.coeff (k + 2)) (sum_good (X : ℚ[X]) 1 k m)
  have h2 : ((-1 : ℚ[X]) ^ (k + m) * L (tau (X : ℚ[X]) 1 k * tau (X : ℚ[X]) 1 m)).coeff (k + 2) =
      (-1) ^ (k + m) * (L (tau (X : ℚ[X]) 1 k * tau (X : ℚ[X]) 1 m)).coeff (k + 2) := by
    rw [show (-1 : ℚ[X]) ^ (k + m) = C ((-1) ^ (k + m)) by simp, coeff_C_mul]
  rw [h2] at h1
  rw [← h1, count_eq, hkm, good, Finset.card_filter]
  push_cast
  rw [List.sum_toFinset _ (nodup_arr _)]
  have h3 : ∀ l : List (List ℕ × List ℕ), (l.map fun q : List ℕ × List ℕ =>
      (if Free (cut (k + 2)) q.1 ∧ Free (cut (k + 2)) q.2 then
        (X : ℚ[X]) ^ q.1.length * (1 : ℚ[X]) ^ q.2.length else (0 : ℚ[X]))).sum.coeff (k + 2) =
      (l.map fun q : List ℕ × List ℕ =>
        if q.1.length = k + 2 ∧ Free (cut (k + 2)) q.1 ∧ Free (cut (k + 2)) q.2 then (1 : ℚ) else 0).sum := by
    intro l
    induction l with
    | nil => simp
    | cons q l ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, coeff_add, ih]
      congr 1
      by_cases h4 : Free (cut (k + 2)) q.1 ∧ Free (cut (k + 2)) q.2
      · rw [ite_eq_left h4, one_pow, mul_one, coeff_X_pow]
        by_cases h5 : q.1.length = k + 2
        · rw [ite_eq_left h5.symm, ite_eq_left ⟨h5, h4⟩]
        · rw [ite_eq_right fun h => h5 h.symm, ite_eq_right fun h => h5 h.1]
      · rw [ite_eq_right h4, ite_eq_right fun h => h4 h.2, coeff_zero]
  rw [h3]

end Perm22
