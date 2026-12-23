import GraphConjectures.Perm22.Formula

/-!
# The closed formula for `count n` and the recurrences of its ingredients
-/

namespace Perm22

open Polynomial

theorem L_C_mul (p : ℚ[X]) (q : MvPolynomial (Fin 2) ℚ[X]) : L (MvPolynomial.C p * q) = p * L q := by
  rw [← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul]

/-- The coefficients of the generating polynomial of `s_i s_j`. -/
noncomputable def K (i j h : ℕ) : ℚ := (L (sX i * sX j)).coeff h

theorem coeff_tau (k m h : ℕ) : (L (tau (X : ℚ[X]) 1 k * tau (X : ℚ[X]) 1 m)).coeff (h + 2) =
    K (k + 2) (m + 2) (h + 2) - (K (k + 2) (m + 1) (h + 1) + K (k + 2) (m + 1) (h + 2)) + K (k + 2) m (h + 1)
    - (K (k + 1) (m + 2) (h + 1) + K (k + 1) (m + 2) (h + 2))
    + (K (k + 1) (m + 1) h + 2 * K (k + 1) (m + 1) (h + 1) + K (k + 1) (m + 1) (h + 2))
    - (K (k + 1) m h + K (k + 1) m (h + 1))
    + K k (m + 2) (h + 1) - (K k (m + 1) h + K k (m + 1) (h + 1)) + K k m h := by
  have h1 : tau (X : ℚ[X]) 1 k * tau (X : ℚ[X]) 1 m =
      sX (k + 2) * sX (m + 2) - MvPolynomial.C (X + 1) * (sX (k + 2) * sX (m + 1)) + MvPolynomial.C X * (sX (k + 2) * sX m)
      - MvPolynomial.C (X + 1) * (sX (k + 1) * sX (m + 2)) + MvPolynomial.C ((X + 1) * (X + 1)) * (sX (k + 1) * sX (m + 1))
      - MvPolynomial.C (X * (X + 1)) * (sX (k + 1) * sX m)
      + MvPolynomial.C X * (sX k * sX (m + 2)) - MvPolynomial.C (X * (X + 1)) * (sX k * sX (m + 1))
      + MvPolynomial.C (X * X) * (sX k * sX m) := by
    simp only [tau, mul_one, map_mul, map_add, map_one]
    ring
  have h2 : ∀ (p : ℚ[X]) (j : ℕ), ((X + 1) * p).coeff (j + 1) = p.coeff j + p.coeff (j + 1) := fun p j => by
    rw [add_mul, one_mul, coeff_add, coeff_X_mul]
  rw [h1]
  simp only [LinearMap.map_add, LinearMap.map_sub, L_C_mul, coeff_add, coeff_sub, mul_assoc, coeff_X_mul, h2, K]
  ring

theorem K_comm (i j h : ℕ) : K i j h = K j i h := by rw [K, K, mul_comm]

theorem K_full (i d h : ℕ) (h1 : i ≤ h) (h2 : h ≤ i + d) : K i (i + d) h = kap (2 * i + d + 1) (i + 1) := coeff_K_full h1 h2

theorem K_trunc (i d h : ℕ) (h1 : h + 1 = i ∨ h = i + d + 1) : K i (i + d) h = kap (2 * i + d + 1) i := coeff_K_trunc h1

/-- The closed formula for even `n`. -/
theorem count_even (N : ℕ) : (count (2 * N + 4) : ℚ) =
    -Go (N + 2) + 4 * Ge (N + 2) - 6 * Go (N + 1) + 4 * Ge (N + 1) - Go N - 4 * (f (N + 1) - f (N + 2)) := by
  have h := count_eq_coeff N N (by omega)
  rw [show N + N + 4 = 2 * N + 4 by ring, coeff_tau, show N + N = 2 * N by ring, pow_mul, neg_one_sq, one_pow, one_mul] at h
  rw [h, K_comm (N + 2) (N + 1), K_comm (N + 2) (N + 1), K_comm (N + 2) N, K_comm (N + 1) N, K_comm (N + 1) N]
  rw [K_full (N + 2) 0 (N + 2) (by omega) (by omega), K_full (N + 1) 1 (N + 1) (by omega) (by omega),
    K_full (N + 1) 1 (N + 2) (by omega) (by omega), K_full N 2 (N + 1) (by omega) (by omega),
    K_full (N + 1) 0 (N + 1) (by omega) (by omega), K_trunc (N + 1) 0 N (by omega), K_trunc (N + 1) 0 (N + 2) (by omega),
    K_full N 1 N (by omega) (by omega), K_full N 1 (N + 1) (by omega) (by omega), show K N N N = kap (2 * N + 0 + 1) (N + 1) from K_full N 0 N (by omega) (by omega)]
  have e1 := kap_odd (N + 2)
  have e2 := kap_even (N + 2)
  have e3 := kap_odd (N + 1)
  have e4 := kap_odd' (N + 1)
  have e5 := kap_even (N + 1)
  have e6 := kap_odd N
  rw [show 2 * (N + 2) + 0 + 1 = 2 * (N + 2) + 1 by ring, show 2 * (N + 1) + 1 + 1 = 2 * (N + 2) by ring,
    show 2 * N + 2 + 1 = 2 * (N + 1) + 1 by ring, show 2 * (N + 1) + 0 + 1 = 2 * (N + 1) + 1 by ring,
    show 2 * N + 1 + 1 = 2 * (N + 1) by ring, show 2 * N + 0 + 1 = 2 * N + 1 by ring]
  rw [e1, show N + 1 + 1 = N + 2 by ring, e2, e4, show N + 2 = N + 1 + 1 by ring, e3, e5, e6]
  ring

/-- The closed formula for odd `n`. -/
theorem count_odd (N : ℕ) : (count (2 * N + 5) : ℚ) =
    Ge (N + 3) - 4 * Go (N + 2) + 6 * Ge (N + 2) - 4 * Go (N + 1) + Ge (N + 1) - 2 * (f (N + 1) - f (N + 3)) := by
  have h := count_eq_coeff (N + 1) N (by omega)
  rw [show N + 1 + N + 4 = 2 * N + 5 by ring, coeff_tau, show N + 1 + N = 2 * N + 1 by ring, pow_succ, pow_mul, neg_one_sq, one_pow,
    one_mul] at h
  rw [h, show N + 1 + 2 = N + 2 + 1 by ring, show N + 1 + 1 = N + 2 by ring]
  rw [K_comm (N + 2 + 1) (N + 2), K_comm (N + 2 + 1) (N + 1), K_comm (N + 2 + 1) (N + 1), K_comm (N + 2 + 1) N,
    K_comm (N + 2) (N + 1), K_comm (N + 2) (N + 1), K_comm (N + 2) (N + 1), K_comm (N + 2) N, K_comm (N + 2) N, K_comm (N + 1) N]
  rw [K_full (N + 2) 1 (N + 2 + 1) (by omega) (by omega), K_full (N + 1) 2 (N + 2) (by omega) (by omega),
    K_full (N + 1) 2 (N + 2 + 1) (by omega) (by omega), K_full N 3 (N + 2) (by omega) (by omega),
    K_full (N + 2) 0 (N + 2) (by omega) (by omega), K_trunc (N + 2) 0 (N + 2 + 1) (by omega),
    K_full (N + 1) 1 (N + 1) (by omega) (by omega), K_full (N + 1) 1 (N + 2) (by omega) (by omega),
    K_trunc (N + 1) 1 (N + 2 + 1) (by omega), K_full N 2 (N + 1) (by omega) (by omega), K_full N 2 (N + 2) (by omega) (by omega),
    K_full (N + 1) 0 (N + 1) (by omega) (by omega), K_trunc (N + 1) 0 (N + 2) (by omega), K_full N 1 (N + 1) (by omega) (by omega)]
  have e1 := kap_even (N + 3)
  have e2 := kap_odd' (N + 2)
  have e3 := kap_even' (N + 1)
  have e4 := kap_odd (N + 2)
  have e5 := kap_even (N + 2)
  have e6 := kap_odd' (N + 1)
  have e7 := kap_odd (N + 1)
  have e8 := kap_even (N + 1)
  rw [show 2 * (N + 2) + 1 + 1 = 2 * (N + 3) by ring, show 2 * (N + 1) + 2 + 1 = 2 * (N + 2) + 1 by ring,
    show 2 * N + 3 + 1 = 2 * (N + 2) by ring, show 2 * (N + 2) + 0 + 1 = 2 * (N + 2) + 1 by ring,
    show 2 * (N + 1) + 1 + 1 = 2 * (N + 2) by ring, show 2 * N + 2 + 1 = 2 * (N + 1) + 1 by ring,
    show 2 * (N + 1) + 0 + 1 = 2 * (N + 1) + 1 by ring, show 2 * N + 1 + 1 = 2 * (N + 1) by ring]
  simp only [show N + 1 + 1 = N + 2 by ring, show N + 2 + 1 = N + 3 by ring] at e1 e2 e3 e4 e5 e6 e7 e8 ⊢
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  ring

/-- The partial sums of `f`. -/
def Ph (m : ℕ) : ℚ := ∑ j ∈ Finset.range (m + 1), (f j : ℚ)

theorem Ph_succ (m : ℕ) : Ph (m + 1) = Ph m + f (m + 1) := by rw [Ph, Finset.sum_range_succ, ← Ph]

theorem f_succ (j : ℕ) : (f (j + 1) : ℚ) = 1 - (j + 1) * f j := by rw [f]; push_cast; ring

/-- The common step of the two recurrences. -/
theorem step (M r : ℕ) (hr : 2 * r ≤ M + 1) :
    ∑ j ∈ Finset.range (r + 1), ((f (M + 2 - j) : ℚ) - f j) / (M + 2 - 2 * j) =
      -f (M + 1) - (M / 2 + 1) * ∑ j ∈ Finset.range r, ((f (M - j) : ℚ) - f j) / (M - 2 * j)
        - (∑ j ∈ Finset.range r, ((f (M - j) : ℚ) + f j)) / 2 := by
  have h0 : ((f (M + 2) : ℚ) - f 0) / (M + 2) = -f (M + 1) := by
    have : ((M : ℚ) + 2) ≠ 0 := by positivity
    rw [div_eq_iff this, f_succ, f]; push_cast; ring
  rw [Finset.sum_range_succ', Nat.sub_zero, Nat.cast_zero, mul_zero, sub_zero, h0, Finset.mul_sum, Finset.sum_div]
  have h1 : ∀ j ∈ Finset.range r, ((f (M + 2 - (j + 1)) : ℚ) - f (j + 1)) / (M + 2 - 2 * ((j + 1 : ℕ) : ℚ)) =
      -((M / 2 + 1) * (((f (M - j) : ℚ) - f j) / (M - 2 * j))) - ((f (M - j) : ℚ) + f j) / 2 := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show 2 * j + 1 ≤ M by omega)
    rw [show 2 * j + 1 + d + 2 - (j + 1) = j + 1 + d + 1 by omega, show 2 * j + 1 + d - j = j + 1 + d by omega, f_succ, f_succ]
    push_cast
    have h3 : (2 * (j : ℚ) + 1 + d - 2 * j) ≠ 0 := by
      have : (2 * (j : ℚ) + 1 + d - 2 * j) = d + 1 := by ring
      rw [this]; positivity
    have h4 : (2 * (j : ℚ) + 1 + d + 2 - 2 * (j + 1)) = 2 * (j : ℚ) + 1 + d - 2 * j := by ring
    rw [h4]
    have h5 := div_mul_cancel₀ ((f (j + 1 + d) : ℚ) - f j) h3
    rw [div_eq_iff h3]
    linear_combination ((2 * (j : ℚ) + 1 + d) / 2 + 1) * h5
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring

theorem sum_reflect (M r : ℕ) (hr : r ≤ M + 1) :
    ∑ j ∈ Finset.range r, (f (M - j) : ℚ) + ∑ j ∈ Finset.range (M + 1 - r), (f j : ℚ) = Ph M := by
  induction r with
  | zero => simp [Ph]
  | succ r ih =>
    rw [← ih (by omega), Finset.sum_range_succ, show M + 1 - r = M - r + 1 by omega, Finset.sum_range_succ,
      show M + 1 - (r + 1) = M - r by omega]
    ring

theorem Ge_succ (N : ℕ) : Ge (N + 1) = -(N + 1) * Ge N - f (2 * N + 1) - Ph (2 * N) / 2 + f N / 2 := by
  have h := step (2 * N) N (by omega)
  have h1 := sum_reflect (2 * N) N (by omega)
  rw [show 2 * N + 1 - N = N + 1 by omega, Finset.sum_range_succ] at h1
  rw [Finset.sum_add_distrib] at h
  have h2 : Ge (N + 1) = ∑ j ∈ Finset.range (N + 1), ((f (2 * N + 2 - j) : ℚ) - f j) / ((2 * N : ℕ) + 2 - 2 * j) := by
    rw [Ge]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show 2 * (N + 1) - j = 2 * N + 2 - j by omega]; push_cast; ring_nf
  have h3 : Ge N = ∑ j ∈ Finset.range N, ((f (2 * N - j) : ℚ) - f j) / ((2 * N : ℕ) - 2 * j) := by
    rw [Ge]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; rfl
  rw [h2, h, ← h3, ← h1]
  push_cast; ring

theorem Go_succ (N : ℕ) : Go (N + 1) = -(N + 3 / 2) * Go N - f (2 * N + 2) - Ph (2 * N + 1) / 2 := by
  have h := step (2 * N + 1) (N + 1) (by omega)
  have h1 := sum_reflect (2 * N + 1) (N + 1) (by omega)
  rw [show 2 * N + 1 + 1 - (N + 1) = N + 1 by omega] at h1
  rw [Finset.sum_add_distrib, h1] at h
  have h2 : Go (N + 1) = ∑ j ∈ Finset.range (N + 1 + 1), ((f (2 * N + 1 + 2 - j) : ℚ) - f j) / ((2 * N + 1 : ℕ) + 2 - 2 * j) := by
    rw [Go]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show 2 * (N + 1) + 1 - j = 2 * N + 1 + 2 - j by omega]; push_cast; ring_nf
  have h3 : Go N = ∑ j ∈ Finset.range (N + 1), ((f (2 * N + 1 - j) : ℚ) - f j) / ((2 * N + 1 : ℕ) - 2 * j) := by
    rw [Go]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; rfl
  rw [h2, h, ← h3]
  push_cast; ring

end Perm22
