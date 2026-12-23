import GraphConjectures.Perm22.Count

/-!
# The generating polynomial as a value of the functional `L`

The polynomials `W` of `Insertion.lean` factor at the cut, and the factors are combinations of the polynomials `s_m`.
-/

open MvPolynomial

namespace Perm22

variable {R : Type*} [CommRing R] (t₁ t₂ : R)

/-- The polynomials `W` for the predicate that is always true. -/
noncomputable abbrev V (n : ℕ) : MvPolynomial (Fin 2) R × MvPolynomial (Fin 2) R := W (fun _ => True) t₁ t₂ n

/-- The sum of the two components of `V`. -/
noncomputable def T (n : ℕ) : MvPolynomial (Fin 2) R := (V t₁ t₂ n).1 + (V t₁ t₂ n).2

theorem V_succ (n : ℕ) : V t₁ t₂ (n + 1) =
    (C t₁ * (X 0 * T t₁ t₂ n) - C t₁ * (V t₁ t₂ n).1, C t₂ * (X 1 * T t₁ t₂ n) - C t₂ * (V t₁ t₂ n).2) := by
  simp [V, W, T]

theorem W_eq_V {k n : ℕ} (h : n < k) : W (cut k) t₁ t₂ n = V t₁ t₂ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : cut k n := by unfold cut; omega
    rw [V_succ, W, ih (by omega), T]
    simp [h1]

theorem W_cut (k m : ℕ) : W (cut (k + 1)) t₁ t₂ (k + 1 + m) = (T t₁ t₂ k * (V t₁ t₂ m).1, T t₁ t₂ k * (V t₁ t₂ m).2) := by
  induction m with
  | zero =>
    have h1 : ¬ cut (k + 1) k := by simp [cut]
    rw [add_zero, W, W_eq_V t₁ t₂ (Nat.lt_succ_self k)]
    simp only [h1, ite_false, sub_zero, V, W, T]
    refine Prod.ext ?_ ?_ <;> simp only <;> ring
  | succ m ih =>
    have h1 : cut (k + 1) (k + 1 + m) := by unfold cut; omega
    have h2 : ∀ x y : MvPolynomial (Fin 2) R, (if cut (k + 1) (k + 1 + m) then x else y) = x := fun x y => ite_eq_left h1
    rw [show k + 1 + (m + 1) = k + 1 + m + 1 by ring, W, ih, V_succ]
    simp only [h2, T]
    refine Prod.ext ?_ ?_ <;> simp only <;> ring

/-- `sgn n s_n` with the correction terms of the two ends. -/
theorem V_eq (n : ℕ) : V t₁ t₂ (n + 1) = (C ((-1) ^ (n + 1) * t₁) * X 0 * (s t₁ t₂ (n + 1) - C t₂ * s t₁ t₂ n),
    C ((-1) ^ (n + 1) * t₂) * X 1 * (s t₁ t₂ (n + 1) - C t₁ * s t₁ t₂ n)) := by
  induction n with
  | zero =>
    rw [V_succ]
    refine Prod.ext ?_ ?_ <;> simp only [T, V, W, s, b, map_mul, map_pow, map_neg, map_one] <;> ring
  | succ n ih =>
    have h : s t₁ t₂ (n + 1 + 1) = b t₁ t₂ * s t₁ t₂ (n + 1) - c t₁ t₂ * s t₁ t₂ n := s.eq_3 ..
    rw [V_succ, T, ih, h]
    refine Prod.ext ?_ ?_ <;> simp only [b, c, map_mul, map_pow, map_neg, map_one] <;> ring

/-- `τ_n = s_n - (t₁ + t₂) s_{n-1} + t₁t₂ s_{n-2}`. -/
noncomputable def tau (n : ℕ) : MvPolynomial (Fin 2) R :=
  s t₁ t₂ (n + 2) - C (t₁ + t₂) * s t₁ t₂ (n + 1) + C (t₁ * t₂) * s t₁ t₂ n

theorem T_eq (n : ℕ) : T t₁ t₂ (n + 1) = C ((-1) ^ n) * tau t₁ t₂ n := by
  have h : s t₁ t₂ (n + 2) = b t₁ t₂ * s t₁ t₂ (n + 1) - c t₁ t₂ * s t₁ t₂ n := s.eq_3 ..
  rw [T, V_eq, tau, h]
  simp only [b, c, map_mul, map_pow, map_neg, map_one, map_add]
  ring

/-- The generating function of the arrangements of `k + m + 4` values that are cut before `k + 2`. -/
theorem sum_good (k m : ℕ) : ((arr (k + m + 4)).map fun q =>
    if Free (cut (k + 2)) q.1 ∧ Free (cut (k + 2)) q.2 then t₁ ^ q.1.length * t₂ ^ q.2.length else 0).sum =
      (-1) ^ (k + m) * L (tau t₁ t₂ k * tau t₁ t₂ m) := by
  have h1 := sum_ev_om (cut (k + 2)) t₁ t₂ (k + 1 + 1 + (m + 1))
  simp only [ev_om] at h1
  rw [W_cut t₁ t₂ (k + 1) (m + 1), show k + 1 + 1 + (m + 1) + 1 = k + m + 4 by ring] at h1
  rw [h1, ← mul_add]
  have h2 : (V t₁ t₂ (m + 1)).1 + (V t₁ t₂ (m + 1)).2 = T t₁ t₂ (m + 1) := rfl
  have h3 : C ((-1) ^ k) * tau t₁ t₂ k * (C ((-1) ^ m) * tau t₁ t₂ m) = ((-1) ^ (k + m) : R) • (tau t₁ t₂ k * tau t₁ t₂ m) := by
    rw [smul_eq_C_mul, pow_add, map_mul]; ring
  rw [h2, T_eq, T_eq, h3, map_smul, smul_eq_mul]

end Perm22
