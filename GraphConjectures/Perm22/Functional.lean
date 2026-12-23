import Mathlib

/-!
# A linear functional on polynomials in two variables

`L` is the linear functional with `L (u₀^i u₁^j) = i! j!`, that is `L P = ∫∫ P e^{-u₀-u₁}` over the positive quadrant.  For polynomials
`s_m` that satisfy the recurrence of the Chebyshev polynomials of the second kind we compute `L (s_k s_l)` in closed form.
-/

open MvPolynomial

namespace Perm22

variable {R : Type*} [CommRing R]

/-- The linear functional with `L (u₀^i u₁^j) = i! j!`. -/
noncomputable def L : MvPolynomial (Fin 2) R →ₗ[R] R :=
  (basisMonomials (Fin 2) R).constr R fun s => ((s 0).factorial * (s 1).factorial : R)

theorem L_monomial (s : Fin 2 →₀ ℕ) (a : R) : L (monomial s a) = a * ((s 0).factorial * (s 1).factorial) := by
  have h : monomial s a = a • (basisMonomials (Fin 2) R) s := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, L, Module.Basis.constr_basis, smul_eq_mul]

theorem L_X_pow (i j : ℕ) : L (X 0 ^ i * X 1 ^ j : MvPolynomial (Fin 2) R) = (i.factorial * j.factorial : R) := by
  have h : (X 0 ^ i * X 1 ^ j : MvPolynomial (Fin 2) R) = monomial (Finsupp.single 0 i + Finsupp.single 1 j) 1 := by
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
  rw [h, L_monomial, one_mul]
  simp

/-- Two linear maps that agree on the products `u₀^i u₁^j` are equal. -/
theorem ext_pow {M : Type*} [AddCommMonoid M] [Module R M] {f g : MvPolynomial (Fin 2) R →ₗ[R] M}
    (h : ∀ i j, f (X 0 ^ i * X 1 ^ j) = g (X 0 ^ i * X 1 ^ j)) : f = g := by
  refine (basisMonomials (Fin 2) R).ext fun s => ?_
  have h1 : (basisMonomials (Fin 2) R) s = X 0 ^ s 0 * X 1 ^ s 1 := by
    simp only [coe_basisMonomials]
    rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  rw [h1, h]

theorem L_X0_pow (i : ℕ) : L (X 0 ^ i : MvPolynomial (Fin 2) R) = i.factorial := by
  have := L_X_pow (R := R) i 0
  simpa using this

theorem L_X1_pow (j : ℕ) : L (X 1 ^ j : MvPolynomial (Fin 2) R) = j.factorial := by
  have := L_X_pow (R := R) 0 j
  simpa using this

/-- The substitution `u_i = 0`. -/
noncomputable def kill (i : Fin 2) : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R := aeval (Function.update X i 0)

@[simp] theorem kill_zero_X0 : kill 0 (X 0 : MvPolynomial (Fin 2) R) = 0 := by simp [kill]
@[simp] theorem kill_zero_X1 : kill 0 (X 1 : MvPolynomial (Fin 2) R) = X 1 := by simp [kill]
@[simp] theorem kill_one_X0 : kill 1 (X 0 : MvPolynomial (Fin 2) R) = X 0 := by simp [kill]
@[simp] theorem kill_one_X1 : kill 1 (X 1 : MvPolynomial (Fin 2) R) = 0 := by simp [kill]

/-- Integration by parts in the first variable. -/
theorem L_pderiv_zero (p : MvPolynomial (Fin 2) R) : L (pderiv 0 p) = L p - L (kill 0 p) := by
  have h : L ∘ₗ (pderiv 0 : Derivation R (MvPolynomial (Fin 2) R) _).toLinearMap = L - L ∘ₗ (kill (R := R) 0).toLinearMap := by
    refine ext_pow fun i j => ?_
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, AlgHom.toLinearMap_apply, Derivation.coeFn_coe, map_mul, map_pow,
      kill_zero_X0, kill_zero_X1, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_self, smul_eq_mul]
    rw [pderiv_X_of_ne (by decide), L_X_pow]
    cases i with
    | zero => simp [L_X1_pow]
    | succ i =>
      have h1 : (X 0 ^ (i + 1) * (j • (X 1 ^ (j - 1) * 0)) + X 1 ^ j * ((i + 1) • (X 0 ^ (i + 1 - 1) * 1)) :
          MvPolynomial (Fin 2) R) = ((i + 1 : ℕ) : R) • (X 0 ^ i * X 1 ^ j) := by
        rw [Nat.add_sub_cancel, smul_eq_C_mul, map_natCast, nsmul_eq_mul]; push_cast; ring
      rw [h1, map_smul, L_X_pow, zero_pow (Nat.succ_ne_zero i), zero_mul, map_zero, sub_zero, smul_eq_mul, Nat.factorial_succ]
      push_cast; ring
  exact LinearMap.congr_fun h p

/-- Integration by parts in the second variable. -/
theorem L_pderiv_one (p : MvPolynomial (Fin 2) R) : L (pderiv 1 p) = L p - L (kill 1 p) := by
  have h : L ∘ₗ (pderiv 1 : Derivation R (MvPolynomial (Fin 2) R) _).toLinearMap = L - L ∘ₗ (kill (R := R) 1).toLinearMap := by
    refine ext_pow fun i j => ?_
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, AlgHom.toLinearMap_apply, Derivation.coeFn_coe, map_mul, map_pow,
      kill_one_X0, kill_one_X1, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_self, smul_eq_mul]
    rw [pderiv_X_of_ne (by decide), L_X_pow]
    cases j with
    | zero => simp [L_X0_pow]
    | succ j =>
      have h1 : (X 0 ^ i * ((j + 1) • (X 1 ^ (j + 1 - 1) * 1)) + X 1 ^ (j + 1) * (i • (X 0 ^ (i - 1) * 0)) :
          MvPolynomial (Fin 2) R) = ((j + 1 : ℕ) : R) • (X 0 ^ i * X 1 ^ j) := by
        rw [Nat.add_sub_cancel, smul_eq_C_mul, map_natCast, nsmul_eq_mul]; push_cast; ring
      rw [h1, map_smul, L_X_pow, zero_pow (Nat.succ_ne_zero j), mul_zero, map_zero, sub_zero, smul_eq_mul, Nat.factorial_succ]
      push_cast; ring
  exact LinearMap.congr_fun h p

/-- `f_0 = 1`, `f_{j+1} = 1 - (j+1) f_j`; up to the sign `(-1)^j` these are the numbers of derangements. -/
def f : ℕ → ℤ
  | 0 => 1
  | j + 1 => 1 - (j + 1) * f j

theorem L_one : L (1 : MvPolynomial (Fin 2) R) = 1 := by
  have := L_X_pow (R := R) 0 0
  simpa using this

theorem L_pow_zero (j : ℕ) : L ((1 - X 0) ^ j : MvPolynomial (Fin 2) R) = f j := by
  induction j with
  | zero => simp [f, L_one]
  | succ j ih =>
    have h := L_pderiv_zero ((1 - X 0) ^ (j + 1) : MvPolynomial (Fin 2) R)
    have h1 : pderiv 0 ((1 - X 0) ^ (j + 1) : MvPolynomial (Fin 2) R) = (-(j + 1 : ℕ) : R) • (1 - X 0) ^ j := by
      rw [Derivation.leibniz_pow, map_sub, pderiv_one, pderiv_X_self, smul_eq_C_mul, map_neg, map_natCast, nsmul_eq_mul, smul_eq_mul,
        Nat.add_sub_cancel]
      ring
    have h2 : kill 0 ((1 - X 0) ^ (j + 1) : MvPolynomial (Fin 2) R) = 1 := by simp
    rw [h1, map_smul, ih, h2, L_one, smul_eq_mul] at h
    rw [f]; push_cast at h ⊢; linear_combination -h

theorem L_pow_one (j : ℕ) : L ((1 - X 1) ^ j : MvPolynomial (Fin 2) R) = f j := by
  induction j with
  | zero => simp [f, L_one]
  | succ j ih =>
    have h := L_pderiv_one ((1 - X 1) ^ (j + 1) : MvPolynomial (Fin 2) R)
    have h1 : pderiv 1 ((1 - X 1) ^ (j + 1) : MvPolynomial (Fin 2) R) = (-(j + 1 : ℕ) : R) • (1 - X 1) ^ j := by
      rw [Derivation.leibniz_pow, map_sub, pderiv_one, pderiv_X_self, smul_eq_C_mul, map_neg, map_natCast, nsmul_eq_mul, smul_eq_mul,
        Nat.add_sub_cancel]
      ring
    have h2 : kill 1 ((1 - X 1) ^ (j + 1) : MvPolynomial (Fin 2) R) = 1 := by simp
    rw [h1, map_smul, ih, h2, L_one, smul_eq_mul] at h
    rw [f]; push_cast at h ⊢; linear_combination -h

variable (t₁ t₂ : R)

/-- `b = t₁(1 - u₀) + t₂(1 - u₁)`. -/
noncomputable def b : MvPolynomial (Fin 2) R := C t₁ * (1 - X 0) + C t₂ * (1 - X 1)

/-- `c = t₁t₂(1 - u₀ - u₁)`. -/
noncomputable def c : MvPolynomial (Fin 2) R := C (t₁ * t₂) * (1 - X 0 - X 1)

/-- `s_0 = 1`, `s_1 = b`, `s_{m+2} = b s_{m+1} - c s_m`. -/
noncomputable def s : ℕ → MvPolynomial (Fin 2) R
  | 0 => 1
  | 1 => b t₁ t₂
  | m + 2 => b t₁ t₂ * s (m + 1) - c t₁ t₂ * s m

/-- `p_0 = 2`, `p_1 = b`, `p_{m+2} = b p_{m+1} - c p_m`. -/
noncomputable def p : ℕ → MvPolynomial (Fin 2) R
  | 0 => 2
  | 1 => b t₁ t₂
  | m + 2 => b t₁ t₂ * p (m + 1) - c t₁ t₂ * p m

theorem s_mul_succ (k l : ℕ) : s t₁ t₂ (k + 1) * s t₁ t₂ (k + 1 + l) =
    s t₁ t₂ (2 * k + 2 + l) + c t₁ t₂ * (s t₁ t₂ k * s t₁ t₂ (k + l)) := by
  induction k generalizing l with
  | zero =>
    have : s t₁ t₂ (2 * 0 + 2 + l) = b t₁ t₂ * s t₁ t₂ (l + 1) - c t₁ t₂ * s t₁ t₂ l := by
      rw [show 2 * 0 + 2 + l = l + 2 by omega, s]
    rw [this, show 0 + 1 + l = l + 1 by omega, zero_add, s, s]
    ring_nf
  | succ k ih =>
    have h1 := ih (l + 1)
    have h2 := ih l
    have e1 : s t₁ t₂ (k + 1 + 1) = b t₁ t₂ * s t₁ t₂ (k + 1) - c t₁ t₂ * s t₁ t₂ k := s.eq_3 ..
    have e2 : s t₁ t₂ (2 * (k + 1) + 2 + l) = b t₁ t₂ * s t₁ t₂ (2 * k + 2 + (l + 1)) - c t₁ t₂ * s t₁ t₂ (2 * k + 2 + l) := by
      rw [show 2 * (k + 1) + 2 + l = 2 * k + 2 + l + 2 by omega, s, show 2 * k + 2 + (l + 1) = 2 * k + 2 + l + 1 by omega]
    have e3 : s t₁ t₂ (k + 1 + 1 + l) = b t₁ t₂ * s t₁ t₂ (k + 1 + l) - c t₁ t₂ * s t₁ t₂ (k + l) := by
      rw [show k + 1 + 1 + l = k + l + 2 by omega, s, show k + 1 + l = k + l + 1 by omega]
    have e4 : s t₁ t₂ (k + 1 + (l + 1)) = s t₁ t₂ (k + 1 + 1 + l) := by congr 1; omega
    have e5 : s t₁ t₂ (k + (l + 1)) = s t₁ t₂ (k + 1 + l) := by congr 1; omega
    rw [e4, e5] at h1
    rw [e1, e2]
    linear_combination b t₁ t₂ * h1 - c t₁ t₂ * h2 - c t₁ t₂ * s t₁ t₂ k * e3

/-- The Clebsch-Gordan formula `s_k s_{k+l} = ∑_{j ≤ k} c^j s_{2(k-j)+l}`. -/
theorem s_mul (k l : ℕ) :
    s t₁ t₂ k * s t₁ t₂ (k + l) = ∑ j ∈ Finset.range (k + 1), c t₁ t₂ ^ j * s t₁ t₂ (2 * (k - j) + l) := by
  induction k with
  | zero => simp [s]
  | succ k ih =>
    rw [s_mul_succ, ih, Finset.sum_range_succ' _ (k + 1), Finset.mul_sum, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.add_sub_add_right, pow_succ]; ring
    · rw [pow_zero, one_mul]; congr 1

/-- The derivative `∂/∂u₀ - ∂/∂u₁`. -/
noncomputable def D : Derivation R (MvPolynomial (Fin 2) R) (MvPolynomial (Fin 2) R) := pderiv 0 - pderiv 1

theorem D_apply (q : MvPolynomial (Fin 2) R) : D q = pderiv 0 q - pderiv 1 q := rfl

theorem D_b : D (b t₁ t₂) = -C (t₁ - t₂) := by
  have h1 : pderiv 0 (X 1 : MvPolynomial (Fin 2) R) = 0 := pderiv_X_of_ne (by decide)
  have h2 : pderiv 1 (X 0 : MvPolynomial (Fin 2) R) = 0 := pderiv_X_of_ne (by decide)
  simp only [D_apply, b, map_add, map_sub, pderiv_C_mul, pderiv_one, pderiv_X_self, h1, h2]
  ring

theorem D_c : D (c t₁ t₂) = 0 := by
  have h1 : pderiv 0 (X 1 : MvPolynomial (Fin 2) R) = 0 := pderiv_X_of_ne (by decide)
  have h2 : pderiv 1 (X 0 : MvPolynomial (Fin 2) R) = 0 := pderiv_X_of_ne (by decide)
  simp only [D_apply, c, map_sub, pderiv_C_mul, pderiv_one, pderiv_X_self, h1, h2]
  ring

theorem p_eq (m : ℕ) : p t₁ t₂ (m + 2) = s t₁ t₂ (m + 2) - c t₁ t₂ * s t₁ t₂ m ∧
    p t₁ t₂ (m + 3) = s t₁ t₂ (m + 3) - c t₁ t₂ * s t₁ t₂ (m + 1) := by
  induction m with
  | zero => constructor <;> simp only [p, s] <;> ring
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    have h1 : s t₁ t₂ (m + 1 + 1) = b t₁ t₂ * s t₁ t₂ (m + 1) - c t₁ t₂ * s t₁ t₂ m := s.eq_3 ..
    have h2 : s t₁ t₂ (m + 1 + 3) = b t₁ t₂ * s t₁ t₂ (m + 3) - c t₁ t₂ * s t₁ t₂ (m + 2) := s.eq_3 ..
    rw [p, ih.1, ih.2]
    linear_combination c t₁ t₂ * h1 - h2

theorem D_p (m : ℕ) : D (p t₁ t₂ (m + 1)) = -C (t₁ - t₂) * (((m + 1 : ℕ) : MvPolynomial (Fin 2) R) * s t₁ t₂ m) ∧
    D (p t₁ t₂ (m + 2)) = -C (t₁ - t₂) * (((m + 2 : ℕ) : MvPolynomial (Fin 2) R) * s t₁ t₂ (m + 1)) := by
  induction m with
  | zero =>
    have h2 : D (2 : MvPolynomial (Fin 2) R) = 0 := by simpa using (D (R := R)).map_natCast 2
    constructor
    · rw [p, D_b, s]; push_cast; ring
    · rw [p, p, p, map_sub, D.leibniz, D.leibniz, D_b, D_c, h2, s]
      simp only [smul_eq_mul]; push_cast; ring
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    have h1 : p t₁ t₂ (m + 1 + 1) = s t₁ t₂ (m + 1 + 1) - c t₁ t₂ * s t₁ t₂ m := (p_eq t₁ t₂ m).1
    have h2 : s t₁ t₂ (m + 1 + 1) = b t₁ t₂ * s t₁ t₂ (m + 1) - c t₁ t₂ * s t₁ t₂ m := s.eq_3 ..
    have h3 := ih.1
    have h4 : D (p t₁ t₂ (m + 1 + 1)) = -C (t₁ - t₂) * (((m + 2 : ℕ) : MvPolynomial (Fin 2) R) * s t₁ t₂ (m + 1)) := ih.2
    rw [p, map_sub, D.leibniz, D.leibniz, D_b, D_c, h3, h4, h1]
    simp only [smul_eq_mul]
    push_cast
    linear_combination (-C (t₁ - t₂) * (-(m + 2))) * h2

theorem L_D (q : MvPolynomial (Fin 2) R) : L (D q) = L (kill 1 q) - L (kill 0 q) := by
  rw [D_apply, map_sub, L_pderiv_zero, L_pderiv_one]
  ring

theorem kill_one_p (m : ℕ) : kill 1 (p t₁ t₂ m) = (C t₁ * (1 - X 0)) ^ m + C t₂ ^ m ∧
    kill 1 (p t₁ t₂ (m + 1)) = (C t₁ * (1 - X 0)) ^ (m + 1) + C t₂ ^ (m + 1) := by
  have hC : ∀ r : R, kill 1 (C r : MvPolynomial (Fin 2) R) = C r := fun r => by simp [kill]
  have hb : kill 1 (b t₁ t₂) = C t₁ * (1 - X 0) + C t₂ := by simp [b, hC]
  have hc : kill 1 (c t₁ t₂) = C t₁ * (1 - X 0) * C t₂ := by simp [c, hC]; ring
  induction m with
  | zero => refine ⟨by rw [p, map_ofNat, pow_zero, pow_zero]; norm_num, by simp [p, hb]⟩
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    rw [p, map_sub, map_mul, map_mul, hb, hc, ih.1, ih.2]
    generalize C t₁ * (1 - X 0 : MvPolynomial (Fin 2) R) = y
    ring

theorem kill_zero_p (m : ℕ) : kill 0 (p t₁ t₂ m) = C t₁ ^ m + (C t₂ * (1 - X 1)) ^ m ∧
    kill 0 (p t₁ t₂ (m + 1)) = C t₁ ^ (m + 1) + (C t₂ * (1 - X 1)) ^ (m + 1) := by
  have hC : ∀ r : R, kill 0 (C r : MvPolynomial (Fin 2) R) = C r := fun r => by simp [kill]
  have hb : kill 0 (b t₁ t₂) = C t₁ + C t₂ * (1 - X 1) := by simp [b, hC]
  have hc : kill 0 (c t₁ t₂) = C t₁ * (C t₂ * (1 - X 1)) := by simp [c, hC]; ring
  induction m with
  | zero => refine ⟨by rw [p, map_ofNat, pow_zero, pow_zero]; norm_num, by simp [p, hb]⟩
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    rw [p, map_sub, map_mul, map_mul, hb, hc, ih.1, ih.2]
    generalize C t₂ * (1 - X 1 : MvPolynomial (Fin 2) R) = y
    ring

theorem L_c_pow_s_aux (k m : ℕ) : (t₁ - t₂) * ((m + 1) * L (c t₁ t₂ ^ k * s t₁ t₂ m)) =
    (t₁ * t₂) ^ k * (t₁ ^ (m + 1) - t₂ ^ (m + 1)) * (f k - f (k + m + 1)) := by
  have hC0 : ∀ r : R, kill 0 (C r : MvPolynomial (Fin 2) R) = C r := fun r => by simp [kill]
  have hC1 : ∀ r : R, kill 1 (C r : MvPolynomial (Fin 2) R) = C r := fun r => by simp [kill]
  have h1 := L_D (c t₁ t₂ ^ k * p t₁ t₂ (m + 1))
  have h2 : D (c t₁ t₂ ^ k * p t₁ t₂ (m + 1)) = (-((t₁ - t₂) * (m + 1)) : R) • (c t₁ t₂ ^ k * s t₁ t₂ m) := by
    rw [D.leibniz, D.leibniz_pow, D_c, (D_p t₁ t₂ m).1, smul_eq_C_mul]
    simp only [smul_eq_mul, mul_zero, smul_zero, add_zero, map_neg, map_mul, map_add, map_one, map_natCast]
    push_cast; ring
  have h3 : kill 1 (c t₁ t₂ ^ k * p t₁ t₂ (m + 1)) = ((t₁ * t₂) ^ k * t₁ ^ (m + 1)) • (1 - X 0) ^ (k + m + 1) +
      ((t₁ * t₂) ^ k * t₂ ^ (m + 1)) • (1 - X 0) ^ k := by
    have hc : kill 1 (c t₁ t₂) = C (t₁ * t₂) * (1 - X 0) := by simp [c, hC1]
    rw [map_mul, map_pow, hc, (kill_one_p t₁ t₂ m).2, smul_eq_C_mul, smul_eq_C_mul]
    simp only [map_mul, map_pow, mul_pow]
    generalize (1 - X 0 : MvPolynomial (Fin 2) R) = y
    ring
  have h4 : kill 0 (c t₁ t₂ ^ k * p t₁ t₂ (m + 1)) = ((t₁ * t₂) ^ k * t₁ ^ (m + 1)) • (1 - X 1) ^ k +
      ((t₁ * t₂) ^ k * t₂ ^ (m + 1)) • (1 - X 1) ^ (k + m + 1) := by
    have hc : kill 0 (c t₁ t₂) = C (t₁ * t₂) * (1 - X 1) := by simp [c, hC0]
    rw [map_mul, map_pow, hc, (kill_zero_p t₁ t₂ m).2, smul_eq_C_mul, smul_eq_C_mul]
    simp only [map_mul, map_pow, mul_pow]
    generalize (1 - X 1 : MvPolynomial (Fin 2) R) = y
    ring
  rw [h2, h3, h4] at h1
  simp only [map_smul, map_add, L_pow_zero, L_pow_one, smul_eq_mul] at h1
  linear_combination -h1

/-- `(m+1) L(c^k s_m) = (t₁t₂)^k (∑_{i ≤ m} t₁^i t₂^{m-i}) (f_k - f_{k+m+1})`. -/
theorem L_c_pow_s [IsDomain R] (ht : t₁ ≠ t₂) (k m : ℕ) : (m + 1) * L (c t₁ t₂ ^ k * s t₁ t₂ m) =
    (t₁ * t₂) ^ k * (∑ i ∈ Finset.range (m + 1), t₁ ^ i * t₂ ^ (m - i)) * (f k - f (k + m + 1)) := by
  have h := L_c_pow_s_aux t₁ t₂ k m
  have h1 := (Commute.all t₁ t₂).geom_sum₂_mul (m + 1)
  rw [← h1] at h
  refine mul_left_cancel₀ (sub_ne_zero.2 ht) ?_
  rw [h]
  simp only [Nat.add_sub_cancel]
  ring

end Perm22
