import Mathlib

/-!
# The Laplacian energy

`lapEnergy G = ∑ᵢ |μᵢ - 2m/n|`, where the `μᵢ` are the eigenvalues of the Laplacian matrix `L = D - A`.  The main lemma
`lapEnergy_lt` bounds it by `2kD` with `D = 2m/n` when, in a quantitative sense, at most `k` eigenvalues are smaller than `D`.
-/

open Finset SimpleGraph Matrix

namespace LaplacianEnergy

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The average degree `2m/n`. -/
noncomputable def avgDeg : ℝ := 2 * (#G.edgeFinset : ℝ) / Fintype.card V

/-- The eigenvalues of the Laplacian matrix, with multiplicity. -/
noncomputable def lapEig : V → ℝ := (posSemidef_lapMatrix ℝ G).isHermitian.eigenvalues

/-- The Laplacian energy `LE(G) = ∑ᵢ |μᵢ - 2m/n|`. -/
noncomputable def lapEnergy : ℝ := ∑ i, |lapEig G i - avgDeg G|

/-- The quadratic form `∑_{vw ∈ E} (x_v - x_w)²` of the Laplacian. -/
noncomputable def lapForm (x : V → ℝ) : ℝ := (∑ v, ∑ w, if G.Adj v w then (x v - x w) ^ 2 else 0) / 2

theorem lapForm_eq (x : V → ℝ) : lapForm G x = x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) := by
  rw [lapForm, ← G.lapMatrix_toLinearMap₂' ℝ x, Matrix.toLinearMap₂'_apply']

/-- An orthonormal basis of eigenvectors, in coordinates. -/
theorem exists_basis : ∃ u : V → V → ℝ, (∀ i, ∑ v, u i v ^ 2 = 1) ∧ (∀ i, lapForm G (u i) = lapEig G i) ∧
    ∀ x y : V → ℝ, ∑ i, (∑ v, x v * u i v) * (∑ v, u i v * y v) = ∑ v, x v * y v := by
  have hA := (posSemidef_lapMatrix ℝ G).isHermitian
  set U : Matrix V V ℝ := (hA.eigenvectorUnitary : Matrix V V ℝ) with hU
  have h1 : Uᵀ * U = 1 := by
    have := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have h2 : U * Uᵀ = 1 := by
    have := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have h0 : ∀ i, ∑ v, U v i ^ 2 = 1 := fun i => by
    have := congrFun (congrFun h1 i) i
    simpa [Matrix.mul_apply, pow_two] using this
  refine ⟨fun i v => U v i, h0, fun i => ?_, fun x y => ?_⟩
  · have h3 : G.lapMatrix ℝ *ᵥ (fun v => U v i) = lapEig G i • fun v => U v i := by
      have := hA.mulVec_eigenvectorBasis i
      simpa [hU, Matrix.IsHermitian.eigenvectorUnitary_apply, lapEig] using this
    rw [lapForm_eq, h3, dotProduct_smul, smul_eq_mul]
    have h4 : (fun v => U v i) ⬝ᵥ (fun v => U v i) = 1 := by
      rw [← h0 i]; exact Finset.sum_congr rfl fun v _ => (pow_two _).symm
    rw [h4, mul_one]
  · have h3 : x ⬝ᵥ y = (Uᵀ *ᵥ x) ⬝ᵥ (Uᵀ *ᵥ y) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
    have h4 : (Uᵀ *ᵥ x) ⬝ᵥ (Uᵀ *ᵥ y) = ∑ i, (∑ v, x v * U v i) * (∑ v, U v i * y v) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
    rw [← h4, ← h3]; rfl

/-- The eigenvalues sum to `2m`. -/
theorem sum_lapEig : ∑ i, lapEig G i = 2 * (#G.edgeFinset : ℝ) := by
  have h1 : (G.lapMatrix ℝ).trace = ∑ i, lapEig G i := by
    have := (posSemidef_lapMatrix ℝ G).isHermitian.trace_eq_sum_eigenvalues
    simpa [lapEig] using this
  have h2 : (G.lapMatrix ℝ).trace = ∑ v, (G.degree v : ℝ) := by
    simp [Matrix.trace, lapMatrix, degMatrix]
  have h3 := G.sum_degrees_eq_twice_card_edges
  rw [← h1, h2]
  exact_mod_cast h3

/-- `LE = 2 ∑ᵢ (2m/n - μᵢ)⁺`. -/
theorem lapEnergy_eq [Nonempty V] : lapEnergy G = 2 * ∑ i, max (avgDeg G - lapEig G i) 0 := by
  have h1 : ∑ i, (lapEig G i - avgDeg G) = 0 := by
    have : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [Finset.sum_sub_distrib, sum_lapEig, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, avgDeg]
    field_simp
    ring
  have h2 : ∀ i, |lapEig G i - avgDeg G| = (lapEig G i - avgDeg G) + 2 * max (avgDeg G - lapEig G i) 0 := fun i => by
    rcases le_total (avgDeg G) (lapEig G i) with h | h
    · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
    · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
  rw [lapEnergy, Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_add_distrib, h1, zero_add, Finset.mul_sum]

/-- Let `D = 2m/n`.  Suppose that the form of the Laplacian is at least
`D |x|² - D ∑ⱼ ⟨wⱼ, x⟩² / |wⱼ|² + (x_p - x_q)²` for `k` vectors `wⱼ`, one of which takes different values at `p` and `q`.  Then
`LE < 2kD`. -/
theorem lapEnergy_lt [Nonempty V] {ι : Type*} [Fintype ι] (w : ι → V → ℝ) (hw : ∀ j, 0 < ∑ v, w j v ^ 2) (p q : V)
    (h : ∀ x : V → ℝ, avgDeg G * ∑ v, x v ^ 2 - avgDeg G * ∑ j, (∑ v, w j v * x v) ^ 2 / ∑ v, w j v ^ 2 + (x p - x q) ^ 2 ≤
      lapForm G x)
    (j₀ : ι) (hj : w j₀ p ≠ w j₀ q) (h0 : 0 < avgDeg G) :
    lapEnergy G < 2 * (Fintype.card ι * avgDeg G) := by
  obtain ⟨u, u1, u2, u3⟩ := exists_basis G
  set P : V → ℝ := fun i => ∑ j, (∑ v, w j v * u i v) ^ 2 / ∑ v, w j v ^ 2 with hP
  have P0 : ∀ i, 0 ≤ P i := fun i => Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hw j).le
  have h1 : ∀ i, avgDeg G - lapEig G i ≤ avgDeg G * P i - (u i p - u i q) ^ 2 := fun i => by
    have := h (u i)
    rw [u1, u2] at this
    linarith
  have h2 : ∀ i, max (avgDeg G - lapEig G i) 0 ≤ avgDeg G * P i := fun i =>
    max_le (by linarith [h1 i, sq_nonneg (u i p - u i q)]) (mul_nonneg h0.le (P0 i))
  have h3 : ∑ i, P i = Fintype.card ι := by
    have h4 : ∀ j, ∑ i, (∑ v, w j v * u i v) ^ 2 = ∑ v, w j v ^ 2 := fun j => by
      have := u3 (w j) (w j)
      simpa only [pow_two, mul_comm (u _ _)] using this
    rw [hP, Finset.sum_comm]
    simp_rw [← Finset.sum_div, h4]
    rw [Finset.sum_congr rfl fun j _ => div_self (hw j).ne']
    simp
  have h5 : ∑ i, max (avgDeg G - lapEig G i) 0 < ∑ i, avgDeg G * P i := by
    refine Finset.sum_lt_sum (fun i _ => h2 i) ?_
    by_contra hc
    push Not at hc
    -- every eigenvector either kills `w j₀` or takes the same value at `p` and `q`
    have h6 : ∀ i, (∑ v, w j₀ v * u i v) * (u i p - u i q) = 0 := fun i => by
      rcases le_total (avgDeg G - lapEig G i) 0 with h7 | h7
      · have h8 := hc i (mem_univ i)
        rw [max_eq_right h7] at h8
        have h9 : P i = 0 := le_antisymm (by nlinarith [P0 i]) (P0 i)
        have h10 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => div_nonneg (sq_nonneg _) (hw j).le).1 h9 j₀ (mem_univ _)
        rcases div_eq_zero_iff.1 h10 with h11 | h11
        · rw [pow_eq_zero_iff two_ne_zero |>.1 h11, zero_mul]
        · exact absurd h11 (hw j₀).ne'
      · have h8 := hc i (mem_univ i)
        rw [max_eq_left h7] at h8
        have h9 : (u i p - u i q) ^ 2 = 0 := le_antisymm (by linarith [h1 i]) (sq_nonneg _)
        rw [pow_eq_zero_iff two_ne_zero |>.1 h9, mul_zero]
    have h7 : ∀ z : V → ℝ, ∑ v, z v * ((if v = p then 1 else 0) - if v = q then 1 else 0) = z p - z q := fun z => by
      simp [mul_sub, Finset.sum_sub_distrib]
    have h8 := u3 (w j₀) (fun v => (if v = p then 1 else 0) - if v = q then 1 else 0)
    rw [h7, Finset.sum_eq_zero fun i _ => by rw [h7, h6 i]] at h8
    exact hj (by linarith)
  rw [lapEnergy_eq]
  rw [← Finset.mul_sum, h3] at h5
  nlinarith

end LaplacianEnergy
