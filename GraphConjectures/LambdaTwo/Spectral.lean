import Mathlib

/-!
# Eigenvalues of a real symmetric matrix in coordinates
-/

open Finset Matrix

namespace LambdaTwo

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The quadratic form of a matrix. -/
def form (B : V → V → ℝ) (x : V → ℝ) : ℝ := ∑ v, ∑ w, x v * B v w * x w

/-- An orthonormal basis `u` of eigenvectors of `B` with eigenvalues `β`. -/
structure Spec (B : V → V → ℝ) (β : V → ℝ) (u : V → V → ℝ) : Prop where
  eig : ∀ i v, ∑ w, B v w * u i w = β i * u i v
  one : ∀ i, ∑ v, u i v ^ 2 = 1
  norm : ∀ x : V → ℝ, ∑ v, x v ^ 2 = ∑ i, (∑ v, u i v * x v) ^ 2
  form : ∀ x : V → ℝ, form B x = ∑ i, β i * (∑ v, u i v * x v) ^ 2
  tr : ∑ v, B v v = ∑ i, β i
  tr2 : ∑ v, ∑ w, B v w ^ 2 = ∑ i, β i ^ 2

theorem exists_spec (B : V → V → ℝ) (hB : ∀ v w, B v w = B w v) : ∃ β u, Spec B β u := by
  have hA : (Matrix.of B).IsHermitian := by
    ext v w; simp [hB w v]
  set U : Matrix V V ℝ := (hA.eigenvectorUnitary : Matrix V V ℝ) with hU
  set β := hA.eigenvalues with hβ
  have h1 : Uᵀ * U = 1 := by
    have := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have h2 : U * Uᵀ = 1 := by
    have := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have h3 : Matrix.of B * U = U * diagonal β := by
    ext v i
    have := congrFun (hA.mulVec_eigenvectorBasis i) v
    rw [Matrix.mul_diagonal]
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, hU, Matrix.IsHermitian.eigenvectorUnitary_apply, mul_comm] using this
  have h4 : Matrix.of B = U * diagonal β * Uᵀ := by
    rw [← h3, Matrix.mul_assoc, h2, Matrix.mul_one]
  have hx : ∀ (x : V → ℝ) (i : V), (Uᵀ *ᵥ x) i = ∑ v, U v i * x v := fun x i => by
    simp [Matrix.mulVec, dotProduct]
  refine ⟨β, fun i v => U v i, ⟨fun i v => ?_, fun i => ?_, fun x => ?_, fun x => ?_, ?_, ?_⟩⟩
  · have := congrFun (congrFun h3 v) i
    rw [Matrix.mul_diagonal] at this
    simpa [Matrix.mul_apply, mul_comm] using this
  · have := congrFun (congrFun h1 i) i
    simpa [Matrix.mul_apply, pow_two] using this
  · have : x ⬝ᵥ x = (Uᵀ *ᵥ x) ⬝ᵥ (Uᵀ *ᵥ x) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
    simpa [dotProduct, hx, pow_two] using this
  · have : x ⬝ᵥ (Matrix.of B *ᵥ x) = (Uᵀ *ᵥ x) ⬝ᵥ (diagonal β *ᵥ (Uᵀ *ᵥ x)) := by
      rw [h4, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x U, ← Matrix.mulVec_transpose]
    have e1 : LambdaTwo.form B x = x ⬝ᵥ (Matrix.of B *ᵥ x) := by
      simp only [LambdaTwo.form, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum, mul_assoc]
    rw [e1, this]
    simp only [dotProduct, Matrix.mulVec_diagonal, hx]
    exact Finset.sum_congr rfl fun i _ => by ring
  · have := hA.trace_eq_sum_eigenvalues
    simpa [Matrix.trace] using this
  · have e1 : ∑ v, ∑ w, B v w ^ 2 = Matrix.trace (Matrix.of B * Matrix.of B) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
      exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by rw [hB w v]; ring
    have e2 : Matrix.of B * Matrix.of B = U * (diagonal β * diagonal β) * Uᵀ := by
      calc Matrix.of B * Matrix.of B = (U * diagonal β * Uᵀ) * (U * diagonal β * Uᵀ) := by rw [← h4]
        _ = U * diagonal β * (Uᵀ * U) * diagonal β * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [h1]; simp only [Matrix.mul_assoc, Matrix.one_mul]
    rw [e1, e2, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, h1, Matrix.mul_one, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring

variable {B : V → V → ℝ} {β : V → ℝ} {u : V → V → ℝ}

/-- If the form of `B` is at least `r` on a space of dimension `k`, then outside every set of fewer than `k` indices there is an
eigenvalue that is at least `r`. -/
theorem Spec.exists_ge (h : Spec B β u) {k : ℕ} (S : Finset V) (hS : #S < k) (X : Fin k → V → ℝ) {r : ℝ}
    (hX : ∀ a : Fin k → ℝ, r * ∑ v, (∑ j, a j * X j v) ^ 2 ≤ LambdaTwo.form B fun v => ∑ j, a j * X j v)
    (hi : ∀ a : Fin k → ℝ, (∀ v, ∑ j, a j * X j v = 0) → a = 0) : ∃ i, i ∉ S ∧ r ≤ β i := by
  by_contra hc
  push Not at hc
  let L : (Fin k → ℝ) →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun a s => ∑ v, u s v * ∑ j, a j * X j v
      map_add' := fun a b => by
        ext s
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
      map_smul' := fun c a => by
        ext s
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun j _ => by ring }
  have hk : LinearMap.ker L ≠ ⊥ := by
    refine LinearMap.ker_ne_bot_of_finrank_lt ?_
    simpa using hS
  obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff _).1 hk
  refine ha0 (hi a ?_)
  have hL : ∀ s ∈ S, ∑ v, u s v * ∑ j, a j * X j v = 0 := fun s hs => congrFun (LinearMap.mem_ker.1 ha) ⟨s, hs⟩
  have h1 := hX a
  rw [h.norm, h.form, Finset.mul_sum] at h1
  have h2 : ∀ i ∈ (univ : Finset V), β i * (∑ v, u i v * ∑ j, a j * X j v) ^ 2 ≤ r * (∑ v, u i v * ∑ j, a j * X j v) ^ 2 := by
    intro i _
    by_cases hi : i ∈ S
    · rw [hL i hi]; simp
    · exact mul_le_mul_of_nonneg_right (hc i hi).le (sq_nonneg _)
  have h3 := (Finset.sum_eq_sum_iff_of_le h2).1 (le_antisymm (Finset.sum_le_sum h2) h1)
  have h4 : ∀ i, ∑ v, u i v * ∑ j, a j * X j v = 0 := by
    intro i
    by_cases hi : i ∈ S
    · exact hL i hi
    · have := h3 i (mem_univ i)
      have h5 : (r - β i) * (∑ v, u i v * ∑ j, a j * X j v) ^ 2 = 0 := by linarith
      rcases mul_eq_zero.1 h5 with h6 | h6
      · linarith [hc i hi]
      · exact pow_eq_zero_iff two_ne_zero |>.1 h6
  have h5 : ∑ v, (∑ j, a j * X j v) ^ 2 = 0 := by
    rw [h.norm]; exact Finset.sum_eq_zero fun i _ => by rw [h4 i]; simp
  intro v
  exact pow_eq_zero_iff two_ne_zero |>.1 ((Finset.sum_eq_zero_iff_of_nonneg fun v _ => sq_nonneg _).1 h5 v (mem_univ v))

/-- If the form of `B` is at most `r` at some nonzero vector, then some eigenvalue is at most `r`. -/
theorem Spec.exists_le (h : Spec B β u) {x : V → ℝ} {r : ℝ} (hx : LambdaTwo.form B x ≤ r * ∑ v, x v ^ 2) (h0 : 0 < ∑ v, x v ^ 2) :
    ∃ i, β i ≤ r := by
  by_contra hc
  push Not at hc
  rw [h.norm, h.form, Finset.mul_sum] at hx
  rw [h.norm] at h0
  have h2 : ∀ i ∈ (univ : Finset V), r * (∑ v, u i v * x v) ^ 2 ≤ β i * (∑ v, u i v * x v) ^ 2 :=
    fun i _ => mul_le_mul_of_nonneg_right (hc i).le (sq_nonneg _)
  have h3 := (Finset.sum_eq_sum_iff_of_le h2).1 (le_antisymm (Finset.sum_le_sum h2) hx)
  refine h0.ne' (Finset.sum_eq_zero fun i _ => ?_)
  have := h3 i (mem_univ i)
  have h5 : (β i - r) * (∑ v, u i v * x v) ^ 2 = 0 := by linarith
  rcases mul_eq_zero.1 h5 with h6 | h6
  · linarith [hc i]
  · exact h6

/-- The largest eigenvalue bounds the form. -/
theorem Spec.form_le (h : Spec B β u) {b : ℝ} (hb : ∀ i, β i ≤ b) (x : V → ℝ) :
    LambdaTwo.form B x ≤ b * ∑ v, x v ^ 2 := by
  rw [h.norm, h.form, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hb i) (sq_nonneg _)

end LambdaTwo
