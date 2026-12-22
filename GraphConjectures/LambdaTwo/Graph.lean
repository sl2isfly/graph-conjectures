import GraphConjectures.LambdaTwo.ConeBound
import GraphConjectures.RandicRadius.Main

/-!
# Graphs with a dominating vertex

For a graph `G` with a vertex that is adjacent to all others, the second largest eigenvalue `λ₂` of the adjacency matrix and the
Randić index `R` satisfy `λ₂ + √2 ≤ R`.
-/

open Finset SimpleGraph

namespace LambdaTwo

variable {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]

/-- The adjacency matrix of `G` without the vertex `a`. -/
def sub (a : W) (v w : {v : W // v ≠ a}) : ℝ := if G.Adj v w then 1 else 0

theorem sub_isAdj (a : W) : IsAdj (sub G a) where
  symm v w := by simp only [sub, G.adj_comm]
  zero_or_one v w := by unfold sub; split_ifs <;> simp
  diag v := by simp [sub]

theorem sum_split (a : W) (f : W → ℝ) : ∑ v, f v = f a + ∑ v : {v : W // v ≠ a}, f v := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  congr 1
  rw [← Finset.sum_subtype (Finset.univ.erase a) (fun v => by simp) f]

variable {G}

theorem degree_apex {a : W} (ha : ∀ v, v ≠ a → G.Adj a v) : (G.degree a : ℝ) = Fintype.card {v : W // v ≠ a} := by
  have h1 : G.neighborFinset a = Finset.univ.erase a := by
    ext v
    simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h => h.ne', ha v⟩
  rw [← card_neighborFinset_eq_degree, h1, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
  congr 1
  simp

theorem degree_other {a : W} (ha : ∀ v, v ≠ a → G.Adj a v) (v : {v : W // v ≠ a}) : (G.degree v : ℝ) = dg (sub G a) v := by
  have h1 : (G.degree (v : W) : ℝ) = ∑ w, if G.Adj v w then (1 : ℝ) else 0 := by
    rw [← card_neighborFinset_eq_degree, Finset.sum_boole]
    congr 2
    ext w; simp
  rw [h1, sum_split a, dg, ite_eq_left (ha v v.2).symm]
  rfl

/-- The Randić index of a graph with a dominating vertex. -/
theorem randic_eq_RH {a : W} (ha : ∀ v, v ≠ a → G.Adj a v) : randic G = RH (sub G a) := by
  have h1 : 2 * randic G = ∑ u, ∑ v, if G.Adj u v then 1 / √((G.degree u : ℝ) * G.degree v) else 0 := by
    rw [randic, ← RandicRadius.sum_adj_eq]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun v _ => by rw [randicWeight_mk]
    ext v; simp
  have h2 : ∀ u : {v : W // v ≠ a}, (∑ v, if G.Adj u v then 1 / √((G.degree u : ℝ) * G.degree v) else 0) =
      1 / √((Fintype.card {v : W // v ≠ a} : ℝ) * dg (sub G a) u) +
        ∑ v, sub G a u v / √(dg (sub G a) u * dg (sub G a) v) := fun u => by
    rw [sum_split a, ite_eq_left (ha u u.2).symm, degree_apex ha, degree_other ha, mul_comm (dg _ _)]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [degree_other ha, sub]
    split_ifs <;> simp
  have h3 : (∑ v, if G.Adj a v then 1 / √((G.degree a : ℝ) * G.degree v) else 0) =
      ∑ v : {v : W // v ≠ a}, 1 / √((Fintype.card {v : W // v ≠ a} : ℝ) * dg (sub G a) v) := by
    rw [sum_split a, ite_eq_right (G.loopless.irrefl a), zero_add]
    exact Finset.sum_congr rfl fun v _ => by rw [ite_eq_left (ha v v.2), degree_apex ha, degree_other ha]
  rw [sum_split a, h3, Finset.sum_congr rfl fun u _ => h2 u, Finset.sum_add_distrib] at h1
  rw [RH]
  linarith

/-- The quadratic form of the adjacency matrix of `G`. -/
theorem form_adj {a : W} (ha : ∀ v, v ≠ a → G.Adj a v) (x : W → ℝ) :
    form (fun v w => if G.Adj v w then 1 else 0) x =
      form (sub G a) (fun v => x v) + 2 * x a * ∑ v : {v : W // v ≠ a}, x v := by
  rw [form, sum_split a]
  have h1 : (∑ w, x a * (if G.Adj a w then 1 else 0) * x w) = x a * ∑ v : {v : W // v ≠ a}, x v := by
    rw [sum_split a, ite_eq_right (G.loopless.irrefl a), Finset.mul_sum]
    simp only [mul_zero, zero_mul, zero_add]
    exact Finset.sum_congr rfl fun v _ => by rw [ite_eq_left (ha v v.2)]; ring
  have h2 : ∀ v : {v : W // v ≠ a}, (∑ w, x v * (if G.Adj v w then 1 else 0) * x w) =
      x v * x a + ∑ w, x v * sub G a v w * x w := fun v => by
    rw [sum_split a, ite_eq_left (ha v v.2).symm, mul_one]
    rfl
  rw [h1, Finset.sum_congr rfl fun v _ => h2 v, Finset.sum_add_distrib, ← Finset.sum_mul, form]
  ring

/-- **Theorem.** If the quadratic form of the adjacency matrix is at least `l |x|²` on a space of dimension two, then `l + √2` is at
most the Randić index. -/
theorem randic_ge_of_form {a : W} (ha : ∀ v, v ≠ a → G.Adj a v) (h3 : 3 ≤ Fintype.card W) {l : ℝ} (X : Fin 2 → W → ℝ)
    (hX : ∀ c : Fin 2 → ℝ, l * ∑ v, (∑ j, c j * X j v) ^ 2 ≤
      form (fun v w => if G.Adj v w then 1 else 0) fun v => ∑ j, c j * X j v)
    (hi : ∀ c : Fin 2 → ℝ, (∀ v, ∑ j, c j * X j v = 0) → c = 0) : l + √2 ≤ randic G := by
  have hcard : 2 ≤ Fintype.card {v : W // v ≠ a} := by
    have : Fintype.card {v : W // v ≠ a} = Fintype.card W - 1 := by simp
    omega
  have : Nonempty {v : W // v ≠ a} := Fintype.card_pos_iff.1 (by omega)
  rw [randic_eq_RH ha]
  rcases le_or_gt l 0 with hl | hl
  · refine le_trans ?_ (sqrt_card_le (sub_isAdj G a))
    have : √2 ≤ √(Fintype.card {v : W // v ≠ a} : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hcard)
    linarith
  refine cone_bound (sub_isAdj G a) hl ⟨fun j v => X j v, fun c => ?_, fun c hc => hi c ?_⟩
  · have h1 := hX c
    rw [form_adj ha, sum_split a] at h1
    rw [form_add]
    set S := ∑ v : {v : W // v ≠ a}, ∑ j, c j * X j v with hS
    set x0 := ∑ j, c j * X j a with hx0
    have h2 : 0 ≤ 1 / l * (S - l * x0) ^ 2 := by positivity
    have h4 : 1 / l * (S - l * x0) ^ 2 = 1 / l * S ^ 2 - 2 * x0 * S + l * x0 ^ 2 := by field_simp; ring
    linarith
  · have h1 := hX c
    rw [form_adj ha, sum_split a] at h1
    have h0 : ∀ v : {v : W // v ≠ a}, ∑ j, c j * X j v = 0 := hc
    have h2 : form (sub G a) (fun v : {v : W // v ≠ a} => ∑ j, c j * X j v) = 0 := by
      simp only [form, h0]; simp
    rw [h2] at h1
    simp only [h0] at h1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero, add_zero] at h1
    have h5 : (∑ j, c j * X j a) ^ 2 = 0 := by nlinarith [sq_nonneg (∑ j, c j * X j a)]
    intro v
    by_cases hv : v = a
    · rw [hv]; exact pow_eq_zero_iff two_ne_zero |>.1 h5
    · exact h0 ⟨v, hv⟩

/-- The second largest eigenvalue of the adjacency matrix. -/
noncomputable def lambda2 (G : SimpleGraph W) [DecidableRel G.Adj] (h : 1 < Fintype.card W) : ℝ :=
  (G.isHermitian_adjMatrix (R := ℝ)).eigenvalues₀ ⟨1, h⟩

/-- On the space spanned by the first two eigenvectors the form is at least `λ₂ |x|²`. -/
theorem exists_two (h : 1 < Fintype.card W) : ∃ X : Fin 2 → W → ℝ,
    (∀ c : Fin 2 → ℝ, lambda2 G h * ∑ v, (∑ j, c j * X j v) ^ 2 ≤
      form (fun v w => if G.Adj v w then 1 else 0) fun v => ∑ j, c j * X j v) ∧
    ∀ c : Fin 2 → ℝ, (∀ v, ∑ j, c j * X j v = 0) → c = 0 := by
  set hA := G.isHermitian_adjMatrix (R := ℝ) with hAdef
  set q := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card W)) with hq
  let i : Fin 2 → W := fun j => q ⟨j, by omega⟩
  have hi : Function.Injective i := fun j k h => by
    have := q.injective h
    simp only [Fin.mk.injEq] at this
    exact Fin.ext this
  have hev : ∀ j, lambda2 G h ≤ hA.eigenvalues (i j) := fun j => by
    have : hA.eigenvalues (i j) = hA.eigenvalues₀ ⟨j, by omega⟩ := by
      simp only [Matrix.IsHermitian.eigenvalues, i, hq, Equiv.symm_apply_apply]
    rw [this]
    refine hA.eigenvalues₀_antitone ?_
    rw [Fin.le_def]
    exact Nat.le_of_lt_succ j.2
  let u := hA.eigenvectorBasis
  have horth : ∀ j k, ∑ v, u (i j) v * u (i k) v = if j = k then 1 else 0 := fun j k => by
    have := orthonormal_iff_ite.1 u.orthonormal (i j) (i k)
    simp only [hi.eq_iff] at this
    rw [← this, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun v _ => by simp [mul_comm]
  have heig : ∀ j v, ∑ w, (if G.Adj v w then (1 : ℝ) else 0) * u (i j) w = hA.eigenvalues (i j) * u (i j) v := fun j v => by
    have := congrFun (hA.mulVec_eigenvectorBasis (i j)) v
    simpa [Matrix.mulVec, dotProduct, adjMatrix_apply] using this
  have hnorm : ∀ c : Fin 2 → ℝ, ∑ v, (∑ j, c j * u (i j) v) ^ 2 = c 0 ^ 2 + c 1 ^ 2 := fun c => by
    have h1 : ∀ v, (∑ j, c j * u (i j) v) ^ 2 = c 0 ^ 2 * (u (i 0) v * u (i 0) v) + 2 * (c 0 * c 1) * (u (i 0) v * u (i 1) v) +
        c 1 ^ 2 * (u (i 1) v * u (i 1) v) := fun v => by rw [Fin.sum_univ_two]; ring
    simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum, horth]
    simp
  refine ⟨fun j v => u (i j) v, fun c => ?_, fun c hc => ?_⟩
  · rw [hnorm]
    have h1 : form (fun v w => if G.Adj v w then 1 else 0) (fun v => ∑ j, c j * u (i j) v) =
        hA.eigenvalues (i 0) * c 0 ^ 2 + hA.eigenvalues (i 1) * c 1 ^ 2 := by
      have h2 : ∀ v, ∑ w, (∑ j, c j * u (i j) v) * (if G.Adj v w then (1 : ℝ) else 0) * (∑ j, c j * u (i j) w) =
          (∑ j, c j * u (i j) v) * (c 0 * (hA.eigenvalues (i 0) * u (i 0) v) + c 1 * (hA.eigenvalues (i 1) * u (i 1) v)) := by
        intro v
        rw [← heig, ← heig, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => by rw [Fin.sum_univ_two, Fin.sum_univ_two]; ring
      rw [form, Finset.sum_congr rfl fun v _ => h2 v]
      have h3 : ∀ v, (∑ j, c j * u (i j) v) * (c 0 * (hA.eigenvalues (i 0) * u (i 0) v) + c 1 * (hA.eigenvalues (i 1) * u (i 1) v)) =
          hA.eigenvalues (i 0) * c 0 ^ 2 * (u (i 0) v * u (i 0) v) +
          (hA.eigenvalues (i 0) + hA.eigenvalues (i 1)) * (c 0 * c 1) * (u (i 0) v * u (i 1) v) +
          hA.eigenvalues (i 1) * c 1 ^ 2 * (u (i 1) v * u (i 1) v) := fun v => by rw [Fin.sum_univ_two]; ring
      simp only [h3, Finset.sum_add_distrib, ← Finset.mul_sum, horth]
      simp
    rw [h1]
    have h2 := mul_le_mul_of_nonneg_right (hev 0) (sq_nonneg (c 0))
    have h3 := mul_le_mul_of_nonneg_right (hev 1) (sq_nonneg (c 1))
    linarith
  · have h1 := hnorm c
    simp only [hc] at h1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero] at h1
    have h2 : c 0 = 0 := by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)]
    have h3 : c 1 = 0 := by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)]
    ext j; fin_cases j <;> simp [h2, h3]

/-- **Theorem.** `λ₂ + √2 ≤ R` for every graph with at least three vertices and a vertex that is adjacent to all others. -/
theorem lambda2_add_sqrt_two_le {a : W} (ha : ∀ v, v ≠ a → G.Adj a v) (h3 : 3 ≤ Fintype.card W) :
    lambda2 G (by omega) + √2 ≤ randic G := by
  obtain ⟨X, hX, hi⟩ := exists_two (G := G) (by omega : 1 < Fintype.card W)
  exact randic_ge_of_form ha h3 X hX hi

end LambdaTwo
