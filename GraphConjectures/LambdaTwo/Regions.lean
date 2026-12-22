import GraphConjectures.LambdaTwo.Real
import GraphConjectures.LambdaTwo.CellA0a
import GraphConjectures.LambdaTwo.CellA0b
import GraphConjectures.LambdaTwo.CellA1
import GraphConjectures.LambdaTwo.CellA2
import GraphConjectures.LambdaTwo.CellA3
import GraphConjectures.LambdaTwo.CellA4
import GraphConjectures.LambdaTwo.CellB1a
import GraphConjectures.LambdaTwo.CellB1b
import GraphConjectures.LambdaTwo.CellB2a
import GraphConjectures.LambdaTwo.CellB2b
import GraphConjectures.LambdaTwo.CellB2c
import GraphConjectures.LambdaTwo.CellB2d
import GraphConjectures.LambdaTwo.CellC1
import GraphConjectures.LambdaTwo.CellC2

/-!
# The regions

Every region of the parameters `(t, E, l)` is covered by one of the certificates. In each lemma the side conditions of
`Ctx.finish` are checked for the constants that belong to the region.
-/

namespace LambdaTwo

variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → ℝ} {l b E t : ℝ}

theorem Ctx.GR_nonneg (c : Ctx A l b E t) {ν : ℝ} (h0 : 0 ≤ ν) (h1 : ν ≤ 1 / 2) (h2 : ν ≤ 1 / 3 ∨ 5 ≤ Fintype.card V) :
    0 ≤ GR ν t E l := by
  have hl := c.hl
  exact (mul_nonneg (by positivity) c.hNx).trans (c.hG ν h0 h1 h2)

theorem Ctx.exists_X (c : Ctx A l b E t) : ∃ X, X * l = t * E :=
  ⟨t * E / l, div_mul_cancel₀ _ c.hl.ne'⟩

theorem le_of_mul {X l T a : ℝ} (hl : 0 < l) (hX : X * l = T) (h : a * l ≤ T) : a ≤ X :=
  le_of_mul_le_mul_right (by rw [hX]; exact h) hl

theorem ge_of_mul {X l T a : ℝ} (hl : 0 < l) (hX : X * l = T) (h : T ≤ a * l) : X ≤ a :=
  le_of_mul_le_mul_right (by rw [hX]; exact h) hl

variable [Nonempty V]

theorem Ctx.A0a (c : Ctx A l b E t) (ht2 : 1 / 2 ≤ t) (h1 : t ≤ 1) (hX0 : 1 * l ≤ t * E) (hX1 : t * E ≤ 4 * l) :
    l + √2 ≤ RH A := by
  obtain ⟨X, hX⟩ := c.exists_X
  have hx0 := le_of_mul c.hl hX hX0
  have hx1 := ge_of_mul c.hl hX hX1
  have hE1 := c.hE1
  have hl := c.hl
  have hsq := c.sq
  have hG := c.GR_nonneg (ν := 0) (by norm_num) (by norm_num) (Or.inl (by norm_num))
  have hP := CellA0a.cell (t' := t) (e' := E) (l' := l) (by linarith) (by linarith) (by linarith) (by linarith) hG (by linarith) (by linarith)
  refine c.finish (s := 1) (g0 := 707 / 1000) (X := X) (by norm_num) (by norm_num) (by norm_num) hX (by linarith) (by norm_num)
    (by linarith) (Or.inr ?_) ?_ ?_ ?_ (by norm_num) (by norm_num) (Or.inl (by norm_num)) hP
  · nlinarith [mul_nonneg (sub_nonneg.2 hx0) (sub_nonneg.2 hx1)]
  · exact w_A0 c.ht0 h1
  · rw [mul_zero]; positivity
  · linarith

theorem Ctx.A0b (c : Ctx A l b E t) (ht2 : 1 / 2 ≤ t) (h1 : t ≤ 1) (hX0 : 4 * l ≤ t * E) :
    l + √2 ≤ RH A := by
  obtain ⟨X, hX⟩ := c.exists_X
  have hx0 := le_of_mul c.hl hX hX0
  have hE1 := c.hE1
  have hl := c.hl
  have hsq := c.sq
  have hG := c.GR_nonneg (ν := 0) (by norm_num) (by norm_num) (Or.inl (by norm_num))
  have hP := CellA0b.cell (t' := t) (e' := E) (l' := l) (by linarith) (by linarith) (by linarith) (by linarith) hG (by linarith)
  refine c.finish (s := 1) (g0 := 707 / 1000) (X := X) (by norm_num) (by norm_num) (by norm_num) hX (by linarith) (by norm_num)
    (by linarith) (Or.inr ?_) ?_ ?_ ?_ (by norm_num) (by norm_num) (Or.inl (by norm_num)) hP
  · nlinarith
  · exact w_A0 c.ht0 h1
  · rw [mul_zero]; positivity
  · linarith

theorem Ctx.A1 (c : Ctx A l b E t) (h0 : 1 ≤ t) (h1 : t ≤ 19 / 10)
    (hν : 1 / 2 * (t - 1) ≤ 1 / 3 ∨ 5 ≤ Fintype.card V) (hX0 : 1 * l ≤ t * E) (hX1 : t * E ≤ (8 / 5) * l) :
    l + √2 ≤ RH A := by
  obtain ⟨X, hX⟩ := c.exists_X
  have hx0 := le_of_mul c.hl hX hX0
  have hx1 := ge_of_mul c.hl hX hX1
  have hE1 := c.hE1
  have hl := c.hl
  have hsq := c.sq
  have hG := c.GR_nonneg (ν := (1 / 2 * (t - 1))) (by linarith) (by linarith) hν
  have hP := CellA1.cell (t' := t) (e' := E) (l' := l) (by linarith) (by linarith) hG (by linarith) (by linarith) (by linarith)
  refine c.finish (s := 1) (g0 := 5129 / 10000) (X := X) (by norm_num) (by norm_num) (by norm_num) hX (by linarith) (by norm_num)
    (by linarith) (Or.inr ?_) ?_ ?_ ?_ (by linarith) (by linarith) hν hP
  · nlinarith [mul_nonneg (sub_nonneg.2 hx0) (sub_nonneg.2 hx1)]
  · exact w_A h0 (by linarith)
  · have := ai_bound (q := 7 / 5) (p := 1) (by norm_num) (by linarith [sqrt_two_bounds.1]) (by norm_num) c.ht0
    linarith
  · linarith

theorem Ctx.A2 (c : Ctx A l b E t) (h0 : 1 ≤ t) (h1 : t ≤ 19 / 10)
    (hν : 1 / 2 * (t - 1) ≤ 1 / 3 ∨ 5 ≤ Fintype.card V) (hX0 : (8 / 5) * l ≤ t * E) (hX1 : t * E ≤ 3 * l) :
    l + √2 ≤ RH A := by
  obtain ⟨X, hX⟩ := c.exists_X
  have hx0 := le_of_mul c.hl hX hX0
  have hx1 := ge_of_mul c.hl hX hX1
  have hE1 := c.hE1
  have hl := c.hl
  have hsq := c.sq
  have hG := c.GR_nonneg (ν := (1 / 2 * (t - 1))) (by linarith) (by linarith) hν
  have hP := CellA2.cell (t' := t) (e' := E) (l' := l) (by linarith) (by linarith) (by linarith) hG (by linarith) (by linarith) (by linarith) (by linarith)
  refine c.finish (s := 1) (g0 := 5129 / 10000) (X := X) (by norm_num) (by norm_num) (by norm_num) hX (by linarith) (by norm_num)
    (by linarith) (Or.inr ?_) ?_ ?_ ?_ (by linarith) (by linarith) hν hP
  · nlinarith [mul_nonneg (sub_nonneg.2 hx0) (sub_nonneg.2 hx1)]
  · exact w_A h0 (by linarith)
  · have := ai_bound (q := 7 / 5) (p := 1) (by norm_num) (by linarith [sqrt_two_bounds.1]) (by norm_num) c.ht0
    linarith
  · linarith

theorem Ctx.A3 (c : Ctx A l b E t) (h0 : 1 ≤ t) (h1 : t ≤ 19 / 10)
    (hν : 1 / 2 * (t - 1) ≤ 1 / 3 ∨ 5 ≤ Fintype.card V) (hT : 2 ≤ t * E) (hX0 : 3 * l ≤ t * E) (hX1 : t * E ≤ 6 * l) :
    l + √2 ≤ RH A := by
  obtain ⟨X, hX⟩ := c.exists_X
  have hx0 := le_of_mul c.hl hX hX0
  have hx1 := ge_of_mul c.hl hX hX1
  have hE1 := c.hE1
  have hl := c.hl
  have hsq := c.sq
  have hG := c.GR_nonneg (ν := (1 / 2 * (t - 1))) (by linarith) (by linarith) hν
  have hP := CellA3.cell (t' := t) (e' := E) (l' := l) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  refine c.finish (s := 1) (g0 := 5129 / 10000) (X := X) (by norm_num) (by norm_num) (by norm_num) hX (by linarith) (by norm_num)
    (by linarith) (Or.inr ?_) ?_ ?_ ?_ (by linarith) (by linarith) hν hP
  · nlinarith [mul_nonneg (sub_nonneg.2 hx0) (sub_nonneg.2 hx1)]
  · exact w_A h0 (by linarith)
  · have := ai_bound (q := 7 / 5) (p := 1) (by norm_num) (by linarith [sqrt_two_bounds.1]) (by norm_num) c.ht0
    linarith
  · linarith

theorem Ctx.A4 (c : Ctx A l b E t) (h0 : 1 ≤ t) (h1 : t ≤ 19 / 10)
    (hν : 1 / 2 * (t - 1) ≤ 1 / 3 ∨ 5 ≤ Fintype.card V) (hX0 : 6 * l ≤ t * E) :
    l + √2 ≤ RH A := by
  obtain ⟨X, hX⟩ := c.exists_X
  have hx0 := le_of_mul c.hl hX hX0
  have hE1 := c.hE1
  have hl := c.hl
  have hsq := c.sq
  have hG := c.GR_nonneg (ν := (1 / 2 * (t - 1))) (by linarith) (by linarith) hν
  have hP := CellA4.cell (t' := t) (e' := E) (l' := l) (by linarith) hG (by linarith) (by linarith) (by linarith) (by linarith)
  refine c.finish (s := 1) (g0 := 5129 / 10000) (X := X) (by norm_num) (by norm_num) (by norm_num) hX (by linarith) (by norm_num)
    (by linarith) (Or.inr ?_) ?_ ?_ ?_ (by linarith) (by linarith) hν hP
  · nlinarith
  · exact w_A h0 (by linarith)
  · have := ai_bound (q := 7 / 5) (p := 1) (by norm_num) (by linarith [sqrt_two_bounds.1]) (by norm_num) c.ht0
    linarith
  · linarith

theorem Ctx.B1a (c : Ctx A l b E t) (h5 : 5 ≤ Fintype.card V) (h0 : 19 / 10 ≤ t)
    (h1 : t ≤ 3) (hN : 2 * t * E ≤ 33) (hX0 : 1 * l ≤ t * E) (hX1 : t * E ≤ 2 * l) :
    l + √2 ≤ RH A := by
  obtain ⟨X, hX⟩ := c.exists_X
  have hx0 := le_of_mul c.hl hX hX0
  have hx1 := ge_of_mul c.hl hX hX1
  have hE1 := c.hE1
  have hl := c.hl
  have hsq := c.sq
  have hG := c.GR_nonneg (ν := (1 / 2)) (by norm_num) (by norm_num) (Or.inr h5)
  have hP := CellB1a.cell (t' := t) (e' := E) (l' := l) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hG (by linarith)
  refine c.finish (s := 4 / 3) (g0 := 408 / 1000) (X := X) (by norm_num) (by norm_num) (by norm_num) hX (by linarith) (by norm_num)
    (by linarith) (Or.inr ?_) ?_ ?_ ?_ (by norm_num) (by norm_num) (Or.inr h5) hP
  · nlinarith [mul_nonneg (sub_nonneg.2 hx0) (sub_nonneg.2 hx1)]
  · exact w_B (r1 := 433 / 250) (t1 := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h0 h1
  · have := ai_bound (q := 141 / 100) (p := 20 / 31) (by norm_num) sqrt_two_bounds.1 (by norm_num) c.ht0
    linarith
  · linarith

theorem Ctx.B1b (c : Ctx A l b E t) (h5 : 5 ≤ Fintype.card V) (h0 : 3 ≤ t)
    (h1 : t ≤ 6) (hN : 2 * t * E ≤ 33) (hX0 : 1 * l ≤ t * E) (hX1 : t * E ≤ 2 * l) :
    l + √2 ≤ RH A := by
  obtain ⟨X, hX⟩ := c.exists_X
  have hx0 := le_of_mul c.hl hX hX0
  have hx1 := ge_of_mul c.hl hX hX1
  have hE1 := c.hE1
  have hl := c.hl
  have hsq := c.sq
  have hG := c.GR_nonneg (ν := (1 / 2)) (by norm_num) (by norm_num) (Or.inr h5)
  have hP := CellB1b.cell (t' := t) (e' := E) (l' := l) (by linarith) hG (by linarith) (by linarith) (by linarith) (by linarith)
  refine c.finish (s := 4 / 3) (g0 := 2886 / 10000) (X := X) (by norm_num) (by norm_num) (by norm_num) hX (by linarith) (by norm_num)
    (by linarith) (Or.inr ?_) ?_ ?_ ?_ (by norm_num) (by norm_num) (Or.inr h5) hP
  · nlinarith [mul_nonneg (sub_nonneg.2 hx0) (sub_nonneg.2 hx1)]
  · exact w_B (r1 := 2449 / 1000) (t1 := 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h0 h1
  · have := ai_bound (q := 141 / 100) (p := 1000 / 2001) (by norm_num) sqrt_two_bounds.1 (by norm_num) c.ht0
    linarith
  · linarith

theorem Ctx.B2a (c : Ctx A l b E t) (h5 : 5 ≤ Fintype.card V) (h0 : 19 / 10 ≤ t)
    (h1 : t ≤ 5 / 2) (hN : 2 * t * E ≤ 33) (hX0 : 2 * l ≤ t * E) (hX1 : t * E ≤ (39 / 10) * l) :
    l + √2 ≤ RH A := by
  obtain ⟨X, hX⟩ := c.exists_X
  have hx0 := le_of_mul c.hl hX hX0
  have hx1 := ge_of_mul c.hl hX hX1
  have hE1 := c.hE1
  have hl := c.hl
  have hsq := c.sq
  have hG := c.GR_nonneg (ν := (1 / 2)) (by norm_num) (by norm_num) (Or.inr h5)
  have hP := CellB2a.cell (t' := t) (e' := E) (l' := l) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hG (by linarith)
  refine c.finish (s := 3 / 2) (g0 := 447 / 1000) (X := X) (by norm_num) (by norm_num) (by norm_num) hX (by linarith) (by norm_num)
    (by linarith) (Or.inr ?_) ?_ ?_ ?_ (by norm_num) (by norm_num) (Or.inr h5) hP
  · nlinarith [mul_nonneg (sub_nonneg.2 hx0) (sub_nonneg.2 hx1)]
  · exact w_B (r1 := 1581 / 1000) (t1 := 5 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h0 h1
  · have := ai_bound (q := 141 / 100) (p := 250 / 371) (by norm_num) sqrt_two_bounds.1 (by norm_num) c.ht0
    linarith
  · linarith

theorem Ctx.B2b (c : Ctx A l b E t) (h5 : 5 ≤ Fintype.card V) (h0 : 5 / 2 ≤ t)
    (h1 : t ≤ 4) (hN : 2 * t * E ≤ 24) (hX0 : 2 * l ≤ t * E) (hX1 : t * E ≤ (18 / 5) * l) :
    l + √2 ≤ RH A := by
  obtain ⟨X, hX⟩ := c.exists_X
  have hx0 := le_of_mul c.hl hX hX0
  have hx1 := ge_of_mul c.hl hX hX1
  have hE1 := c.hE1
  have hl := c.hl
  have hsq := c.sq
  have hG := c.GR_nonneg (ν := (1 / 2)) (by norm_num) (by norm_num) (Or.inr h5)
  have hP := CellB2b.cell (t' := t) (e' := E) (l' := l) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hG
  refine c.finish (s := 3 / 2) (g0 := 3535 / 10000) (X := X) (by norm_num) (by norm_num) (by norm_num) hX (by linarith) (by norm_num)
    (by linarith) (Or.inr ?_) ?_ ?_ ?_ (by norm_num) (by norm_num) (Or.inr h5) hP
  · nlinarith [mul_nonneg (sub_nonneg.2 hx0) (sub_nonneg.2 hx1)]
  · exact w_B (r1 := 2) (t1 := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h0 h1
  · have := ai_bound (q := 141 / 100) (p := 1000 / 1789) (by norm_num) sqrt_two_bounds.1 (by norm_num) c.ht0
    linarith
  · linarith

theorem Ctx.B2c (c : Ctx A l b E t) (h5 : 5 ≤ Fintype.card V) (h0 : 4 ≤ t)
    (h1 : t ≤ 6) (hN : 2 * t * E ≤ 24) (hX0 : 2 * l ≤ t * E) (hX1 : t * E ≤ (18 / 5) * l) :
    l + √2 ≤ RH A := by
  obtain ⟨X, hX⟩ := c.exists_X
  have hx0 := le_of_mul c.hl hX hX0
  have hx1 := ge_of_mul c.hl hX hX1
  have hE1 := c.hE1
  have hl := c.hl
  have hsq := c.sq
  have hG := c.GR_nonneg (ν := (1 / 2)) (by norm_num) (by norm_num) (Or.inr h5)
  have hP := CellB2c.cell (t' := t) (e' := E) (l' := l) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hG
  refine c.finish (s := 3 / 2) (g0 := 2886 / 10000) (X := X) (by norm_num) (by norm_num) (by norm_num) hX (by linarith) (by norm_num)
    (by linarith) (Or.inr ?_) ?_ ?_ ?_ (by norm_num) (by norm_num) (Or.inr h5) hP
  · nlinarith [mul_nonneg (sub_nonneg.2 hx0) (sub_nonneg.2 hx1)]
  · exact w_B (r1 := 2449 / 1000) (t1 := 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h0 h1
  · have := ai_bound (q := 141 / 100) (p := 1000 / 2237) (by norm_num) sqrt_two_bounds.1 (by norm_num) c.ht0
    linarith
  · linarith

theorem Ctx.B2d (c : Ctx A l b E t) (h5 : 5 ≤ Fintype.card V) (h0 : 6 ≤ t)
    (h1 : t ≤ 12) (hN : 2 * t * E ≤ 24) (hX0 : 2 * l ≤ t * E) (hX1 : t * E ≤ (18 / 5) * l) :
    l + √2 ≤ RH A := by
  obtain ⟨X, hX⟩ := c.exists_X
  have hx0 := le_of_mul c.hl hX hX0
  have hx1 := ge_of_mul c.hl hX hX1
  have hE1 := c.hE1
  have hl := c.hl
  have hsq := c.sq
  have hG := c.GR_nonneg (ν := (1 / 2)) (by norm_num) (by norm_num) (Or.inr h5)
  have hP := CellB2d.cell (t' := t) (e' := E) (l' := l) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hG
  refine c.finish (s := 3 / 2) (g0 := 2041 / 10000) (X := X) (by norm_num) (by norm_num) (by norm_num) hX (by linarith) (by norm_num)
    (by linarith) (Or.inr ?_) ?_ ?_ ?_ (by norm_num) (by norm_num) (Or.inr h5) hP
  · nlinarith [mul_nonneg (sub_nonneg.2 hx0) (sub_nonneg.2 hx1)]
  · exact w_B (r1 := 433 / 125) (t1 := 12) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h0 h1
  · have := ai_bound (q := 141 / 100) (p := 1000 / 2829) (by norm_num) sqrt_two_bounds.1 (by norm_num) c.ht0
    linarith
  · linarith

theorem Ctx.C1 (c : Ctx A l b E t) (h5 : 5 ≤ Fintype.card V) (h0 : 19 / 10 ≤ t) (hN : 33 ≤ 2 * t * E) : l + √2 ≤ RH A := by
  have hE1 := c.hE1
  have hl := c.hl
  have hsq := c.sq
  obtain ⟨τ, hτ⟩ : ∃ τ, l * τ = 2 * t * E := ⟨2 * t * E / l, mul_div_cancel₀ _ hl.ne'⟩
  have h1 := mul_le_mul_of_nonneg_right h0 (show 0 ≤ E by linarith)
  exact c.sparse h5 hτ (CellC1.cell (by linarith) (by linarith) (by linarith) (by linarith) hl.le)

theorem Ctx.C2 (c : Ctx A l b E t) (h5 : 5 ≤ Fintype.card V) (h0 : 5 / 2 ≤ t) (hN : 24 ≤ 2 * t * E) (hN' : 2 * t * E ≤ 33) :
    l + √2 ≤ RH A := by
  have hE1 := c.hE1
  have hl := c.hl
  have hsq := c.sq
  obtain ⟨τ, hτ⟩ : ∃ τ, l * τ = 2 * t * E := ⟨2 * t * E / l, mul_div_cancel₀ _ hl.ne'⟩
  have h1 := mul_le_mul_of_nonneg_right h0 (show 0 ≤ E by linarith)
  exact c.sparse h5 hτ (CellC2.cell (by linarith) hl.le (by linarith) (by linarith) (by linarith) (by linarith))

end LambdaTwo
