import GraphConjectures.Bound44.Facts

/-! From the polynomial inequalities to a bound for one neighbour `w` of the central vertex `u`.
`x`, `b` are the degrees of `u`, `w`; `M` is the average degree of the neighbours of `u`; `S` is the
sum of the degrees of the neighbours of `w`; `z` is the (normalised) entry of `w`. -/

namespace Bound44

/-- What is known about a neighbour of degree `b ≥ 2` of the central vertex. -/
structure Nbr (h x b M S z : ℝ) : Prop where
  b2 : 2 ≤ b
  bq : b + 1 ≤ 2 * h
  hS : x + b - 1 ≤ S
  hE : S * M < b * Phi h x b
  hz : z ≤ b - 1
  alt : (2 * h - b) * z ≤ S - b ∨
    (S < Phi h 1 b ∧ 4 * h * ((2 * h - b) * z) ≤ (2 * h - 1) * (2 * S - b) ∧
      ((((2 * h - 1) * (2 * h - b) - 1) * z ≤ (2 * h - 1) * (S - b) ∧
          4 * h * (((2 * h - 1) * (2 * h - b) - 1) * z) ≤ (2 * h - 1) ^ 2 * (2 * S - b - 1) ∧
          (b = 2 → S = x + 1)) ∨
        (4 * h * (((2 * h - 1) * (2 * h - b) - 2) * z) ≤ (2 * h - 1) ^ 2 * (2 * S - b - 2) ∧
          3 ≤ b)))

variable {h x b M S z A L : ℝ}

theorem goal_N (hh : 0 < h) (hx : 0 < x) (hM : 0 < M) (hR : 0 < 2 * h - b)
    (hz : (2 * h - b) * z ≤ S - b) (hE : S * M < b * Phi h x b)
    (f : 4 * h * x * (b * (Phi h x b - M)) ≤ (2 * h - b) * (b * A + L * (b - M))) :
    4 * h * x * (M * z) < b * A + L * (b - M) := by
  have p : 0 < 4 * h * x := by positivity
  have h1 := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 4 * h * x * M)
  have h2 := mul_lt_mul_of_pos_left hE p
  have h3 : (2 * h - b) * (4 * h * x * (M * z)) < (2 * h - b) * (b * A + L * (b - M)) := by linarith
  exact lt_of_mul_lt_mul_left h3 hR.le

theorem goal_K (hh : 1 < 2 * h) (hx : 0 < x) (hM : 0 < M) (hR : 0 < 2 * h - b)
    (hz : 4 * h * ((2 * h - b) * z) ≤ (2 * h - 1) * (2 * S - b)) (hE : S * M < b * Phi h x b)
    (f : (2 * h - 1) * x * (b * (2 * Phi h x b - M)) ≤ (2 * h - b) * (b * A + L * (b - M))) :
    4 * h * x * (M * z) < b * A + L * (b - M) := by
  have p : 0 < 2 * ((2 * h - 1) * x) := by
    have : 0 < 2 * h - 1 := by linarith
    positivity
  have h1 := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ x * M)
  have h2 := mul_lt_mul_of_pos_left hE p
  have h3 : (2 * h - b) * (4 * h * x * (M * z)) < (2 * h - b) * (b * A + L * (b - M)) := by linarith
  exact lt_of_mul_lt_mul_left h3 hR.le

/-- For a neighbour with a leaf: `S < Φ(1,b)` and `S M < b Φ(x,b)` are combined. -/
theorem goal_L0 (hh : 1 < 2 * h) (hx : 0 < x) (hM : 0 < M) (hb : 0 < b) (hbS : b ≤ S)
    (hR : 0 < 2 * h - b)
    (hz : 4 * h * ((2 * h - b) * z) ≤ (2 * h - 1) * (2 * S - b)) (hE : S * M < b * Phi h x b)
    (hS2 : S < Phi h 1 b)
    (f : 2 * (2 * h - 1) * x * Phi h x b * (2 * Phi h 1 b - b) ≤ 2 * A * (2 * h - b) * Phi h 1 b) :
    4 * h * x * (M * z) < b * A := by
  set P := Phi h x b
  set Q := Phi h 1 b
  have hc : 0 < 2 * h - 1 := by linarith
  have hQ : 0 < Q := by linarith
  have h1 := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ Q * (x * M))
  have h2 := mul_lt_mul_of_pos_left hS2 (by positivity : 0 < (2 * h - 1) * x * b * M)
  have h3 := mul_lt_mul_of_pos_left hE
    (by have : 0 < 2 * Q - b := by linarith
        positivity : 0 < (2 * h - 1) * x * (2 * Q - b))
  have h4 := mul_le_mul_of_nonneg_left f hb.le
  have h5 : (Q * (2 * h - b)) * (4 * h * x * (M * z)) < (Q * (2 * h - b)) * (b * A) := by linarith
  exact lt_of_mul_lt_mul_left h5 (by positivity)

/-- The case `b = x` when `M` is large. -/
theorem goal_C3 (h3 : 3 ≤ h) (hhx : h ≤ x) (hM : 0 < M) (hR : 0 < 2 * h - x)
    (hxS : 2 * x - 1 ≤ S)
    (hz : 4 * h * ((2 * h - x) * z) ≤ (2 * h - 1) * (2 * S - x)) (hE : S * M < x * Phi h x x)
    (hS2 : S < Phi h 1 x)
    (f : 2 * (2 * h - 1) * x * Phi h x x * (2 * Phi h 1 x - x) ≤
      2 * A * (2 * h - x) * Phi h 1 x + 2 * h * x * (2 * h - x) * (x - 1)) :
    4 * h * x * (M * z) < x * A + -(h * x) * (x - M) := by
  have e : Phi h x x = Phi h 1 x + (x - 1) := by unfold Phi; ring
  set P := Phi h x x
  set Q := Phi h 1 x
  have hx : 0 < x := by linarith
  have hh : 0 < h := by linarith
  have hc : 0 < 2 * h - 1 := by linarith
  have hQ : 0 < Q := by linarith
  have h1 := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ Q * (x * M))
  have h2 := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hS2 hM)
    (by positivity : 0 < x * ((2 * h - x) * h + (2 * h - 1) * x))
  have w2 : 0 ≤ 2 * (2 * h - 1) * Q - (2 * h - x) * h - (2 * h - 1) * x := by
    have : (2 * h - 1) * (2 * x - 1) ≤ (2 * h - 1) * Q :=
      mul_le_mul_of_nonneg_left (by linarith) hc.le
    nlinarith
  have h3' := mul_le_mul_of_nonneg_left hE.le (mul_nonneg hx.le w2)
  have h4 := mul_le_mul_of_nonneg_left f hx.le
  have e' : (2 * h - x) * h * x * x * P = (2 * h - x) * h * x * x * (Q + (x - 1)) := by rw [e]
  have h5 : (Q * (2 * h - x)) * (4 * h * x * (M * z)) <
      (Q * (2 * h - x)) * (x * A + -(h * x) * (x - M)) := by linarith
  exact lt_of_mul_lt_mul_left h5 (by positivity)

theorem goal_SS (hh : 1 < 2 * h) (hx : 0 < x) (hR : 0 < 2 * h - b)
    (hz : 4 * h * ((2 * h - b) * z) ≤ (2 * h - 1) * (2 * S - b)) (hS2 : S < Phi h 1 b)
    (f : (2 * h - 1) * x * (2 * Phi h 1 b - b) ≤ (A - h * x) * (2 * h - b)) :
    4 * h * x * z < A - h * x := by
  have hc : 0 < 2 * h - 1 := by linarith
  have h1 := mul_le_mul_of_nonneg_left hz hx.le
  have h2 := mul_lt_mul_of_pos_left hS2 (by positivity : 0 < 2 * ((2 * h - 1) * x))
  have h3 : (2 * h - b) * (4 * h * x * z) < (2 * h - b) * (A - h * x) := by linarith
  exact lt_of_mul_lt_mul_left h3 hR.le

/-- A neighbour of degree `b = x - 1` with at least two leaves (`t = 2`), general form. -/
theorem goal_B32 (hh : 1 < 2 * h) (hx : 0 < x) (hM : 0 < M) (hA : 0 < A) (hb : 0 < b)
    (hD : 0 < (2 * h - 1) * (2 * h - b) - 2)
    (hz : 4 * h * (((2 * h - 1) * (2 * h - b) - 2) * z) ≤ (2 * h - 1) ^ 2 * (2 * S - b - 2))
    (hE : S * M < b * Phi h x b) (hS2 : S < Phi h x b)
    (f : (2 * h - 1) ^ 2 * x * (2 * Phi h x b - (b + 2)) ≤ A * ((2 * h - 1) * (2 * h - b) - 2)) :
    4 * h * x * (M * z) < b * A := by
  have hc : 0 < 2 * h - 1 := by linarith
  set D := (2 * h - 1) * (2 * h - b) - 2
  set P := Phi h x b
  rcases le_total b M with hbM | hbM
  · have h1 := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ x * M)
    have h2 := mul_lt_mul_of_pos_left hE (by positivity : 0 < 2 * ((2 * h - 1) ^ 2 * x))
    have h3 := mul_le_mul_of_nonneg_left hbM
      (by positivity : 0 ≤ (2 * h - 1) ^ 2 * x * (b + 2))
    have h4 := mul_le_mul_of_nonneg_left f hb.le
    have h5 : D * (4 * h * x * (M * z)) < D * (b * A) := by linarith
    exact lt_of_mul_lt_mul_left h5 hD.le
  · have h1 := mul_le_mul_of_nonneg_left hz hx.le
    have h2 := mul_lt_mul_of_pos_left hS2 (by positivity : 0 < 2 * ((2 * h - 1) ^ 2 * x))
    have h5 : D * (4 * h * x * z) < D * A := by linarith
    have h6 := lt_of_mul_lt_mul_left h5 hD.le
    have h7 := mul_lt_mul_of_pos_left h6 hM
    have h8 := mul_le_mul_of_nonneg_right hbM hA.le
    linarith

/-- A neighbour of degree `b = x - 1` with exactly one leaf. -/
theorem goal_B31 {m : ℝ} (hh : 1 < 2 * h) (hx : 0 < x) (hM : 0 < M) (hA : 0 < A) (hb : 0 < b)
    (hD : 0 < (2 * h - 1) * (2 * h - b) - 1) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (hz1 : ((2 * h - 1) * (2 * h - b) - 1) * z ≤ (2 * h - 1) * (S - b))
    (hz2 : 4 * h * (((2 * h - 1) * (2 * h - b) - 1) * z) ≤ (2 * h - 1) ^ 2 * (2 * S - b - 1))
    (hE : S * M < b * Phi h x b) (hS2 : S < Phi h x b)
    (f : m * (4 * h * x * (2 * h - 1) * (Phi h x b - b)) +
        (1 - m) * ((2 * h - 1) ^ 2 * x * (2 * Phi h x b - (b + 1))) ≤
      A * ((2 * h - 1) * (2 * h - b) - 1)) :
    4 * h * x * (M * z) < b * A := by
  have hc : 0 < 2 * h - 1 := by linarith
  have hh0 : 0 < h := by linarith
  set D := (2 * h - 1) * (2 * h - b) - 1
  set P := Phi h x b
  have hm' : 0 ≤ 1 - m := by linarith
  have hsl : 0 < m * (4 * h * x * (2 * h - 1)) + (1 - m) * (2 * ((2 * h - 1) ^ 2 * x)) := by
    have k1 : 0 < 4 * h * x * (2 * h - 1) := by positivity
    have k2 : 0 < 2 * ((2 * h - 1) ^ 2 * x) := by positivity
    rcases hm0.eq_or_lt with h0 | h0
    · rw [← h0]; linarith
    · have := mul_pos h0 k1
      have := mul_nonneg hm' k2.le
      linarith
  -- the convex combination of the two bounds
  have hz : 4 * h * x * (D * z) ≤ m * (4 * h * x * (2 * h - 1) * (S - b)) +
      (1 - m) * ((2 * h - 1) ^ 2 * x * (2 * S - b - 1)) := by
    have k1 := mul_le_mul_of_nonneg_left hz1 (by positivity : 0 ≤ m * (4 * h * x))
    have k2 := mul_le_mul_of_nonneg_left hz2 (by positivity : 0 ≤ (1 - m) * x)
    linarith
  rcases le_total b M with hbM | hbM
  · have h1 := mul_le_mul_of_nonneg_left hz hM.le
    have h2 := mul_lt_mul_of_pos_left hE hsl
    have h3 := mul_le_mul_of_nonneg_left hbM
      (by positivity : 0 ≤ m * (4 * h * x * (2 * h - 1) * b) + (1 - m) * ((2 * h - 1) ^ 2 * x * (b + 1)))
    have h4 := mul_le_mul_of_nonneg_left f hb.le
    have h5 : D * (4 * h * x * (M * z)) < D * (b * A) := by linarith
    exact lt_of_mul_lt_mul_left h5 hD.le
  · have h2 := mul_lt_mul_of_pos_left hS2 hsl
    have h5 : D * (4 * h * x * z) < D * A := by linarith
    have h6 := lt_of_mul_lt_mul_left h5 hD.le
    have h7 := mul_lt_mul_of_pos_left h6 hM
    have h8 := mul_le_mul_of_nonneg_right hbM hA.le
    linarith

/-! ### The third regime: the target is `4 h x M² z < T`, `T = b A M + Λ 4 h² x (b - M)` -/

variable {T : ℝ}

theorem goal_AN {Λ : ℝ} (hh : 0 < h) (hx : 0 < x) (hM : 0 < M) (hR : 0 < 2 * h - b)
    (hz : (2 * h - b) * z ≤ S - b) (hE : S * M < b * Phi h x b)
    (f : 4 * h * x * ((b - M) * (b * M - Λ * (h * (2 * h - b)))) ≤
      b * M * (A * (2 * h - b) - 4 * h * x * (Phi h x b - b))) :
    4 * h * x * (M ^ 2 * z) < b * A * M + Λ * (4 * h ^ 2 * x * (b - M)) := by
  have h1 := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 4 * h * x * M ^ 2)
  have h2 := mul_lt_mul_of_pos_left hE (by positivity : 0 < 4 * h * x * M)
  have h3 : (2 * h - b) * (4 * h * x * (M ^ 2 * z)) <
      (2 * h - b) * (b * A * M + Λ * (4 * h ^ 2 * x * (b - M))) := by linarith
  exact lt_of_mul_lt_mul_left h3 hR.le

theorem goal_A4 {Λ : ℝ} (hh : 1 < 2 * h) (hx : 0 < x) (hM : 0 < M) (hR : 0 < 2 * h - b)
    (hz : 4 * h * ((2 * h - b) * z) ≤ (2 * h - 1) * (2 * S - b)) (hE : S * M < b * Phi h x b)
    (f : (2 * h - 1) * x * (2 * Phi h x b - M) * (b * M) ≤
      b * M * A * (2 * h - b) + Λ * (4 * h ^ 2 * x * (2 * h - b) * (b - M))) :
    4 * h * x * (M ^ 2 * z) < b * A * M + Λ * (4 * h ^ 2 * x * (b - M)) := by
  have hc : 0 < 2 * h - 1 := by linarith
  have h1 := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ x * M ^ 2)
  have h2 := mul_lt_mul_of_pos_left hE (by positivity : 0 < 2 * ((2 * h - 1) * x * M))
  have h3 : (2 * h - b) * (4 * h * x * (M ^ 2 * z)) <
      (2 * h - b) * (b * A * M + Λ * (4 * h ^ 2 * x * (b - M))) := by linarith
  exact lt_of_mul_lt_mul_left h3 hR.le

theorem goal_A32 (hh : 1 < 2 * h) (hx : 0 < x) (hM : 0 < M)
    (hD : 0 < (2 * h - 1) * (2 * h - b) - 2)
    (hz : 4 * h * (((2 * h - 1) * (2 * h - b) - 2) * z) ≤ (2 * h - 1) ^ 2 * (2 * S - b - 2))
    (hE : S * M < b * Phi h x b) (hS2 : S < Phi h x b)
    (f1 : b ≤ M → x * (2 * h - 1) ^ 2 * M * (2 * b * Phi h x b - M * (b + 2)) ≤
      T * ((2 * h - 1) * (2 * h - b) - 2))
    (f2 : M ≤ b → x * (2 * h - 1) ^ 2 * M ^ 2 * (2 * Phi h x b - (b + 2)) ≤
      T * ((2 * h - 1) * (2 * h - b) - 2)) :
    4 * h * x * (M ^ 2 * z) < T := by
  have hc : 0 < 2 * h - 1 := by linarith
  set D := (2 * h - 1) * (2 * h - b) - 2
  have h1 := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ x * M ^ 2)
  have h5 : D * (4 * h * x * (M ^ 2 * z)) < D * T := by
    rcases le_total b M with hbM | hbM
    · have f := f1 hbM
      have h2 := mul_lt_mul_of_pos_left hE (by positivity : 0 < 2 * ((2 * h - 1) ^ 2 * x * M))
      linarith
    · have f := f2 hbM
      have h2 := mul_lt_mul_of_pos_left hS2 (by positivity : 0 < 2 * ((2 * h - 1) ^ 2 * x * M ^ 2))
      linarith
  exact lt_of_mul_lt_mul_left h5 hD.le

theorem goal_A31 {m : ℝ} (hh : 1 < 2 * h) (hx : 0 < x) (hM : 0 < M)
    (hD : 0 < (2 * h - 1) * (2 * h - b) - 1) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (hz1 : ((2 * h - 1) * (2 * h - b) - 1) * z ≤ (2 * h - 1) * (S - b))
    (hz2 : 4 * h * (((2 * h - 1) * (2 * h - b) - 1) * z) ≤ (2 * h - 1) ^ 2 * (2 * S - b - 1))
    (hE : S * M < b * Phi h x b) (hS2 : S < Phi h x b)
    (f1 : b ≤ M → m * (4 * h * x * (2 * h - 1) * M * (b * Phi h x b - M * b)) +
        (1 - m) * (x * (2 * h - 1) ^ 2 * M * (2 * b * Phi h x b - M * (b + 1))) ≤
      T * ((2 * h - 1) * (2 * h - b) - 1))
    (f2 : M ≤ b → m * (4 * h * x * (2 * h - 1) * M ^ 2 * (Phi h x b - b)) +
        (1 - m) * (x * (2 * h - 1) ^ 2 * M ^ 2 * (2 * Phi h x b - (b + 1))) ≤
      T * ((2 * h - 1) * (2 * h - b) - 1)) :
    4 * h * x * (M ^ 2 * z) < T := by
  have hc : 0 < 2 * h - 1 := by linarith
  have hh0 : 0 < h := by linarith
  set D := (2 * h - 1) * (2 * h - b) - 1
  have hm' : 0 ≤ 1 - m := by linarith
  have hsl : 0 < m * (4 * h * x * (2 * h - 1)) + (1 - m) * (2 * ((2 * h - 1) ^ 2 * x)) := by
    have k1 : 0 < 4 * h * x * (2 * h - 1) := by positivity
    have k2 : 0 < 2 * ((2 * h - 1) ^ 2 * x) := by positivity
    rcases hm0.eq_or_lt with h0 | h0
    · rw [← h0]; linarith
    · have := mul_pos h0 k1
      have := mul_nonneg hm' k2.le
      linarith
  have hz : 4 * h * x * (D * z) ≤ m * (4 * h * x * (2 * h - 1) * (S - b)) +
      (1 - m) * ((2 * h - 1) ^ 2 * x * (2 * S - b - 1)) := by
    have k1 := mul_le_mul_of_nonneg_left hz1 (by positivity : 0 ≤ m * (4 * h * x))
    have k2 := mul_le_mul_of_nonneg_left hz2 (by positivity : 0 ≤ (1 - m) * x)
    linarith
  have h1 := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ M ^ 2)
  have h5 : D * (4 * h * x * (M ^ 2 * z)) < D * T := by
    rcases le_total b M with hbM | hbM
    · have f := f1 hbM
      have h2 := mul_lt_mul_of_pos_left hE (mul_pos hsl hM)
      linarith
    · have f := f2 hbM
      have h2 := mul_lt_mul_of_pos_left hS2 (mul_pos hsl (by positivity : 0 < M ^ 2))
      linarith
  exact lt_of_mul_lt_mul_left h5 hD.le

end Bound44
