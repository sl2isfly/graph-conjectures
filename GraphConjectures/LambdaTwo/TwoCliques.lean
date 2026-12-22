import GraphConjectures.LambdaTwo.Three

/-!
# Unions of at most two cliques
-/

open Finset

namespace LambdaTwo

variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → ℝ}

/-- `√p + √(1-p)` is at least `1 + (√2 - 1) r²` with `r = 2√(p(1-p))`. -/
theorem sqrt_add_ge {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p ^ 2 + q ^ 2 = 1) :
    1 + (√2 - 1) * (2 * (p * q)) ^ 2 ≤ p + q := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h1 : 1 ≤ √2 := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  set r := 2 * (p * q) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := by nlinarith [sq_nonneg (p - q)]
  refine (pow_le_pow_iff_left₀ (by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sq_nonneg r)]) (by positivity) two_ne_zero).1 ?_
  have h2 : (p + q) ^ 2 = 1 + r := by rw [hr]; linear_combination h
  rw [h2]
  have h3 : r ^ 2 ≤ r := by nlinarith
  have h4 : (r ^ 2) ^ 2 ≤ r := by nlinarith [sq_nonneg r]
  have h5 : 0 ≤ 2 * (√2 - 1) := by linarith
  have h6 := mul_le_mul_of_nonneg_left h3 h5
  have h7 := mul_le_mul_of_nonneg_left h4 (sq_nonneg (√2 - 1))
  nlinarith

theorem small_le {s k g : ℝ} (hs : s ^ 2 = 2) (h1 : 1 ≤ s) (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (hk : k ≤ g ^ 2 + 2 * g) (hg : 0 ≤ g) :
    (s - 1) * k ≤ g := by
  have h2 : (s - 1) ^ 2 = 1 - 2 * (s - 1) := by linear_combination hs
  have h3 : 0 ≤ (s - 1) * k := mul_nonneg (by linarith) hk0
  have h4 : (1 + (s - 1) * k) ^ 2 ≤ (1 + g) ^ 2 := by
    have h5 : (1 + (s - 1) * k) ^ 2 = 1 + 2 * (s - 1) * k + (s - 1) ^ 2 * k ^ 2 := by ring
    have h6 : k ^ 2 ≤ k := by nlinarith
    have h7 := mul_le_mul_of_nonneg_left h6 (sq_nonneg (s - 1))
    rw [h5]
    have h8 : (s - 1) ^ 2 * k = k - 2 * (s - 1) * k := by rw [h2]; ring
    linarith
  have := (pow_le_pow_iff_left₀ (by linarith) (by linarith) two_ne_zero).1 h4
  linarith

/-- The real inequality behind the case of two cliques with `a` and `c` vertices. -/
theorem two_cliques_real {a c l : ℝ} (ha : 1 ≤ a) (hc : 1 ≤ c) (hl : 0 < l) (hla : l ≤ a) (hlc : l ≤ c)
    (h : a * c ≤ (l + 1) ^ 2 * ((a - l) * (c - l))) :
    l + √2 ≤ (a - 1) / 2 + (c - 1) / 2 + √(a / (a + c)) + √(c / (a + c)) := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h1 : 1 ≤ √2 := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have h2 : √2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  obtain ⟨n, hn⟩ : ∃ n, n = (a + c) / 2 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (a - c) / 2 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = n - l - 1 := ⟨_, rfl⟩
  have ea : a = n + m := by rw [hn, hm]; ring
  have ec : c = n - m := by rw [hn, hm]; ring
  have el : l = n - g - 1 := by rw [hg]; ring
  have hn1 : 1 ≤ n := by rw [hn]; linarith
  have hgm1 : m ≤ g + 1 := by linarith
  have hgm2 : -m ≤ g + 1 := by linarith
  have hg1 : 0 ≤ g + 1 := by linarith
  have hM : 1 < n - g := by linarith
  have h3 : n ^ 2 - m ^ 2 ≤ (n - g) ^ 2 * ((g + 1) ^ 2 - m ^ 2) := by
    rw [ea, ec, el] at h; nlinarith
  -- `g ≥ 0`
  have hg0 : 0 ≤ g := by
    by_contra hc'
    have hc' := not_le.1 hc'
    have h4 : (n - g) * (g + 1) ≤ n - g ^ 2 := by nlinarith
    have h5 : 0 ≤ (n - g) * (g + 1) := mul_nonneg (by linarith) hg1
    have h6 : ((n - g) * (g + 1)) ^ 2 ≤ (n - g ^ 2) ^ 2 := pow_le_pow_left₀ h5 h4 2
    have h7 : 0 < g ^ 2 := by nlinarith
    have h8 : (n - g ^ 2) ^ 2 < n ^ 2 := by nlinarith
    have h10 : 1 ≤ (n - g) ^ 2 := by nlinarith
    have h9 : m ^ 2 ≤ (n - g) ^ 2 * m ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.2 h10) (sq_nonneg m)]
    have h11 : (n - g) ^ 2 * ((g + 1) ^ 2 - m ^ 2) = ((n - g) * (g + 1)) ^ 2 - (n - g) ^ 2 * m ^ 2 := by ring
    linarith
  -- `g² + 2g ≥ m²`
  have hgm : m ^ 2 ≤ g ^ 2 + 2 * g := by
    by_contra hc'
    have hc' := not_le.1 hc'
    have h4 : 0 < m ^ 2 - g ^ 2 - 2 * g := by linarith
    have h5 : 0 < ((n - g) + 1) * (m ^ 2 - g ^ 2 - 2 * g) := by positivity
    have h6 : 0 ≤ (n - g - 1) * g := mul_nonneg (by linarith) hg0
    nlinarith [mul_pos (sub_pos.2 hM) h5]
  -- the square roots
  have hac : 0 < a + c := by linarith
  have hp := Real.sq_sqrt (show 0 ≤ a / (a + c) by positivity)
  have hq := Real.sq_sqrt (show 0 ≤ c / (a + c) by positivity)
  have h4 := sqrt_add_ge (Real.sqrt_nonneg (a / (a + c))) (Real.sqrt_nonneg (c / (a + c))) (by rw [hp, hq]; field_simp)
  have h5 : (2 * (√(a / (a + c)) * √(c / (a + c)))) ^ 2 = 1 - m ^ 2 / n ^ 2 := by
    rw [mul_pow, mul_pow, hp, hq, ea, ec]
    have : n ≠ 0 := by positivity
    have h6 : n + m + (n - m) = 2 * n := by ring
    rw [h6]; field_simp; ring
  rw [h5] at h4
  -- `g ≥ (√2 - 1) m²/n²`
  have hn0 : 0 < n := by linarith
  have hmn : m ^ 2 / n ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    have h6 : |m| ≤ n := abs_le.2 ⟨by linarith, by linarith⟩
    rw [← sq_abs m]
    exact pow_le_pow_left₀ (abs_nonneg m) h6 2
  have hmm : m ^ 2 / n ^ 2 ≤ m ^ 2 := div_le_self (sq_nonneg m) (by nlinarith)
  have h6 := small_le hs h1 (show 0 ≤ m ^ 2 / n ^ 2 by positivity) hmn (hmm.trans hgm) hg0
  have h7 : l = (a - 1) / 2 + (c - 1) / 2 - g := by rw [ea, ec, el]; ring
  rw [h7]
  linarith

end LambdaTwo
