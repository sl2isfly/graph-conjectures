import GraphConjectures.LambdaTwo.TwoCliquesGraph
import GraphConjectures.LambdaTwo.Model

/-!
# From the polynomial inequalities to the Randić index
-/

open Finset

namespace LambdaTwo

theorem sqrt_two_bounds : (141 / 100 : ℝ) ≤ √2 ∧ √2 ≤ 17 / 12 := by
  constructor
  · exact Real.le_sqrt_of_sq_le (by norm_num)
  · rw [Real.sqrt_le_left (by norm_num)]; norm_num

theorem quad_nonneg {α K Y z : ℝ} (hα : 0 ≤ α) (hK : 0 ≤ K) (h : Y ≤ 0 ∨ Y ^ 2 ≤ 16 * α * K) (hz : 0 < z) :
    0 ≤ 2 * K * z ^ 2 - Y * z + 2 * α := by
  rcases h with h | h
  · have : 0 ≤ -Y * z := mul_nonneg (by linarith) hz.le
    have : 0 ≤ 2 * K * z ^ 2 := by positivity
    linarith
  · rcases hK.lt_or_eq with hK | hK
    · have h1 : 0 ≤ 8 * K * (2 * K * z ^ 2 - Y * z + 2 * α) := by nlinarith [sq_nonneg (4 * K * z - Y)]
      exact (mul_nonneg_iff_of_pos_left (by positivity)).1 h1
    · rw [← hK] at h ⊢
      have : Y = 0 := by nlinarith [sq_nonneg Y]
      rw [this]; linarith

theorem ai_le {p w : ℝ} (hp : 0 ≤ p) (hw : 0 < w) : 3 / 2 * p - 1 / 2 * p ^ 3 * w ^ 2 ≤ 1 / w := by
  rw [le_div_iff₀ hw]
  nlinarith [mul_nonneg (sq_nonneg (p * w - 1)) (show 0 ≤ p * w + 2 by positivity)]

theorem ai_bound {q p t : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ √2) (hp : 0 ≤ p) (ht : 0 < t) :
    q * (3 / 2 * p - 1 / 2 * p ^ 3 * t) ≤ √2 / √t := by
  have hw : 0 < √t := Real.sqrt_pos.2 ht
  have h1 := ai_le hp hw
  rw [Real.sq_sqrt ht.le] at h1
  calc q * (3 / 2 * p - 1 / 2 * p ^ 3 * t) ≤ q * (1 / √t) := mul_le_mul_of_nonneg_left h1 hq0
    _ ≤ √2 * (1 / √t) := mul_le_mul_of_nonneg_right hq (by positivity)
    _ = _ := by ring

theorem w_A {t : ℝ} (h1 : 1 ≤ t) (h2 : t ≤ 5) : 7 / 5 * (1 / 8 * (3 + 6 * t - t * t) - 1) ≤ √2 * (√t - 1) := by
  have hq := sqrt_two_bounds.1
  have hw : 1 ≤ √t := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt h1
  have hs := Real.sq_sqrt (show 0 ≤ t by linarith)
  set w := √t with hw'
  have h3 : 1 / 8 * (3 + 6 * t - t * t) ≤ w := by
    rw [← hs]
    nlinarith [mul_nonneg (pow_nonneg (sub_nonneg.2 hw) 3) (show 0 ≤ w + 3 by linarith)]
  have h4 : 0 ≤ 1 / 8 * (3 + 6 * t - t * t) - 1 := by nlinarith
  calc 7 / 5 * (1 / 8 * (3 + 6 * t - t * t) - 1) ≤ √2 * (1 / 8 * (3 + 6 * t - t * t) - 1) :=
        mul_le_mul_of_nonneg_right (by linarith) h4
    _ ≤ √2 * (w - 1) := mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg 2)

theorem w_A0 {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) : 17 / 12 * (1 / 2 * (3 * t - t * t) - 1) ≤ √2 * (√t - 1) := by
  have hq := sqrt_two_bounds.2
  have hw : √t ≤ 1 := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt h1
  have hs := Real.sq_sqrt h0.le
  have hw0 : 0 < √t := Real.sqrt_pos.2 h0
  set w := √t with hw'
  have h3 : 1 / 2 * (3 * t - t * t) ≤ w := by
    rw [← hs]
    nlinarith [mul_nonneg hw0.le (mul_nonneg (sq_nonneg (w - 1)) (show 0 ≤ w + 2 by linarith))]
  nlinarith

theorem w_B {r0 r1 t0 t1 sl t : ℝ} (h1 : 1 ≤ r0) (h2 : r0 ≤ r1) (h3 : r0 ^ 2 ≤ t0) (h4 : r1 ^ 2 ≤ t1) (h01 : t0 < t1)
    (hsl : sl * (t1 - t0) = r1 - r0) (ht0 : t0 ≤ t) (ht1 : t ≤ t1) :
    141 / 100 * (r0 + sl * (t - t0) - 1) ≤ √2 * (√t - 1) := by
  have hq := sqrt_two_bounds.1
  have h10 : 0 < t1 - t0 := by linarith
  have hsl0 : 0 ≤ sl := by
    by_contra h; push Not at h
    have := mul_neg_of_neg_of_pos h h10; linarith
  have h5 : 0 ≤ sl * (t - t0) := mul_nonneg hsl0 (by linarith)
  have h6 : r0 + sl * (t - t0) ≤ √t := by
    refine Real.le_sqrt_of_sq_le ?_
    have h7 : (t1 - t0) * (r0 + sl * (t - t0)) = (t1 - t) * r0 + (t - t0) * r1 := by linear_combination (t - t0) * hsl
    have h8 : (t1 - t0) * (r0 + sl * (t - t0)) ^ 2 ≤ (t1 - t) * r0 ^ 2 + (t - t0) * r1 ^ 2 := by
      have h9 : (t1 - t0) * ((t1 - t) * r0 ^ 2 + (t - t0) * r1 ^ 2 - (t1 - t0) * (r0 + sl * (t - t0)) ^ 2) =
          (t1 - t) * (t - t0) * (r1 - r0) ^ 2 := by
        have : (t1 - t0) * ((t1 - t0) * (r0 + sl * (t - t0)) ^ 2) = ((t1 - t) * r0 + (t - t0) * r1) ^ 2 := by rw [← h7]; ring
        linear_combination -this
      have h11 : 0 ≤ (t1 - t) * (t - t0) * (r1 - r0) ^ 2 :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
      rw [← h9] at h11
      linarith [(mul_nonneg_iff_of_pos_left h10).1 h11]
    have h9 : (t1 - t0) * (r0 + sl * (t - t0)) ^ 2 ≤ (t1 - t0) * t := by
      have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ t1 - t by linarith)
      have := mul_le_mul_of_nonneg_left h4 (show 0 ≤ t - t0 by linarith)
      linarith
    exact le_of_mul_le_mul_left h9 h10
  calc 141 / 100 * (r0 + sl * (t - t0) - 1) ≤ √2 * (r0 + sl * (t - t0) - 1) :=
        mul_le_mul_of_nonneg_right hq (by linarith)
    _ ≤ √2 * (√t - 1) := mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg 2)

variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → ℝ}

/-- What is known about the real parameters: `b` is the largest eigenvalue of `A + 1/l`, `E = b - N/l + 1` and `N = 2 t E`. -/
structure Ctx (A : V → V → ℝ) (l b E t : ℝ) : Prop where
  adj : IsAdj A
  hl : 0 < l
  hE1 : 1 ≤ E
  hb : ∀ x : V → ℝ, form (fun v w => A v w + 1 / l) x ≤ b * ∑ v, x v ^ 2
  hE : E = b - (Fintype.card V : ℝ) / l + 1
  ht : (Fintype.card V : ℝ) = 2 * t * E
  ht0 : 0 < t
  hNx : 0 ≤ (Fintype.card V : ℝ) * (E - 1) - ∑ v, ∑ w, A v w
  hG : ∀ ν : ℝ, 0 ≤ ν → ν ≤ 1 / 2 → (ν ≤ 1 / 3 ∨ 5 ≤ Fintype.card V) →
    (1 + 2 / l) * ((Fintype.card V : ℝ) * (E - 1) - ∑ v, ∑ w, A v w) ≤ GR ν t E l
  sq : 2 * t * E ≤ (l + 17 / 12) ^ 2

theorem Ctx.finish {l b E t : ℝ} (c : Ctx A l b E t) [Nonempty V] {s s2 s1 X a1 a0 q wl ai ν g0 : ℝ}
    (hs : 1 / 2 ≤ s) (hs2 : s2 = s ^ 2) (hs1 : s1 = 2 * s - 1) (hX : X * l = t * E) (hK0 : 0 ≤ a1 * X - a0)
    (hg0 : 0 ≤ g0) (hg1 : g0 ^ 2 * (2 * t) ≤ 1)
    (hY : 2 * X - 2 * (a1 * X - a0) - s2 * g0 ≤ 0 ∨
      (2 * X - 2 * (a1 * X - a0) - s2 * g0) ^ 2 ≤ 16 * (s2 * g0) * (a1 * X - a0))
    (hw : q * (wl - 1) ≤ √2 * (√t - 1)) (hai : q * ai ≤ √2 / √t) (hC : s2 * q * ai / 2 ≤ s1 * E + 1)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1 / 2) (hν : ν ≤ 1 / 3 ∨ 5 ≤ Fintype.card V)
    (hP : 0 ≤ PR s2 s1 a1 a0 q wl ai ν t E l) : l + √2 ≤ RH A := by
  have hl := c.hl
  have hE0 : 0 < E := by linarith [c.hE1]
  have ht0 := c.ht0
  have hw0 : 0 < √t := Real.sqrt_pos.2 ht0
  have hw2 := Real.sq_sqrt ht0.le
  have h20 : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  have h22 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs0 : 0 < s := by linarith
  have hs20 : 0 < s2 := by rw [hs2]; positivity
  set K := a1 * X - a0 with hK
  obtain ⟨g, hg⟩ : ∃ g, g = 1 / (√2 * √t) := ⟨_, rfl⟩
  have hgpos : 0 < g := by rw [hg]; positivity
  have hg2 : g ^ 2 * (2 * t) = 1 := by
    rw [hg, div_pow, mul_pow, hw2, h22]; field_simp
  have hgg : g0 ≤ g := by
    have : g0 ^ 2 ≤ g ^ 2 := by
      have h1 : g0 ^ 2 * (2 * t) ≤ g ^ 2 * (2 * t) := by rw [hg2]; exact hg1
      exact le_of_mul_le_mul_right h1 (by positivity)
    exact (pow_le_pow_iff_left₀ hg0 hgpos.le two_ne_zero).1 this
  have hNl : (Fintype.card V : ℝ) / l = 2 * X := by rw [c.ht, div_eq_iff hl.ne']; linarith
  have hgE : E = g ^ 2 * Fintype.card V := by rw [c.ht]; linear_combination -E * hg2
  have hmain := main_bound c.adj (s := s) (g := g) (K := K) hl hs0 hgpos c.hb c.hE hgE (fun z hz => by
    rw [hNl]
    have h1 := quad_nonneg (mul_nonneg hs20.le hg0) hK0 hY hz
    have h2 : 0 ≤ s2 * (g - g0) * (z + 2) := mul_nonneg (mul_nonneg hs20.le (by linarith)) (by linarith)
    rw [← hs2]
    linarith)
  refine le_trans ?_ hmain
  set e := ∑ v, ∑ w, A v w with he
  have hNx := c.hNx
  have hG := c.hG ν hν0 hν1 hν
  rw [← he] at hNx hG
  obtain ⟨M, hM⟩ : ∃ M, M = (Fintype.card V : ℝ) * (E - 1) - e := ⟨_, rfl⟩
  rw [← hM] at hNx hG ⊢
  -- the polynomial inequality, divided by `2 E l`
  obtain ⟨F, hF⟩ : ∃ F, F = s2 * (q * (wl - 1) - l) + s1 * t * (E - 1) := ⟨_, rfl⟩
  obtain ⟨C, hCdef⟩ : ∃ C, C = s1 * E + 2 * K + K ^ 2 / E + 1 - s2 * q * ai / 2 := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by
    have : 0 ≤ K ^ 2 / E := by positivity
    rw [hCdef]; linarith
  have hKl : a1 * t * E - a0 * l = K * l := by rw [hK]; linear_combination -a1 * hX
  have h1 : 0 ≤ 2 * E ^ 2 * F * (l + 2) - C * GR ν t E l * l := by
    have h2 : PR s2 s1 a1 a0 q wl ai ν t E l = 2 * E * l * (2 * E ^ 2 * F * (l + 2) - C * GR ν t E l * l) := by
      rw [PR, hKl, hF, hCdef]
      have : K ^ 2 / E * E = K ^ 2 := by field_simp
      linear_combination 2 * l ^ 2 * GR ν t E l * this
    rw [h2] at hP
    exact (mul_nonneg_iff_of_pos_left (by positivity)).1 hP
  have h2 : M * (l + 2) ≤ GR ν t E l * l := by
    have := mul_le_mul_of_nonneg_right hG hl.le
    have h3 : (1 + 2 / l) * M * l = M * (l + 2) := by field_simp
    linarith
  have h3 : C * M ≤ 2 * E ^ 2 * F := by
    have h4 := mul_le_mul_of_nonneg_left h2 hC0
    have h5 : C * M * (l + 2) ≤ 2 * E ^ 2 * F * (l + 2) := by linarith
    exact le_of_mul_le_mul_right h5 (by linarith)
  -- the main bound, multiplied by `2 E² s²`
  have h4 : 1 / g = √2 * √t := by rw [hg]; field_simp
  have h5 : 2 * g = √2 / √t := by
    rw [hg]; field_simp; linarith
  have h6 : (1 / g + (2 * s - 1) * e / (2 * E * s ^ 2) - (K + K ^ 2 / (2 * E) + (1 - s ^ 2 * g) / 2) * M / (E ^ 2 * s ^ 2) -
      (l + √2)) * (2 * E ^ 2 * s2) = 2 * E ^ 2 * s2 * (√2 * (√t - 1) - l) + s1 * E * e -
        (2 * K + K ^ 2 / E + 1 - s2 * g) * M := by
    rw [h4, hs1, hs2]; field_simp; ring
  have h7 : e = 2 * t * E * (E - 1) - M := by rw [hM, c.ht]; ring
  have h8 : 0 ≤ 2 * E ^ 2 * s2 * (√2 * (√t - 1) - l) + s1 * E * e - (2 * K + K ^ 2 / E + 1 - s2 * g) * M := by
    have h9 : 2 * E ^ 2 * s2 * (q * (wl - 1)) ≤ 2 * E ^ 2 * s2 * (√2 * (√t - 1)) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    have h10 : s2 * (q * ai) * M ≤ s2 * (2 * g) * M :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by rw [h5]; exact hai) hs20.le) hNx
    rw [h7]
    rw [hF, hCdef] at h3
    linarith
  have h9 : 0 < 2 * E ^ 2 * s2 := by positivity
  rw [← h6] at h8
  have := (mul_nonneg_iff_of_pos_right h9).1 h8
  linarith

/-- The sparse region. -/
theorem Ctx.sparse {l b E t τ : ℝ} (c : Ctx A l b E t) [Nonempty V] (h5 : 5 ≤ Fintype.card V) (hτ : l * τ = 2 * t * E)
    (hP : 0 ≤ QR (E - 1) l τ) : l + √2 ≤ RH A := by
  have hl := c.hl
  have hE0 : 0 < E := by linarith [c.hE1]
  have ht0 := c.ht0
  have hτ0 : 0 < τ := by
    have h1 : 0 < l * τ := by rw [hτ]; positivity
    exact (pos_iff_pos_of_mul_pos h1).1 hl
  have hNl : (Fintype.card V : ℝ) / l = τ := by rw [c.ht, div_eq_iff hl.ne']; linarith
  have hb : b = E - 1 + τ := by have := c.hE; rw [hNl] at this; linarith
  have hb0 : 0 < b := by rw [hb]; linarith [c.hE1]
  have hmain := sparse_bound c.adj hl hb0 c.hb
  have hG := c.hG (1 / 2) (by norm_num) (le_refl _) (Or.inr h5)
  refine le_trans ?_ hmain
  set e := ∑ v, ∑ w, A v w with he
  have hq := sqrt_two_bounds.2
  have h1 : l * ((E - 1) * (E - 1) + 2 * (E - 1) * τ + l * l + (E - 1 + l - 1 / 4 * (l * τ - 3) + 4 / 9)) ≤ e * (l + 2) := by
    have h2 := mul_le_mul_of_nonneg_right hG hl.le
    have h3 : (1 + 2 / l) * ((Fintype.card V : ℝ) * (E - 1) - e) * l = (l + 2) * (l * τ * (E - 1) - e) := by
      rw [c.ht, ← hτ]; field_simp
    rw [h3, GR] at h2
    have h4 : 2 * t * E = l * τ := hτ.symm
    rw [h4] at h2
    linarith
  have h2 : 0 < l + 2 * b := by linarith
  have h3 : 0 ≤ ((e - l * τ) * (l + 2 * b) + 9 * (l * τ) * b - 2 * b * (l + 17 / 12) * (l + 2 * b)) * (l + 2) := by
    have h4 := mul_le_mul_of_nonneg_right h1 h2.le
    rw [QR] at hP
    rw [hb] at h4 ⊢
    linarith
  have h4 : 0 ≤ (e - l * τ) * (l + 2 * b) + 9 * (l * τ) * b - 2 * b * (l + 17 / 12) * (l + 2 * b) :=
    (mul_nonneg_iff_of_pos_right (by linarith)).1 h3
  have h5 : (e - (Fintype.card V : ℝ)) / (2 * b) + 9 * (Fintype.card V : ℝ) / (2 * (l + 2 * b)) - (l + 17 / 12) =
      ((e - l * τ) * (l + 2 * b) + 9 * (l * τ) * b - 2 * b * (l + 17 / 12) * (l + 2 * b)) / (2 * b * (l + 2 * b)) := by
    rw [c.ht, ← hτ]; field_simp
  have h6 := div_nonneg h4 (show 0 ≤ 2 * b * (l + 2 * b) by positivity)
  linarith

end LambdaTwo
