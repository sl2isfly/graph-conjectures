import GraphConjectures.Bound44.Glue

/-! The central vertex `u` has degree `3 ≤ x ≤ h = q/2`; it may have leaves.
`k = c/(2h-1)`, where `c` is the number of leaves at `u`, and `N` is the sum of the degrees of the
neighbours of `u`. -/

namespace Bound44

variable {h x k N : ℝ}

theorem low_nbr (h3 : 3 ≤ x) (hxh : x ≤ h) (hk0 : 0 ≤ k) (hk : k * (2 * h - 1) ≤ x - 1)
    (hN : x + (x - 1) * ((2 * h - x) - k) ≤ N) (hN2 : 0 < k → N ≤ (2 * h - x) * (2 * h - 1))
    {b S z : ℝ} (hbx : b ≤ x - 1 ∨ b = x ∨ b = x + 1 ∨ x + 2 ≤ b) (hw : Nbr h x b (N / x) S z) :
    z * (N - k * (2 * h - 1)) < b * ((x - 1) * ((2 * h - x) - k)) := by
  have hx0 : 0 < x := by linarith
  have hh0 : 0 < h := by linarith
  have hc : 0 < 2 * h - 1 := by linarith
  have hR : 0 < 2 * h - b := by linarith [hw.bq]
  have hb0 : 0 < b := by linarith [hw.b2]
  have hk1 : k ≤ 1 / 2 := by
    have : k * (2 * h - 1) ≤ 1 / 2 * (2 * h - 1) := by linarith
    exact le_of_mul_le_mul_right this hc
  have hY : 0 < (x - 1) * ((2 * h - x) - k) := mul_pos (by linarith) (by linarith)
  have hN0 : 0 < N := by linarith
  have hNc : 0 < N - k * (2 * h - 1) := by linarith
  have hE : S * N < x * (b * Phi h x b) := by
    have h1 := mul_lt_mul_of_pos_left hw.hE hx0
    have e : x * (S * (N / x)) = S * N := by field_simp
    rwa [e] at h1
  rcases hw.alt with hz | ⟨hS2, hz, -⟩
  · -- no leaf at `w`
    have hP : (x * Phi h x b - N) * (N - k * (2 * h - 1)) ≤
        ((x - 1) * ((2 * h - x) - k)) * N * (2 * h - b) := by
      rcases hbx with hb | rfl | rfl | hb
      · linarith [low_Nm (x := x) (h := h) (b := b) (k := k) (N := N) (by linarith)
          (by linarith [hw.b2]) (by linarith) hk0 (by linarith) (by linarith)]
      · linarith [low_N0 (x := b) (h := h) (k := k) (N := N) (by linarith) (by linarith) hk0
          (by linarith) (by linarith)]
      · linarith [low_N1 (x := x) (h := h) (k := k) (N := N) (by linarith) (by linarith) hk0
          (by linarith) (by linarith)]
      · linarith [low_N2 (x := x) (h := h) (b := b) (k := k) (N := N) (by linarith) (by linarith)
          hk0 (by linarith) (by linarith) (by linarith) (by linarith [hw.bq])]
    have h1 := mul_le_mul_of_nonneg_left hz (mul_pos hN0 hNc).le
    have h2 := mul_lt_mul_of_pos_left hE hNc
    have h4 := mul_le_mul_of_nonneg_left hP hb0.le
    have h5 : (N * (2 * h - b)) * (z * (N - k * (2 * h - 1))) <
        (N * (2 * h - b)) * (b * ((x - 1) * ((2 * h - x) - k))) := by linarith
    exact lt_of_mul_lt_mul_left h5 (by positivity)
  · -- `w` has a leaf
    have hzN : z * N < b * ((2 * h - x) * (x - 1)) := by
      have hL0 : 4 * h * ((2 * h - x) * (x - 1)) * (2 * h - b) * Phi h 1 b ≥
          (2 * h - 1) * x * Phi h x b * (2 * Phi h 1 b - b) → z * N < b * ((2 * h - x) * (x - 1)) := by
        intro f
        have hQ : 0 < Phi h 1 b := by linarith [hw.hS]
        have hQ2 : 0 < 2 * Phi h 1 b - b := by linarith [hw.hS]
        have h1 := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ Phi h 1 b * N)
        have h2 := mul_lt_mul_of_pos_left hS2 (by positivity : 0 < (2 * h - 1) * b * N)
        have h3 := mul_lt_mul_of_pos_left hE
          (by positivity : 0 < (2 * h - 1) * (2 * Phi h 1 b - b))
        have h4 := mul_le_mul_of_nonneg_left f hb0.le
        have h5 : (4 * h * (2 * h - b) * Phi h 1 b) * (z * N) <
            (4 * h * (2 * h - b) * Phi h 1 b) * (b * ((2 * h - x) * (x - 1))) := by linarith
        exact lt_of_mul_lt_mul_left h5 (by positivity)
      have hK : 0 ≤ 8*h*((2*h-x)*(x-1))*(2*h-b)-(2*h-1)*(4*x*Phi h x b-x-2*((2*h-x)*(x-1))) →
          z * N < b * ((2 * h - x) * (x - 1)) := by
        intro f
        have hNx : x / 2 + (2 * h - x) * (x - 1) ≤ N := by
          have : k * (x - 1) ≤ 1 / 2 * (x - 1) := mul_le_mul_of_nonneg_right hk1 (by linarith)
          linarith
        have h1 := mul_le_mul_of_nonneg_left hz hN0.le
        have h2 := mul_lt_mul_of_pos_left hE (by positivity : 0 < 2 * (2 * h - 1))
        have h3 := mul_le_mul_of_nonneg_left hNx (by positivity : 0 ≤ (2 * h - 1) * b)
        have h4 := mul_le_mul_of_nonneg_left (sub_nonneg.1 f) hb0.le
        have h5 : (4 * h * (2 * h - b)) * (z * N) <
            (4 * h * (2 * h - b)) * (b * ((2 * h - x) * (x - 1))) := by linarith
        exact lt_of_mul_lt_mul_left h5 (by positivity)
      rcases hbx with hb | rfl | rfl | hb
      · exact hK (low_Km (x := x) (h := h) (b := b) (by linarith) (by linarith [hw.b2])
          (by linarith))
      · exact hL0 (sub_nonneg.1 (low_L0 (x := b) (h := h) (by linarith) (by linarith)))
      · exact hL0 (sub_nonneg.1 (low_L1 (x := x) (h := h) (by linarith) (by linarith)))
      · exact hK (low_K2 (x := x) (h := h) (b := b) (by linarith) (by linarith) (by linarith))
    rcases hk0.eq_or_lt with hk00 | hk00
    · rw [← hk00]; linarith
    · have hN3 := hN2 hk00
      -- `k N ≤ k (2h-x) (2h-1)`
      have h1 := mul_le_mul_of_nonneg_left hN3 (mul_nonneg hk0 (mul_nonneg hb0.le (by linarith)) : 0 ≤ k * (b * (x - 1)))
      have h2 := mul_lt_mul_of_pos_right hzN hNc
      have h3 : N * (z * (N - k * (2 * h - 1))) < N * (b * ((x - 1) * ((2 * h - x) - k))) := by
        linarith
      exact lt_of_mul_lt_mul_left h3 hN0.le

end Bound44
