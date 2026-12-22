import GraphConjectures.LambdaTwo.Regions

/-!
# The bound for cones
-/

open Finset

namespace LambdaTwo

variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → ℝ}

/-- All regions together. -/
theorem Ctx.bound {l b E t : ℝ} (c : Ctx A l b E t) [Nonempty V] (h4 : 4 ≤ Fintype.card V)
    (h46 : Fintype.card V = 4 → 6 / 5 ≤ E) : l + √2 ≤ RH A := by
  have hE1 := c.hE1
  have hl := c.hl
  have hsq := c.sq
  have ht := c.ht
  have ht0 := c.ht0
  have hN4 : (4 : ℝ) ≤ 2 * t * E := by rw [← ht]; exact_mod_cast h4
  have hT : 2 ≤ t * E := by linarith
  have hG0 := c.GR_nonneg (le_refl 0) (by norm_num) (Or.inl (by norm_num))
  rw [GR] at hG0
  have hlT : l + 1 ≤ t * E := by
    refine (pow_le_pow_iff_left₀ (by linarith) (by linarith) two_ne_zero).1 ?_
    nlinarith [sq_nonneg (t * E - E)]
  have ht2 : 1 / 2 ≤ t := by
    by_contra h
    have h1 : 0 ≤ (1 / 2 - t) * (E * E) := mul_nonneg (by linarith [not_le.1 h]) (by positivity)
    nlinarith [sq_nonneg (l + 1)]
  have h5 : 19 / 10 ≤ t ∨ 5 / 3 < t → 5 ≤ Fintype.card V := by
    intro h
    by_contra h6
    have h7 : Fintype.card V = 4 := by omega
    have h8 := h46 h7
    have h9 : 5 / 3 < t := by rcases h with h | h <;> linarith
    have h10 : (4 : ℝ) = 2 * t * E := by rw [← ht, h7]; norm_num
    nlinarith
  rcases le_total t 1 with h1 | h1
  · rcases le_total (t * E) (4 * l) with h2 | h2
    · exact c.A0a ht2 h1 (by linarith) h2
    · exact c.A0b ht2 h1 h2
  rcases le_total t (19 / 10) with h2 | h2
  · have hν : 1 / 2 * (t - 1) ≤ 1 / 3 ∨ 5 ≤ Fintype.card V := by
      rcases le_or_gt t (5 / 3) with h3 | h3
      · left; linarith
      · right; exact h5 (Or.inr h3)
    rcases le_total (t * E) (8 / 5 * l) with h3 | h3
    · exact c.A1 h1 h2 hν (by linarith) h3
    rcases le_total (t * E) (3 * l) with h4 | h4
    · exact c.A2 h1 h2 hν h3 h4
    rcases le_total (t * E) (6 * l) with h5 | h5
    · exact c.A3 h1 h2 hν hT h4 h5
    · exact c.A4 h1 h2 hν h5
  have hc5 := h5 (Or.inl h2)
  rcases le_total 33 (2 * t * E) with h3 | h3
  · exact c.C1 hc5 h2 h3
  rcases le_total t (5 / 2) with h6 | h6
  · rcases le_total (t * E) (2 * l) with h7 | h7
    · exact c.B1a hc5 h2 (by linarith) h3 (by linarith) h7
    · refine c.B2a hc5 h2 h6 h3 h7 ?_
      by_contra h8
      have h9 : l < 10 / 39 * (t * E) := by linarith [not_le.1 h8]
      have h10 : (l + 17 / 12) ^ 2 < (10 / 39 * (t * E) + 17 / 12) ^ 2 :=
        pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
      nlinarith [mul_nonneg (sub_nonneg.2 hT) (show 0 ≤ 33 / 2 - t * E by linarith)]
  rcases le_total 24 (2 * t * E) with h7 | h7
  · exact c.C2 hc5 h6 h7 h3
  rcases le_total (t * E) (2 * l) with h8 | h8
  · rcases le_total t 3 with h9 | h9
    · exact c.B1a hc5 h2 h9 h3 (by linarith) h8
    rcases le_total t 6 with h10 | h10
    · exact c.B1b hc5 h9 h10 h3 (by linarith) h8
    -- impossible
    exfalso
    have h11 : 6 * (E * E) ≤ t * E * E := by nlinarith [mul_nonneg (sub_nonneg.2 h10) (mul_self_nonneg E)]
    have h12 : 6 * E ≤ t * E := by nlinarith
    have h13 : (t * E / 2 + 1) ^ 2 ≤ (l + 1) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith
  have hY : t * E ≤ 18 / 5 * l := by
    by_contra h9
    have h10 : l < 5 / 18 * (t * E) := by linarith [not_le.1 h9]
    have h11 : (l + 17 / 12) ^ 2 < (5 / 18 * (t * E) + 17 / 12) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
    nlinarith [mul_nonneg (sub_nonneg.2 hT) (show 0 ≤ 12 - t * E by linarith)]
  rcases le_total t 4 with h9 | h9
  · exact c.B2b hc5 h6 h9 h7 h8 hY
  rcases le_total t 6 with h10 | h10
  · exact c.B2c hc5 h9 h10 h7 h8 hY
  · refine c.B2d hc5 h10 ?_ h7 h8 hY
    nlinarith

/-- If the form of `A + 1/l` is at least `l` on a two-dimensional space, then the Randić index of the cone is at least `l + √2`. -/
theorem cone_bound (h : IsAdj A) [Nonempty V] {l : ℝ} (hl : 0 < l) (h2 : TwoDim A l) : l + √2 ≤ RH A := by
  rcases le_or_gt (l + √2) √(Fintype.card V : ℝ) with hN | hN
  · exact hN.trans (sqrt_card_le h)
  by_cases htt : Trans A ∧ ¬ HasTriple A
  · exact two_cliques h htt.1 htt.2 hl h2
  have hc : HasPath A ∨ (Trans A ∧ HasTriple A) := by
    by_cases ht : Trans A
    · exact Or.inr ⟨ht, by_contra fun h3 => htt ⟨ht, h3⟩⟩
    · left
      unfold Trans at ht
      push Not at ht
      obtain ⟨u, v, w, h3, h4, h5, h6⟩ := ht
      exact ⟨u, v, w, h3, h4, (h.zero_or_one u w).resolve_right h6, h5⟩
  obtain ⟨hc3, b, hb, hlb, hν, hedge⟩ := spectral_bound h hl h2 hc
  have hq := sqrt_two_bounds
  set N : ℝ := (Fintype.card V : ℝ) with hNdef
  set e := ∑ v, ∑ w, A v w with he
  have hN3 : (3 : ℝ) ≤ N := by rw [hNdef]; exact_mod_cast hc3
  have he0 : 0 ≤ e := Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun w _ => h.nonneg v w
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = N / l := ⟨_, rfl⟩
  have hτl : τ * l = N := by rw [hτ]; field_simp
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  obtain ⟨E, hE⟩ : ∃ E, E = b - N / l + 1 := ⟨_, rfl⟩
  have hbE : b = E - 1 + τ := by rw [hE, hτ]; ring
  -- the Rayleigh quotient of the constant vector
  have hray : e ≤ N * (E - 1) := by
    have h3 := hb fun _ => 1
    rw [form_add] at h3
    have h4 : form A (fun _ => 1) = e := by simp [form, he]
    have h5 : ∑ _v : V, (1 : ℝ) = N := by simp [hNdef]
    have h6 : ∑ _v : V, (1 : ℝ) ^ 2 = N := by simp [hNdef]
    rw [h4, h5, h6, hbE] at h3
    have h7 : 1 / l * N ^ 2 = τ * N := by rw [hτ]; ring
    rw [h7] at h3
    linarith
  have hE1 : 1 ≤ E := by
    by_contra h3
    have := mul_neg_of_pos_of_neg (show 0 < N by linarith) (show E - 1 < 0 by linarith [not_le.1 h3])
    linarith
  have hE0 : 0 < E := by linarith
  have hel : 2 * e / l = 2 * (e / l) := by ring
  have hel2 : e / l ≤ τ * (E - 1) := by
    have : N * (E - 1) / l = τ * (E - 1) := by rw [hτ]; ring
    rw [← this]; exact div_le_div_of_nonneg_right hray hl.le
  have hsqN : √N ^ 2 = N := Real.sq_sqrt (by linarith)
  have hsN0 : 0 ≤ √N := Real.sqrt_nonneg N
  have hsq : N ≤ (l + 17 / 12) ^ 2 := by
    rw [← hsqN]; exact pow_le_pow_left₀ hsN0 (by linarith) 2
  -- the consequence of the second alternative
  have halt : 4 ≤ e ∨ E ^ 2 + (l + 1) ^ 2 + 1 ≤ N * (E - 1) + N := by
    rcases hedge with h3 | h3
    · exact Or.inl h3
    · right
      rw [hel, ← hτ, hbE] at h3
      nlinarith
  have hG : ∀ ν : ℝ, 0 ≤ ν → ν ≤ 1 / 2 → (ν ≤ 1 / 3 ∨ 5 ≤ Fintype.card V) →
      (1 + 2 / l) * (N * (E - 1) - e) ≤ GR ν (N / (2 * E)) E l := by
    intro ν h3 h4 h5
    have h6 := hν ν h3 h4 h5
    rw [hel, ← hτ, hbE] at h6
    have h7 : 2 * (N / (2 * E)) * E = N := by field_simp
    have h8 : (1 + 2 / l) * (N * (E - 1) - e) = N * (E - 1) + 2 * τ * (E - 1) - e - 2 * (e / l) := by rw [hτ]; ring
    rw [GR, h7, h8]
    linarith
  have hGR0 : (l + 1) ^ 2 + 1 / 9 ≤ N * E - E ^ 2 := by
    have h3 := hG 0 (le_refl 0) (by norm_num) (Or.inl (by norm_num))
    have h7 : 2 * (N / (2 * E)) * E = N := by field_simp
    rw [GR, h7] at h3
    have h4 : 0 ≤ (1 + 2 / l) * (N * (E - 1) - e) := mul_nonneg (by positivity) (by linarith)
    linarith
  have hc4 : 4 ≤ Fintype.card V := by
    by_contra h3
    have h4 : Fintype.card V = 3 := by omega
    have h5 : N = 3 := by rw [hNdef, h4]; norm_num
    have h6 : (173 / 100 : ℝ) ≤ √N := Real.le_sqrt_of_sq_le (by rw [h5]; norm_num)
    have h7 : 31 / 100 ≤ l := by linarith
    rw [h5] at hray hGR0 halt
    rcases halt with h8 | h8
    · nlinarith
    · nlinarith [sq_nonneg (E - 3 / 2)]
  refine Ctx.bound (b := b) (E := E) (t := N / (2 * E)) ⟨h, hl, hE1, hb, hE, ?_, by positivity, by linarith, hG, ?_⟩ hc4 ?_
  · rw [← hNdef]; field_simp
  · have h7 : 2 * (N / (2 * E)) * E = N := by field_simp
    rw [h7]; exact hsq
  · intro h3
    have h5 : N = 4 := by rw [hNdef, h3]; norm_num
    have h6 : (2 : ℝ) ≤ √N := Real.le_sqrt_of_sq_le (by rw [h5]; norm_num)
    rw [h5] at hray halt
    rcases halt with h8 | h8
    · linarith
    · by_contra h9
      nlinarith [not_le.1 h9]

end LambdaTwo
