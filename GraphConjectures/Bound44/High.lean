import GraphConjectures.Bound44.Glue

/-! The central vertex `u` has degree `x > h = q/2`: one linear inequality for all neighbours. -/

namespace Bound44

variable {h x A M : ℝ}

theorem f_A (hr : Reg h x A) (h3 : 3 ≤ h) (h4 : 4 ≤ x) (hq : x + 1 ≤ 2 * h) : h * x ≤ A := by
  rcases hr with ⟨h1, h2, rfl⟩ | ⟨h1, rfl⟩
  · have k1 : 1 * (x - 1) ≤ (2 * h - x) * (x - 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have k2 := mul_le_mul_of_nonneg_left k1 (by linarith : 0 ≤ 4 * h)
    nlinarith
  · have k0 : 0 ≤ (2 * h - 1) * (2 * x - 1) := mul_nonneg (by linarith) (by linarith)
    have k1 : 1 * ((2 * h - 1) * (2 * x - 1)) ≤ (2 * h - x) * ((2 * h - 1) * (2 * x - 1)) :=
      mul_le_mul_of_nonneg_right (by linarith) k0
    nlinarith

/-- For `x > h` there is one number `L` such that every neighbour of the central vertex satisfies
the same linear inequality. -/
theorem high_nbr (hr : Reg h x A) (h3 : 3 ≤ h) (h4 : 4 ≤ x) (hhx : h ≤ x) (hq : x + 1 ≤ 2 * h)
    (hE0 : A ≤ 4 * h * x * (M - 1)) :
    ∃ L : ℝ, ∀ b S z : ℝ, (b = 2 ∨ 3 ≤ b) →
      (b ≤ x - 2 ∨ b = x - 1 ∨ b = x ∨ b = x + 1 ∨ x + 2 ≤ b) →
      Nbr h x b M S z → 4 * h * x * (M * z) < b * A + L * (b - M) := by
  have hx0 : 0 < x := by linarith
  have hh0 : 0 < h := by linarith
  have hhx0 : 0 < h * x := by positivity
  have h4hx : 0 < 4 * h * x := by positivity
  have hAx := f_A hr h3 h4 hq
  have hA0 : 0 < A := by linarith
  have hM1 : 0 < M - 1 := by
    have : 0 < 4 * h * x * (M - 1) := by linarith
    exact (mul_pos_iff_of_pos_left h4hx).1 this
  have hM0 : 0 < M := by linarith
  have hh1 : 1 < 2 * h := by linarith
  have hc : 0 < 2 * h - 1 := by linarith
  by_cases hC : x + 1 / 2 ≤ M
  · -- regime C
    refine ⟨-(h * x), fun b S z hb2 hbx hw => ?_⟩
    have hR : 0 < 2 * h - b := by linarith [hw.bq]
    have hb0 : 0 < b := by linarith [hw.b2]
    rcases hw.alt with hz | ⟨hS2, hz, -⟩
    · refine goal_N hh0 hx0 hM0 hR hz hw.hE ?_
      by_cases hb : b ≤ x
      · have hE := f_E hr h4 hq (b := b) (by
          rcases hbx with h | h | h | h | h
          · right; linarith
          · right; linarith
          · left; exact h
          · left; linarith
          · left; linarith) hw.b2
        have k1 := mul_le_mul_of_nonneg_left hE hb0.le
        have k2 : 0 ≤ (M - b) * (h * x * (4 * b + (2 * h - b))) :=
          mul_nonneg (by linarith) (by positivity)
        linarith
      · have hb' : x + 1 ≤ b := by
          push Not at hb
          rcases hbx with h | h | h | h | h <;> linarith
        have k1 := f_C1 hr hb' hw.bq
        have k2 : 0 ≤ (M - (x + 1 / 2)) * (h * x * (4 * b + (2 * h - b))) :=
          mul_nonneg (by linarith) (by positivity)
        linarith
    · by_cases hb : b ≤ x - 1
      · refine goal_K hh1 hx0 hM0 hR hz hw.hE ?_
        have k1 := mul_le_mul_of_nonneg_left (f_C2 hr h4 hq hb hw.b2) hb0.le
        have k2 : 0 ≤ (M - (x + 1 / 2)) * ((2 * h - 1) * x * b) :=
          mul_nonneg (by linarith) (by positivity)
        have k3 : 0 ≤ (M - b) * (h * x * (2 * h - b)) := mul_nonneg (by linarith) (by positivity)
        linarith
      · by_cases hb1 : b = x
        · subst hb1
          refine goal_C3 h3 hhx hM0 hR (by linarith [hw.hS]) hz hw.hE hS2 ?_
          exact f_C3 hr h4 hq (by linarith [hw.hS])
        · have hb' : b = x + 1 ∨ x + 2 ≤ b := by
            push Not at hb
            rcases hbx with h | h | h | h | h
            · exfalso; linarith
            · exfalso; linarith
            · exact absurd h hb1
            · left; exact h
            · right; exact h
          have hb'' : x + 1 ≤ b := by rcases hb' with h | h <;> linarith
          by_cases hMb : b ≤ M
          · have k0 : 0 ≤ (M - b) * (h * x) := mul_nonneg (by linarith) hhx0.le
            rcases f_C4 hr h4 hb' hw.bq with f | f
            · have := goal_L0 hh1 hx0 hM0 hb0 (by linarith [hw.hS]) hR hz hw.hE hS2 f
              linarith
            · refine goal_K hh1 hx0 hM0 hR hz hw.hE ?_
              have k1 := mul_le_mul_of_nonneg_left f hb0.le
              have k2 : 0 ≤ (M - b) * ((2 * h - 1) * x * b) :=
                mul_nonneg (by linarith) (by positivity)
              have k3 : 0 ≤ (M - b) * (h * x * (2 * h - b)) :=
                mul_nonneg (by linarith) (by positivity)
              linarith
          · push Not at hMb
            have k1 := goal_SS hh1 hx0 hR hz hS2 (f_SS hr h4 (Or.inr hb'') hw.bq)
            have k2 := mul_lt_mul_of_pos_left k1 hM0
            have k3 : 0 ≤ (b - M) * (A - h * x) := mul_nonneg (by linarith) (by linarith)
            have k4 : 0 ≤ h * x * M := by positivity
            linarith
  · push Not at hC
    by_cases hB : A * (2 * h - x) - 4 * h * x * (Phi h x x - x) < 4 * h * x * (x - M) ∨
        A * (2 * h - (x - 1)) - 4 * h * x * (Phi h x (x - 1) - (x - 1)) < 4 * h * x * (x - 1 - M)
    · -- regime A
      obtain ⟨Λ, F⟩ := factsA hr h3 h4 hq hE0 hB
      refine ⟨Λ * (4 * h ^ 2 * x) / M, fun b S z hb2 hbx hw => ?_⟩
      have hR : 0 < 2 * h - b := by linarith [hw.bq]
      have hb0 : 0 < b := by linarith [hw.b2]
      have hΛ := F.pos
      -- it suffices to prove the inequality multiplied by `M`
      suffices hg : 4 * h * x * (M ^ 2 * z) < b * A * M + Λ * (4 * h ^ 2 * x * (b - M)) by
        have e : M * (b * A + Λ * (4 * h ^ 2 * x) / M * (b - M)) =
            b * A * M + Λ * (4 * h ^ 2 * x * (b - M)) := by field_simp
        have k : M * (4 * h * x * (M * z)) < M * (b * A + Λ * (4 * h ^ 2 * x) / M * (b - M)) := by
          rw [e]; linarith
        exact lt_of_mul_lt_mul_left k hM0.le
      rcases hw.alt with hz | ⟨hS2, hz, hl⟩
      · refine goal_AN hh0 hx0 hM0 hR hz hw.hE (F.N b hw.b2 hw.bq ?_)
        rcases hbx with h | h | h | h | h
        · right; right; right; exact h
        · right; right; left; exact h
        · left; exact h
        · right; left; linarith
        · right; left; linarith
      · by_cases hb : x ≤ b
        · have k1 := goal_SS hh1 hx0 hR hz hS2 (f_SS hr h4 (by
            rcases hbx with h | h | h | h | h
            · exfalso; linarith
            · exfalso; linarith
            · left; exact h
            · right; linarith
            · right; linarith) hw.bq)
          have k2 := mul_lt_mul_of_pos_left k1 (by positivity : 0 < M ^ 2)
          have k3 : 0 ≤ (b - M) * (A * M) := mul_nonneg (by linarith [F.ltx]) (by positivity)
          have k4 : 0 ≤ Λ * (4 * h ^ 2 * x * (b - M)) :=
            mul_nonneg hΛ (mul_nonneg (by positivity) (by linarith [F.ltx]))
          have k5 : 0 ≤ h * x * M ^ 2 := by positivity
          linarith
        · push Not at hb
          by_cases hb1 : b = x - 1
          · subst hb1
            have e : Phi h 1 (x - 1) = Phi h x (x - 1) := by unfold Phi; ring
            rw [e] at hS2
            have hD : 3 ≤ (2 * h - 1) * (2 * h - (x - 1)) := by nlinarith
            rcases hl with ⟨z1, z2, -⟩ | ⟨z2, -⟩
            · obtain ⟨m, hm0, hm1, f1, f2⟩ := F.A31
              exact goal_A31 hh1 hx0 hM0 (by linarith) hm0 hm1 z1 z2 hw.hE hS2 f1 f2
            · exact goal_A32 hh1 hx0 hM0 (by linarith) z2 hw.hE hS2 F.A32a F.A32b
          · have hb' : b ≤ x - 2 := by
              rcases hbx with h | h | h | h | h
              · exact h
              · exact absurd h hb1
              · exfalso; linarith
              · exfalso; linarith
              · exfalso; linarith
            rcases hb2 with rfl | hb3
            · -- a neighbour of degree two with a leaf
              rcases hl with ⟨z1, -, hS⟩ | ⟨-, h5⟩
              · have hS' := hS rfl
                have hE := hw.hE
                rw [hS'] at hE z1
                have f := F.A5 (by linarith)
                have hD : 0 < (2 * h - 1) * (2 * h - 2) - 1 := by nlinarith
                have k1 := mul_le_mul_of_nonneg_left z1 (by positivity : 0 ≤ 4 * h * x * M ^ 2)
                have k2 : ((2 * h - 1) * (2 * h - 2) - 1) * (4 * h * x * (M ^ 2 * z)) <
                    ((2 * h - 1) * (2 * h - 2) - 1) *
                      (2 * A * M + Λ * (4 * h ^ 2 * x * (2 - M))) := by linarith
                exact lt_of_mul_lt_mul_left k2 hD.le
              · exfalso; linarith
            · exact goal_A4 hh1 hx0 hM0 hR hz hw.hE (F.A4 b hb3 hb')
    · -- regime B
      push Not at hB
      obtain ⟨hB1, hB2⟩ := hB
      refine ⟨0, fun b S z hb2 hbx hw => ?_⟩
      have hR : 0 < 2 * h - b := by linarith [hw.bq]
      have hb0 : 0 < b := by linarith [hw.b2]
      rcases hw.alt with hz | ⟨hS2, hz, hl⟩
      · refine goal_N hh0 hx0 hM0 hR hz hw.hE ?_
        -- `M ≥ b - E(b)`
        have k : 4 * h * x * (Phi h x b - M) ≤ (2 * h - b) * A := by
          rcases hbx with hb | hb | hb | hb | hb
          · linarith [f_B1 hr hq (Or.inr hb) hw.b2 hw.bq]
          · subst hb; linarith
          · subst hb; linarith
          · linarith [f_B1 hr hq (b := b) (Or.inl (by linarith)) hw.b2 hw.bq]
          · linarith [f_B1 hr hq (b := b) (Or.inl (by linarith)) hw.b2 hw.bq]
        have k1 := mul_le_mul_of_nonneg_left k hb0.le
        linarith
      · by_cases hb : x + 1 ≤ b
        · have k1 := goal_SS hh1 hx0 hR hz hS2 (f_SS hr h4 (Or.inr hb) hw.bq)
          have k2 := mul_lt_mul_of_pos_left k1 hM0
          have k3 : 0 ≤ (b - M) * A := mul_nonneg (by linarith) hA0.le
          have k4 : 0 ≤ h * x * M := by positivity
          linarith
        · by_cases hb1 : b = x
          · subst hb1
            have f := f_B4 hr h4 hq
            have k1 := mul_le_mul_of_nonneg_left hz hx0.le
            have k2 := mul_lt_mul_of_pos_left hS2 (by positivity : 0 < 2 * ((2 * h - 1) * b))
            have hQ : 0 < 2 * Phi h 1 b - b := by linarith [hw.hS]
            have k3 : (2 * h - b) * (4 * h * b * z) < (2 * h - 1) * b * (2 * Phi h 1 b - b) := by
              linarith
            have k4 := mul_lt_mul_of_pos_left k3 hM0
            have k5 : 0 ≤ (b + 1 / 2 - M) * ((2 * h - 1) * b * (2 * Phi h 1 b - b)) :=
              mul_nonneg (by linarith) (by positivity)
            have k6 := mul_le_mul_of_nonneg_left f hx0.le
            have k7 : (2 * h - b) * (4 * h * b * (M * z)) < (2 * h - b) * (b * A) := by linarith
            have := lt_of_mul_lt_mul_left k7 hR.le
            linarith
          · by_cases hb3 : b = x - 1
            · subst hb3
              have e : Phi h 1 (x - 1) = Phi h x (x - 1) := by unfold Phi; ring
              rw [e] at hS2
              have hD : 3 ≤ (2 * h - 1) * (2 * h - (x - 1)) := by nlinarith
              rcases hl with ⟨z1, z2, -⟩ | ⟨z2, -⟩
              · obtain ⟨m, hm0, hm1, f⟩ := f_B31 hr h4 hq
                have := goal_B31 hh1 hx0 hM0 hA0 hb0 (by linarith) hm0 hm1 z1 z2 hw.hE hS2 f
                linarith
              · have := goal_B32 hh1 hx0 hM0 hA0 hb0 (by linarith) z2 hw.hE hS2 (f_B32 hr h4 hq)
                linarith
            · have hb' : b ≤ x - 2 := by
                push Not at hb
                rcases hbx with h | h | h | h | h
                · exact h
                · exact absurd h hb3
                · exact absurd h hb1
                · exfalso; linarith
                · exfalso; linarith
              refine goal_K hh1 hx0 hM0 hR hz hw.hE ?_
              have f := f_K hr hq hb' hw.b2
              -- `(2h-1) (8hxΦ - 4hx - A) ≤ 4hA(2h-b)` and `4hxM ≥ 4hx + A`
              have k1 := mul_le_mul_of_nonneg_left hE0 hc.le
              have k2 : (4 * h) * ((2 * h - 1) * x * (2 * Phi h x b - M)) ≤
                  (4 * h) * ((2 * h - b) * A) := by linarith
              have k3 := le_of_mul_le_mul_left k2 (by linarith)
              have k4 := mul_le_mul_of_nonneg_left k3 hb0.le
              linarith

end Bound44
