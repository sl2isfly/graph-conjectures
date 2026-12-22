import GraphConjectures.Bound44.High
import GraphConjectures.Bound44.Low

/-! `q = 2h ≥ 6`: the data at the central vertex are contradictory. -/

namespace Bound44

open Finset

/-- The weight `ω`. -/
noncomputable def om (h x : ℝ) : ℝ := min (x - 1) ((2 * h - 1) / (2 * h) * (x - 1 / 2))

theorem om_small {h x : ℝ} (hh : 0 < h) (hx : 2 * x ≤ 2 * h + 1) : om h x = x - 1 := by
  unfold om
  apply min_eq_left
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  linarith

theorem om_big {h x : ℝ} (hh : 0 < h) (hx : 2 * h + 1 ≤ 2 * x) :
    4 * h * om h x = (2 * h - 1) * (2 * x - 1) := by
  have h1 : om h x = (2 * h - 1) / (2 * h) * (x - 1 / 2) := by
    unfold om
    apply min_eq_right
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    linarith
  rw [h1]; field_simp; ring

theorem om_pos {h x : ℝ} (hh : 1 / 2 < h) (hx : 1 < x) : 0 < om h x := by
  unfold om
  have : 0 < 2 * h - 1 := by linarith
  have : 0 < x - 1 / 2 := by linarith
  exact lt_min (by linarith) (by positivity)

/-! ### Degree two -/

section two
variable {h b M S z : ℝ}

/-- a neighbour with a leaf -/
theorem two_leafy (h3 : 3 ≤ h) (hb : h ≤ b) (hbq : b + 1 ≤ 2 * h)
    (hz : 4 * h * ((2 * h - b) * z) ≤ (2 * h - 1) * (2 * S - b)) (hS2 : S < Phi h 1 b) :
    z < h - 1 := by
  have f := two_2 (h := h) (b := b) (by linarith) (by linarith) (by linarith)
  have h2 := mul_lt_mul_of_pos_left hS2 (by linarith : 0 < 2 * (2 * h - 1))
  have hR : 0 < 2 * h - b := by linarith
  have h5 : (4 * h * (2 * h - b)) * z < (4 * h * (2 * h - b)) * (h - 1) := by linarith
  exact lt_of_mul_lt_mul_left h5 (by positivity)

theorem two_eq (h3 : 3 ≤ h) (hb : h ≤ b) (hw : Nbr h 2 b b S z) : z < h - 1 := by
  have hb0 : 0 < b := by linarith
  have hR : 0 < 2 * h - b := by linarith [hw.bq]
  rcases hw.alt with hz | ⟨hS2, hz, -⟩
  · have hS : S < Phi h 2 b := by
      have := hw.hE
      rw [mul_comm b] at this
      exact lt_of_mul_lt_mul_right this hb0.le
    have f := two_1 (h := h) (b := b) (by linarith) (by linarith)
    have h5 : (2 * h - b) * z < (2 * h - b) * (h - 1) := by linarith
    exact lt_of_mul_lt_mul_left h5 hR.le
  · exact two_leafy h3 hb hw.bq hz hS2

theorem two_far (h3 : 3 ≤ h) (hb : h ≤ b) (hM : h + 1 / 2 ≤ M) (hw : Nbr h 2 b M S z) :
    z < h - 1 := by
  have hR : 0 < 2 * h - b := by linarith [hw.bq]
  have hM0 : 0 < M := by linarith
  rcases hw.alt with hz | ⟨hS2, hz, -⟩
  · have f := two_3 (h := h) (b := b) (M := M) (by linarith) (by linarith [hw.bq]) (by linarith)
      (by linarith)
    have h1 := mul_le_mul_of_nonneg_left hz hM0.le
    have hE := hw.hE
    have h5 : ((2 * h - b) * M) * z < ((2 * h - b) * M) * (h - 1) := by linarith
    exact lt_of_mul_lt_mul_left h5 (by positivity)
  · exact two_leafy h3 hb hw.bq hz hS2

theorem two_mixed {c : ℝ} (h3 : 3 ≤ h) (hc : c ≤ h) (hc0 : 0 < c) (hcb : c + 1 ≤ b)
    (hN : 2 * h ≤ c + b) (hw : Nbr h 2 b ((c + b) / 2) S z) : z < 2 * h - 1 - c := by
  have hR : 0 < 2 * h - b := by linarith [hw.bq]
  have hN0 : 0 < c + b := by linarith
  rcases hw.alt with hz | ⟨hS2, hz, -⟩
  · have f := two_4 (h := h) (b := b) (c := c) (by linarith) (by linarith) (by linarith [hw.bq])
      (by linarith) (by linarith)
    have h1 := mul_le_mul_of_nonneg_left hz hN0.le
    have hE := hw.hE
    have h5 : ((2 * h - b) * (c + b)) * z < ((2 * h - b) * (c + b)) * (2 * h - 1 - c) := by linarith
    exact lt_of_mul_lt_mul_left h5 (by positivity)
  · have := two_leafy h3 (by linarith) hw.bq hz hS2
    linarith

/-- The two neighbours of a vertex of degree two. -/
theorem two_false {b₁ b₂ : ℤ} {S₁ S₂ z₁ z₂ : ℝ} (h3 : 3 ≤ h) (hle : b₁ ≤ b₂)
    (hw1 : Nbr h 2 b₁ (((b₁ : ℝ) + b₂) / 2) S₁ z₁) (hw2 : Nbr h 2 b₂ (((b₁ : ℝ) + b₂) / 2) S₂ z₂)
    (hD : 2 * h - 2 ≤ z₁ + z₂) : False := by
  have k1 := hw1.hz
  have k2 := hw2.hz
  have k3 := hw1.b2
  rcases hle.eq_or_lt with heq | hlt
  · subst heq
    have e : ((b₁ : ℝ) + b₁) / 2 = b₁ := by ring
    rw [e] at hw1 hw2
    have := two_eq h3 (by linarith) hw1
    have := two_eq h3 (by linarith) hw2
    linarith
  · have hlt' : (b₁ : ℝ) + 1 ≤ b₂ := by exact_mod_cast hlt
    rcases le_total (b₁ : ℝ) h with hb | hb
    · have := two_mixed h3 hb (by linarith) hlt' (by linarith) hw2
      linarith
    · have := two_far h3 hb (by linarith) hw1
      have := two_far h3 (by linarith) (by linarith) hw2
      linarith

/-- One neighbour is a leaf. -/
theorem two_leaf_false (h3 : 3 ≤ h) (hw : Nbr h 2 b ((b + 1) / 2) S z)
    (hD : (2 * h - 1) * (2 * h - 2) - 1 ≤ (2 * h - 1) * z) : False := by
  have hz := hw.hz
  have hbq := hw.bq
  have hb : 2 * h - 6 / 5 ≤ b := by
    have h1 : (2 * h - 1) * (2 * h - 2 - 1 / 5) ≤ (2 * h - 1) * z := by nlinarith
    have := le_of_mul_le_mul_left h1 (by linarith)
    linarith
  have hS : b + 1 ≤ S := by linarith [hw.hS]
  have hE := hw.hE
  have h1 : (b + 1) * ((b + 1) / 2) ≤ S * ((b + 1) / 2) :=
    mul_le_mul_of_nonneg_right hS (by linarith)
  have h2 : (b + 1) ^ 2 < 2 * b * Phi h 2 b := by nlinarith
  have h4 : Phi h 2 b ≤ (b + 2) / 2 := by
    unfold Phi
    obtain ⟨t, ht⟩ : ∃ t, b = 2 * h - 1 - t := ⟨2 * h - 1 - b, by ring⟩
    have ht0 : 0 ≤ t := by linarith
    have ht1 : t ≤ 1 / 5 := by linarith
    subst ht
    nlinarith [mul_nonneg ht0 (sub_nonneg.2 ht1), mul_nonneg ht0 (by linarith : 0 ≤ h - 3),
      mul_nonneg (sub_nonneg.2 ht1) (by linarith : 0 ≤ h - 3), sq_nonneg (h - 3)]
  have hb0 : 0 < b := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h4 hb0.le]

end two

/-! ### The general statement -/

theorem large_false {ι : Type*} (T : Finset ι) (b S : ι → ℤ) (z : ι → ℝ) {h : ℝ} {x c N : ℤ}
    (h3 : 3 ≤ h) (hx2 : 2 ≤ x) (hxq : (x : ℝ) + 1 ≤ 2 * h) (hc0 : 0 ≤ c)
    (hcard : (T.card : ℤ) = x - c) (hsum : ∑ i ∈ T, b i = N - c)
    (hleaf : 1 ≤ c → (N : ℝ) < Phi h 1 x)
    (hw : ∀ i ∈ T, Nbr h x (b i) (N / x) (S i) (z i))
    (hD : ((2 * h - 1) * (2 * h - x) - c) * om h x ≤ (2 * h - 1) * ∑ i ∈ T, z i) : False := by
  have hh0 : 0 < h := by linarith
  have hc' : 0 < 2 * h - 1 := by linarith
  have hx2R : (2 : ℝ) ≤ x := by exact_mod_cast hx2
  have hc0R : (0 : ℝ) ≤ c := by exact_mod_cast hc0
  have hcx : c ≤ x := by omega
  have hcardR : (T.card : ℝ) = x - c := by exact_mod_cast hcard
  have hsumR : ∑ i ∈ T, (b i : ℝ) = N - c := by exact_mod_cast hsum
  have hompos : 0 < om h x := om_pos (by linarith) (by linarith)
  -- the trivial bound for the sum
  have hz1 : ∑ i ∈ T, z i ≤ N - x := by
    have h1 : ∑ i ∈ T, z i ≤ ∑ i ∈ T, ((b i : ℝ) - 1) := Finset.sum_le_sum fun i hi => (hw i hi).hz
    rw [Finset.sum_sub_distrib, hsumR, Finset.sum_const, nsmul_eq_mul, hcardR] at h1
    linarith
  -- all neighbours are leaves
  rcases hcx.eq_or_lt with hcx' | hcx'
  · have hT : T = ∅ := by
      rw [← Finset.card_eq_zero]; omega
    rw [hT, Finset.sum_empty, mul_zero] at hD
    rw [hT, Finset.sum_empty] at hsum
    have hN : N = x := by omega
    have h1 := hleaf (by omega)
    rw [hN] at h1
    have h2 : (2 * h - 1) * (2 * h - x) - x ≤ 0 := by
      by_contra hcon
      push Not at hcon
      rw [hcx'] at hD
      have := mul_pos hcon hompos
      linarith
    have h4 : 2 * h - 1 ≤ x := by
      have : (2 * h) * (2 * h - 1 - x) ≤ (2 * h) * 0 := by linarith
      have := le_of_mul_le_mul_left this (by linarith)
      linarith
    unfold Phi at h1
    nlinarith
  have hTne : T.Nonempty := by
    rw [← Finset.card_pos]; omega
  have hcx1 : (c : ℝ) ≤ x - 1 := by
    have : c + 1 ≤ x := hcx'
    have : (c : ℝ) + 1 ≤ x := by exact_mod_cast this
    linarith
  rcases le_or_gt x 2 with hx | hx
  · -- degree two
    have hx' : x = 2 := le_antisymm hx hx2
    subst hx'
    have hom : om h ((2 : ℤ) : ℝ) = 1 := by
      rw [om_small hh0 (by push_cast; linarith)]; push_cast; norm_num
    rw [hom] at hD
    push_cast at hD hw hcardR hcx1
    have hc2 : c = 0 ∨ c = 1 := by omega
    rcases hc2 with rfl | rfl
    · have hT2 : T.card = 2 := by omega
      classical
      obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 hT2
      rw [Finset.sum_pair hij] at hsum hD
      have hN : (N : ℝ) = b i + b j := by
        have : N = b i + b j := by omega
        exact_mod_cast this
      have h1 := hw i (by simp)
      have h2 := hw j (by simp)
      rw [hN] at h1 h2
      have h5 : 2 * h - 2 ≤ z i + z j := by
        have : (2 * h - 1) * (2 * h - 2) ≤ (2 * h - 1) * (z i + z j) := by push_cast at hD; linarith
        exact le_of_mul_le_mul_left this hc'
      rcases le_total (b i) (b j) with hle | hle
      · exact two_false h3 hle h1 h2 h5
      · rw [add_comm] at h1 h2 h5
        exact two_false h3 hle h2 h1 h5
    · have hT1 : T.card = 1 := by omega
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hT1
      rw [Finset.sum_singleton] at hsum hD
      have hN : (N : ℝ) = b i + 1 := by
        have : N = b i + 1 := by omega
        exact_mod_cast this
      have h1 := hw i (by simp)
      rw [hN] at h1
      push_cast at hD
      exact two_leaf_false h3 h1 (by linarith)
  · have hx3 : (3 : ℝ) ≤ x := by exact_mod_cast hx
    have hxpos : (0 : ℝ) < x := by linarith
    rcases le_or_gt (x : ℝ) h with hxh | hxh
    · -- `3 ≤ x ≤ h`
      have hom : om h x = x - 1 := om_small hh0 (by linarith)
      rw [hom] at hD
      set k : ℝ := c / (2 * h - 1) with hk
      have hkc : k * (2 * h - 1) = c := by rw [hk]; field_simp
      have hk0 : 0 ≤ k := div_nonneg hc0R hc'.le
      set Y : ℝ := (x - 1) * ((2 * h - x) - k) with hY
      have hD' : Y ≤ ∑ i ∈ T, z i := by
        have h1 : (2 * h - 1) * Y ≤ (2 * h - 1) * ∑ i ∈ T, z i := by
          have : (2 * h - 1) * Y = ((2 * h - 1) * (2 * h - x) - k * (2 * h - 1)) * (x - 1) := by
            rw [hY]; ring
          rw [this, hkc]; exact hD
        exact le_of_mul_le_mul_left h1 hc'
      have hN2 : 0 < k → (N : ℝ) ≤ (2 * h - x) * (2 * h - 1) := by
        intro hkpos
        have hc1 : 1 ≤ c := by
          by_contra hcon
          have : c = 0 := by omega
          rw [hk, this] at hkpos
          simp at hkpos
        have h1 := hleaf hc1
        have h2 := low_aux (x := x) (h := h) (by linarith) (by linarith)
        unfold Phi at h1
        linarith
      have hNc : 0 < (N : ℝ) - k * (2 * h - 1) := by
        rw [hkc]
        have : 0 < Y := by
          have hk1 : k ≤ 1 / 2 := by
            have : k * (2 * h - 1) ≤ 1 / 2 * (2 * h - 1) := by rw [hkc]; linarith
            exact le_of_mul_le_mul_right this hc'
          exact mul_pos (by linarith) (by linarith)
        linarith
      have hall : ∀ i ∈ T, z i * ((N : ℝ) - k * (2 * h - 1)) < b i * Y := by
        intro i hi
        refine low_nbr (S := S i) hx3 hxh hk0 (by rw [hkc]; exact hcx1) (by linarith) hN2 ?_ (hw i hi)
        have : b i ≤ x - 1 ∨ b i = x ∨ b i = x + 1 ∨ x + 2 ≤ b i := by omega
        rcases this with h | h | h | h
        · left; exact_mod_cast h
        · right; left; exact_mod_cast h
        · right; right; left; exact_mod_cast h
        · right; right; right; exact_mod_cast h
      have h1 := Finset.sum_lt_sum_of_nonempty hTne hall
      rw [← Finset.sum_mul, ← Finset.sum_mul, hsumR, hkc] at h1
      rw [hkc] at hNc
      have h2 := mul_le_mul_of_nonneg_right hD' hNc.le
      linarith
    · -- `x > h`
      have hx4 : (4 : ℝ) ≤ x := by
        have : 3 < x := by
          have : (3 : ℝ) < x := by linarith
          exact_mod_cast this
        exact_mod_cast this
      set A : ℝ := 4 * h * ((2 * h - x) * om h x) with hA
      have hr : Reg h x A := by
        rcases le_total (2 * (x : ℝ)) (2 * h + 1) with h1 | h1
        · left; exact ⟨hxh.le, h1, by rw [hA, om_small hh0 h1]⟩
        · right; refine ⟨h1, ?_⟩
          have := om_big hh0 h1
          rw [hA]
          linear_combination (2 * h - x) * this
      rcases hc0.eq_or_lt with hc00 | hc00
      · -- no leaves at `u`
        subst hc00
        have hcast : ((0 : ℤ) : ℝ) = 0 := by norm_num
        rw [hcast] at hD hsumR
        have hD' : (2 * h - x) * om h x ≤ ∑ i ∈ T, z i := by
          have h1 : (2 * h - 1) * ((2 * h - x) * om h x) ≤ (2 * h - 1) * ∑ i ∈ T, z i := by linarith
          exact le_of_mul_le_mul_left h1 hc'
        have hMN : (x : ℝ) * ((N : ℝ) / x) = N := by field_simp
        have hE0 : A ≤ 4 * h * x * ((N : ℝ) / x - 1) := by
          have h1 : 4 * h * x * ((N : ℝ) / x - 1) = 4 * h * (N - x) := by field_simp
          rw [h1, hA]
          exact mul_le_mul_of_nonneg_left (hD'.trans hz1) (by linarith)
        obtain ⟨L, hL⟩ := high_nbr hr h3 hx4 hxh.le hxq hE0
        have hall : ∀ i ∈ T, 4 * h * x * ((N : ℝ) / x * z i) < b i * A + L * (b i - (N : ℝ) / x) := by
          intro i hi
          have hwi := hw i hi
          refine hL (b i) (S i) (z i) ?_ ?_ hwi
          · have h1 : (2 : ℝ) ≤ b i := hwi.b2
            have h2 : 2 ≤ b i := by exact_mod_cast h1
            have : b i = 2 ∨ 3 ≤ b i := by omega
            rcases this with h | h
            · left; exact_mod_cast h
            · right; exact_mod_cast h
          · have : b i ≤ x - 2 ∨ b i = x - 1 ∨ b i = x ∨ b i = x + 1 ∨ x + 2 ≤ b i := by omega
            rcases this with h | h | h | h | h
            · left; exact_mod_cast h
            · right; left; exact_mod_cast h
            · right; right; left; exact_mod_cast h
            · right; right; right; left; exact_mod_cast h
            · right; right; right; right; exact_mod_cast h
        have h1 := Finset.sum_lt_sum_of_nonempty hTne hall
        have h2 : ∑ i ∈ T, 4 * h * x * ((N : ℝ) / x * z i) = 4 * h * N * ∑ i ∈ T, z i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          field_simp
        have h4 : ∑ i ∈ T, ((b i : ℝ) * A + L * (b i - (N : ℝ) / x)) = N * A := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_sub_distrib,
            hsumR, Finset.sum_const, nsmul_eq_mul, hcardR, hcast]
          have : ((x : ℝ) - 0) * ((N : ℝ) / x) = N := by rw [sub_zero]; exact hMN
          rw [this]; ring
        rw [h2, h4] at h1
        have hN0 : (0 : ℝ) ≤ N := by
          have : 0 < (2 * h - x) * om h x := mul_pos (by linarith) hompos
          linarith
        have h5 := mul_le_mul_of_nonneg_left hD' (by positivity : 0 ≤ 4 * h * (N : ℝ))
        rw [hA] at h1
        linarith
      · -- leaves at a vertex of degree `x > h`
        have h1 := hleaf hc00
        have h2 : ((2 * h - 1) * (2 * h - x) - c) * om h x < (2 * h - 1) * (2 * (h - 1) ^ 2 - (x - 1) ^ 2) := by
          refine hD.trans_lt (mul_lt_mul_of_pos_left ?_ hc')
          unfold Phi at h1
          linarith
        rcases le_total (2 * (x : ℝ)) (2 * h + 1) with h5 | h5
        · have f := R4_1 (x := x) (h := h) (c := c) (by linarith) (by linarith) hc0R (by linarith)
            (by linarith)
          rw [om_small hh0 h5] at h2
          linarith
        · have f := R4_2 (x := x) (h := h) (c := c) (by linarith) (by linarith) hc0R (by linarith)
            (by linarith)
          have e := om_big hh0 h5
          have h6 := mul_lt_mul_of_pos_left h2 (by linarith : 0 < 4 * h)
          have h7 : 4 * h * (((2 * h - 1) * (2 * h - x) - c) * om h x) =
              ((2 * h - 1) * (2 * h - x) - c) * ((2 * h - 1) * (2 * x - 1)) := by
            rw [← e]; ring
          rw [h7] at h6
          linarith

end Bound44
