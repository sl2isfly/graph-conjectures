import GraphConjectures.Bound46.Contradiction

namespace Bound46

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Case A of the argument: `q (q - x) ≥ 8 x`; no averaging over the degrees is needed. -/
theorem caseA {q : ℝ} (hq : 4 ≤ q) {Δ : ℤ} (hΔ : ∀ v, dZ G v ≤ Δ) (hΔq : (Δ : ℝ) + 1 ≤ q)
    (hE : EdgeCond G q) {u : V} {z : V → ℝ} (hu : 1 ≤ dZ G u)
    (hz1 : ∀ w ∈ G.neighborFinset u, z w ≤ dZ G w)
    (hz2 : ∀ w ∈ G.neighborFinset u, (q - dZ G w) * z w ≤ sZ G w)
    (hsum : (q - dZ G u) * dZ G u ≤ ∑ w ∈ G.neighborFinset u, z w)
    (hA : 8 * (dZ G u : ℝ) ≤ q * (q - dZ G u)) : False := by
  have hcard := card_eq (G := G) u
  set x : ℝ := ((dZ G u : ℤ) : ℝ) with hx
  have hx1 : (1 : ℝ) ≤ x := by rw [hx]; exact_mod_cast hu
  have hxq : x + 1 ≤ q := by
    have : x ≤ Δ := by rw [hx]; exact_mod_cast hΔ u
    linarith
  set a : ℝ := q - x with ha
  have ha1 : 1 ≤ a := by linarith
  -- the average degree of the neighbours is at least `a`
  have hma : a ≤ (sZ G u : ℝ) / x := by
    rw [le_div_iff₀ (by linarith)]
    refine hsum.trans ((Finset.sum_le_sum hz1).trans (le_of_eq ?_))
    unfold sZ; push_cast; rfl
  have key : ∀ w ∈ G.neighborFinset u, z w < a := by
    intro w hw
    have hadj := (G.mem_neighborFinset u w).1 hw
    have hD1 : (1 : ℝ) ≤ dZ G w := by exact_mod_cast dZ_pos hadj.symm
    have hDq : (dZ G w : ℝ) + 1 ≤ q := by
      have : (dZ G w : ℝ) ≤ Δ := by exact_mod_cast hΔ w
      linarith
    have h := hE u w hadj
    have hz1' := hz1 w hw
    have hz2' := hz2 w hw
    set D : ℝ := ((dZ G w : ℤ) : ℝ) with hD
    set S : ℝ := ((sZ G w : ℤ) : ℝ) with hS
    rcases lt_or_ge D a with hlt | hge
    · linarith
    · -- `D ≥ a`
      set H : ℝ := 2 * x ^ 2 + 2 * D ^ 2 - q ^ 2 + 4 * q with hH
      have hHpos : 0 < H := by
        rw [hH]; nlinarith [sq_nonneg (x - D), mul_self_nonneg (x + D - q)]
      have hPi : 16 * x * D ^ 2 ≤ a * q * H := by
        have h1 : 0 ≤ (2 * a * q - 16 * x) * (D ^ 2 - a ^ 2) := by
          apply mul_nonneg
          · nlinarith
          · nlinarith
        have h2 : 0 ≤ a * (q + 4) * (x - a) ^ 2 := by positivity
        have h3 : a * q * H - 16 * x * D ^ 2 = (2 * a * q - 16 * x) * (D ^ 2 - a ^ 2) + a * (q + 4) * (x - a) ^ 2 := by
          rw [hH, ha]; ring
        linarith
      have h5 : (a + S / D) * H < 16 * x * D := by
        refine lt_of_le_of_lt ?_ h
        exact mul_le_mul_of_nonneg_right (by linarith) hHpos.le
      have h6 : S * H < a * (q - D) * H := by
        have e : (a + S / D) * H * D = (a * D + S) * H := by field_simp
        have := mul_lt_mul_of_pos_right h5 (by linarith : 0 < D)
        rw [e] at this
        nlinarith
      have h7 : S < a * (q - D) := lt_of_mul_lt_mul_right h6 hHpos.le
      have h8 : (q - D) * z w < (q - D) * a := by linarith
      exact lt_of_mul_lt_mul_left h8 (by linarith)
  have hne : (G.neighborFinset u).Nonempty := by
    rw [← Finset.card_pos]; omega
  have hlt := Finset.sum_lt_sum_of_nonempty hne key
  rw [Finset.sum_const, nsmul_eq_mul] at hlt
  have hc : ((G.neighborFinset u).card : ℝ) = x := by rw [hx]; exact_mod_cast hcard
  rw [hc] at hlt
  linarith

/-- upper bounds (times 1024) for the root of `q (q - x) = 8 x`, `14 ≤ x ≤ 27` -/
def rootBound : ℤ → ℤ
  | 14 => 20162 | 15 => 21275 | 16 => 22381 | 17 => 23482 | 18 => 24576 | 19 => 25666 | 20 => 26752
  | 21 => 27834 | 22 => 28912 | 23 => 29987 | 24 => 31059 | 25 => 32128 | 26 => 33195 | _ => 34260

theorem root_ok : ∀ k < 14, 8 * ((14 + k : ℕ) : ℤ) * 1048576 ≤
    rootBound (14 + k : ℕ) * (rootBound (14 + k : ℕ) - 1024 * (14 + k : ℕ)) ∧
    1024 * ((14 + k : ℕ) : ℤ) ≤ rootBound (14 + k : ℕ) ∧ 2048 ≤ rootBound (14 + k : ℕ) := by decide

set_option maxRecDepth 100000 in
theorem small_ok : ∀ k < 14, ∀ l < 40,
    16 * ((14 + k : ℕ) : ℤ) * ((l + 1 : ℕ) : ℤ) ^ 2 * 1048576 ≤
    (((l + 1 : ℕ) : ℤ) ^ 2 + (l + 1 : ℕ) + (14 + k : ℕ) - 1) *
      (2 * (((14 + k : ℕ) : ℤ) ^ 2 + ((l + 1 : ℕ) : ℤ) ^ 2) * 1048576 - rootBound (14 + k : ℕ) ^ 2 +
        4096 * rootBound (14 + k : ℕ)) := by decide +kernel

/-- The polynomial inequality that excludes `x ≥ 14` when `q (q - x) < 8 x`. -/
theorem large_poly {q : ℝ} {x g : ℤ} (hx : 14 ≤ x) (hxq : (x : ℝ) + 1 ≤ q) (hg : 1 ≤ g)
    (hgq : (g : ℝ) + 1 ≤ q) (hB : q * (q - x) < 8 * x) :
    16 * (x : ℝ) * g ^ 2 ≤ ((g : ℝ) ^ 2 + g + x - 1) * (2 * x ^ 2 + 2 * g ^ 2 - q ^ 2 + 4 * q) := by
  have hgR : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hxR : (14 : ℝ) ≤ x := by exact_mod_cast hx
  have hq8 : q < x + 8 := by
    by_contra hcon
    push Not at hcon
    nlinarith
  rcases le_or_gt 28 x with h28 | h28
  · have h28R : (28 : ℝ) ≤ x := by exact_mod_cast h28
    have hH : 14 * (x : ℝ) + 2 * g ^ 2 ≤ 2 * x ^ 2 + 2 * g ^ 2 - q ^ 2 + 4 * q := by
      nlinarith
    have h1 : ((g : ℝ) ^ 2 + g + x - 1) * (14 * (x : ℝ) + 2 * g ^ 2) ≤
        ((g : ℝ) ^ 2 + g + x - 1) * (2 * x ^ 2 + 2 * g ^ 2 - q ^ 2 + 4 * q) :=
      mul_le_mul_of_nonneg_left hH (by nlinarith)
    have h2 : 16 * (x : ℝ) * g ^ 2 ≤ ((g : ℝ) ^ 2 + g + x - 1) * (14 * (x : ℝ) + 2 * g ^ 2) := by
      have e : ((g : ℝ) ^ 2 + g + x - 1) * (14 * (x : ℝ) + 2 * g ^ 2) - 16 * (x : ℝ) * g ^ 2 =
          (g + x - 1) * (14 * x) + 2 * g ^ 4 + 2 * g ^ 2 * (g - 1) := by ring
      have : 0 ≤ (g + x - 1 : ℝ) * (14 * x) + 2 * g ^ 4 + 2 * g ^ 2 * (g - 1) := by
        have h3 : 0 ≤ (g + x - 1 : ℝ) := by linarith
        have h4 : 0 ≤ (g - 1 : ℝ) := by linarith
        positivity
      linarith
    exact h2.trans h1
  · -- `14 ≤ x ≤ 27`
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, x = ((14 + k : ℕ) : ℤ) := ⟨(x - 14).toNat, by omega⟩
    obtain ⟨l, rfl⟩ : ∃ l : ℕ, g = ((l + 1 : ℕ) : ℤ) := ⟨(g - 1).toNat, by omega⟩
    have hk : k < 14 := by omega
    have hl : l < 40 := by
      have h1 : (((l + 1 : ℕ) : ℤ) : ℝ) < (((14 + k : ℕ) : ℤ) : ℝ) + 7 := by linarith
      have h2 : ((l + 1 : ℕ) : ℤ) < ((14 + k : ℕ) : ℤ) + 7 := by exact_mod_cast h1
      omega
    obtain ⟨hr1, hr2, hr3⟩ := root_ok k hk
    have hs := small_ok k hk l hl
    set R : ℤ := rootBound (14 + k : ℕ) with hR
    generalize hX : ((14 + k : ℕ) : ℤ) = X at *
    generalize hY : ((l + 1 : ℕ) : ℤ) = Y at *
    have hr1' : 8 * (X : ℝ) * 1048576 ≤ R * (R - 1024 * X) := by exact_mod_cast hr1
    have hr2' : 1024 * (X : ℝ) ≤ R := by exact_mod_cast hr2
    have hr3' : (2048 : ℝ) ≤ R := by exact_mod_cast hr3
    have hs' : 16 * (X : ℝ) * (Y : ℝ) ^ 2 * 1048576 ≤ ((Y : ℝ) ^ 2 + Y + X - 1) *
        (2 * ((X : ℝ) ^ 2 + (Y : ℝ) ^ 2) * 1048576 - (R : ℝ) ^ 2 + 4096 * R) := by exact_mod_cast hs
    have hqR : q ≤ R / 1024 := by
      by_contra hcon
      push Not at hcon
      have h1 : (R : ℝ) < 1024 * q := by
        have := mul_lt_mul_of_pos_left hcon (by norm_num : (0 : ℝ) < 1024)
        rwa [mul_div_cancel₀ _ (by norm_num : (1024 : ℝ) ≠ 0)] at this
      have h2 : (R : ℝ) * (R - 1024 * X) ≤ (1024 * q) * (1024 * q - 1024 * X) := by
        apply mul_le_mul <;> nlinarith
      nlinarith
    have hH : (2 * ((X : ℝ) ^ 2 + (Y : ℝ) ^ 2) * 1048576 - (R : ℝ) ^ 2 + 4096 * R) / 1048576 ≤
        2 * X ^ 2 + 2 * Y ^ 2 - q ^ 2 + 4 * q := by
      nlinarith [mul_nonneg (sub_nonneg.2 hqR) (by linarith : (0 : ℝ) ≤ q + (R : ℝ) / 1024 - 4)]
    have hP : 0 ≤ (Y : ℝ) ^ 2 + Y + X - 1 := by nlinarith
    have := mul_le_mul_of_nonneg_left hH hP
    linarith

/-- Range `q > 8`. -/
theorem case_large {q : ℝ} (h8 : 8 < q) {Δ : ℤ} (hΔ : ∀ v, dZ G v ≤ Δ)
    (hΔq : (Δ : ℝ) + 1 ≤ q) (hE : EdgeCond G q) (hloc : LocalData G q 0) : False := by
  obtain ⟨u, z, hu, hz1, hz2, hsum⟩ := hloc
  have hz1' : ∀ w ∈ G.neighborFinset u, z w ≤ dZ G w := by
    intro w hw; have := hz1 w hw; push_cast at this; linarith
  have hz2' : ∀ w ∈ G.neighborFinset u, (q - dZ G w) * z w ≤ sZ G w := by
    intro w hw; have := hz2 w hw; push_cast at this; linarith
  have hsum' : (q - dZ G u) * dZ G u ≤ ∑ w ∈ G.neighborFinset u, z w := by
    push_cast at hsum; linarith
  have hxq : (dZ G u : ℝ) + 1 ≤ q := by
    have : (dZ G u : ℝ) ≤ Δ := by exact_mod_cast hΔ u
    linarith
  have hx1 : (1 : ℝ) ≤ dZ G u := by exact_mod_cast hu
  rcases le_or_gt (8 * (dZ G u : ℝ)) (q * (q - dZ G u)) with hA | hB
  · exact caseA (by linarith) hΔ hΔq hE hu hz1' hz2' hsum' hA
  · have hx5 : 5 ≤ dZ G u := by
      by_contra hcon
      have : dZ G u ≤ 4 := by omega
      have : (dZ G u : ℝ) ≤ 4 := by exact_mod_cast this
      nlinarith
    rcases le_or_gt (dZ G u) 13 with h13 | h14
    · obtain ⟨⟨x, p1, p2⟩, hmem, hx, hp1, hp2⟩ := exists_boxX hx5 h13 h8 hxq hB
      simp only at hx hp1 hp2
      have hall := boxesX_ok
      rw [List.all_eq_true] at hall
      have hbox := hall _ hmem
      simp only at hbox
      rw [hx] at hbox
      exact box_false le_rfl (by norm_num) hp1 hp2 (by linarith) hΔ hΔq hE hu hbox hz1 hz2 hsum
    · -- a neighbour of smallest degree
      have hcard := card_eq (G := G) u
      have hne : (G.neighborFinset u).Nonempty := by
        rw [← Finset.card_pos]; omega
      obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image (G.neighborFinset u) (dZ G) hne
      have hadj := (G.mem_neighborFinset u w).1 hw
      have hg := dZ_pos hadj.symm
      have hgq : (dZ G w : ℝ) + 1 ≤ q := by
        have : (dZ G w : ℝ) ≤ Δ := by exact_mod_cast hΔ w
        linarith
      have hpoly := large_poly (by omega) hxq hg hgq hB
      have h := hE u w hadj
      have hsw := sZ_ge hadj
      have hsu : dZ G u * dZ G w ≤ sZ G u := by
        rw [← hcard]
        have := Finset.card_nsmul_le_sum (G.neighborFinset u) (dZ G) (dZ G w) hmin
        rw [nsmul_eq_mul] at this
        exact this
      have hsw' : (dZ G u : ℝ) + dZ G w - 1 ≤ sZ G w := by exact_mod_cast hsw
      have hsu' : (dZ G u : ℝ) * dZ G w ≤ sZ G u := by exact_mod_cast hsu
      have hgR : (1 : ℝ) ≤ dZ G w := by exact_mod_cast hg
      set x : ℝ := ((dZ G u : ℤ) : ℝ)
      set g : ℝ := ((dZ G w : ℤ) : ℝ)
      set H : ℝ := 2 * x ^ 2 + 2 * g ^ 2 - q ^ 2 + 4 * q with hH
      have hP : 0 < g ^ 2 + g + x - 1 := by nlinarith
      have hHpos : 0 < H := by
        have : 0 < (g ^ 2 + g + x - 1) * H := lt_of_lt_of_le (by positivity) hpoly
        exact (mul_pos_iff_of_pos_left hP).1 this
      have h1 : g ≤ (sZ G u : ℝ) / x := by
        rw [le_div_iff₀ (by linarith)]; linarith
      have h2 : (x + g - 1) / g ≤ (sZ G w : ℝ) / g := by
        apply div_le_div_of_nonneg_right _ (by linarith)
        linarith
      have h3 : (g + (x + g - 1) / g) * H < 16 * x * g :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) hHpos.le) h
      have h4 := mul_lt_mul_of_pos_right h3 (by linarith : 0 < g)
      have e : (g + (x + g - 1) / g) * H * g = (g ^ 2 + g + x - 1) * H := by
        field_simp; ring
      rw [e] at h4
      nlinarith

end Bound46
