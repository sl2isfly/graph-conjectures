import Mathlib

namespace Bound46

/-- One neighbour type.  `q ∈ (p1/1024, p2/1024]`, shift `c = -C/100`, slope `β = b/16`. -/
def chkD (p1 p2 C x M b dm D : ℤ) : Bool :=
  let R := (p1 - 1024 * x) * (100 * x - C) * 16 + b * (x * D - M) * 102400
  decide (x * (100 * D - C) * 16384 ≤ R) ||
  (let h := 2 * (x * x + D * D) * 1048576 - p2 * p2 + 4096 * p2
   let S0 := x + (D - 1) * dm
   if 0 < h then
     let t := 16 * x * x * D * D * 1048576 - M * D * h
     decide (t ≤ (x + D - 1) * x * h) ||
       decide (x * (100 * min S0 ((t - 1) / (x * h)) - C * D) * 16777216
         ≤ R * max (p1 - 1024 * D) 1024)
   else decide (x * (100 * S0 - C * D) * 16777216 ≤ R * max (p1 - 1024 * D) 1024))

def slopes : List ℤ := [16, 8, 24, 4, 32, 48, 18, 0, 12, 20, 17, 64, 14, 10, 80]

def chkM (p1 p2 C x dm M : ℤ) : Bool :=
  slopes.any fun b => (List.range dm.toNat).all fun k => chkD p1 p2 C x M b dm (k + 1)

def chkX (p1 p2 C x : ℤ) : Bool :=
  let dm := (p2 - 1024) / 1024
  (List.range (x * dm - x + 1).toNat).all fun k => chkM p1 p2 C x dm (x + k)

def chkBox (p1 p2 C : ℤ) : Bool :=
  (List.range ((p2 - 1024) / 1024).toNat).all fun k => chkX p1 p2 C (k + 1)

def boxes : List (ℤ × ℤ × ℤ) :=
  [(3584,4096,86), (4096,4509,75), (4509,4556,0), (4556,4749,56), (4749,4916,0), (4916,5119,66),
   (5119,5192,61), (5192,5370,70), (5370,5474,0), (5474,5719,68), (5719,5933,73), (5933,6092,49),
   (6092,6144,17), (6144,6392,50), (6392,6582,32), (6582,6791,19), (6791,6988,40), (6988,7188,56),
   (7188,7384,44), (7384,7578,49), (7578,7788,25), (7788,8007,44), (8007,8103,0), (8103,8192,0)]

def boxesX : List (ℤ × ℤ × ℤ) :=
  [(5,8192,8547), (5,8547,8818), (5,8818,9081), (5,9081,9247), (5,9247,9441), (5,9441,9736),
   (6,8192,8993), (6,8993,9623), (6,9623,10194), (6,10194,10590), (6,10590,10944),
   (7,8192,10105), (7,10105,11062), (7,11062,11781), (7,11781,12309),
   (8,8704,11415), (8,11415,12713), (8,12713,13552),
   (9,9728,12865), (9,12865,14400), (9,14400,15280),
   (10,10752,14387), (10,14387,16113), (11,11776,15808), (11,15808,17722),
   (12,12800,17279), (12,17279,19309), (13,13824,18707), (13,18707,20898)]

/-- The last step of the soundness proof: an upper bound `Sm` for `S` gives the bound for `z`. -/
theorem finish {p1 C x M b D S Sm : ℤ} {q z : ℝ}
    (hx : 1 ≤ x) (hC0 : 0 ≤ C) (hC : C < 100) (hD : 1 ≤ D)
    (h1 : (p1 : ℝ) / 1024 < q) (hDq : (D : ℝ) + 1 ≤ q)
    (hS1 : D ≤ S) (hSm : S ≤ Sm)
    (hz2 : (q - D) * z ≤ S - C / 100 * D)
    (hc : x * (100 * Sm - C * D) * 16777216 ≤
      ((p1 - 1024 * x) * (100 * x - C) * 16 + b * (x * D - M) * 102400) * max (p1 - 1024 * D) 1024) :
    (x : ℝ) * z ≤ ((p1 : ℝ) / 1024 - x) * (x - C / 100) + b / 16 * (x * D - M) := by
  set Rr : ℝ := ((p1 : ℝ) / 1024 - x) * (x - C / 100) + b / 16 * (x * D - M) with hRr
  have hxR : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hDR : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hC0R : (0 : ℝ) ≤ C := by exact_mod_cast hC0
  have hCR : (C : ℝ) < 100 := by exact_mod_cast hC
  have hS1R : (D : ℝ) ≤ S := by exact_mod_cast hS1
  have hSmR : (S : ℝ) ≤ Sm := by exact_mod_cast hSm
  set L : ℝ := max ((p1 : ℝ) / 1024 - D) 1 with hL
  have hL1 : (1 : ℝ) ≤ L := le_max_right _ _
  have hLq : L ≤ q - D := by
    apply max_le <;> linarith
  have hcR : (x : ℝ) * (100 * Sm - C * D) * 16777216 ≤
      (((p1 : ℝ) - 1024 * x) * (100 * x - C) * 16 + b * (x * D - M) * 102400) *
        max ((p1 : ℝ) - 1024 * D) 1024 := by exact_mod_cast hc
  have hmax : max ((p1 : ℝ) - 1024 * D) 1024 = 1024 * L := by
    rw [hL, mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1024)]
    congr 1 <;> ring
  have hR' : (((p1 : ℝ) - 1024 * x) * (100 * x - C) * 16 + b * (x * D - M) * 102400) = 1638400 * Rr := by
    rw [hRr]; ring
  rw [hmax, hR'] at hcR
  have hkey : (x : ℝ) * (Sm - C / 100 * D) ≤ Rr * L := by nlinarith
  have hCD : (C : ℝ) / 100 * D ≤ D := by nlinarith
  have hnn : 0 ≤ (Sm : ℝ) - C / 100 * D := by linarith
  have hRnn : 0 ≤ Rr := by
    have : 0 ≤ Rr * L := le_trans (mul_nonneg (by linarith) hnn) hkey
    exact nonneg_of_mul_nonneg_left this (by linarith)
  by_cases hz : z < 0
  · have : (x : ℝ) * z ≤ 0 := by nlinarith
    linarith
  · push Not at hz
    have h3 : L * z ≤ Sm - C / 100 * D := by
      have : L * z ≤ (q - D) * z := mul_le_mul_of_nonneg_right hLq hz
      linarith
    have h4 : (x : ℝ) * z * L ≤ Rr * L := by
      have := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ x)
      linarith
    exact le_of_mul_le_mul_right h4 (by linarith)

theorem chkD_sound {p1 p2 C x M b dm D S : ℤ} {q z : ℝ} (h : chkD p1 p2 C x M b dm D = true)
    (hx : 1 ≤ x) (hC0 : 0 ≤ C) (hC : C < 100) (hD : 1 ≤ D) (hM : 0 ≤ M)
    (h1 : (p1 : ℝ) / 1024 < q) (h2 : q ≤ (p2 : ℝ) / 1024) (hq2 : 2 ≤ q) (hDq : (D : ℝ) + 1 ≤ q)
    (hS1 : x + D - 1 ≤ S) (hS2 : S ≤ x + (D - 1) * dm)
    (hE : ((M : ℝ) / x + S / D) * (2 * x ^ 2 + 2 * D ^ 2 - q ^ 2 + 4 * q) < 16 * x * D)
    (hz1 : z ≤ D - C / 100) (hz2 : (q - D) * z ≤ S - C / 100 * D) :
    (x : ℝ) * z ≤ ((p1 : ℝ) / 1024 - x) * (x - C / 100) + b / 16 * (x * D - M) := by
  have hxR : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hDR : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hMR : (0 : ℝ) ≤ M := by exact_mod_cast hM
  have hDS : D ≤ S := by linarith
  unfold chkD at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · have hR : (x : ℝ) * (100 * D - C) * 16384 ≤
        ((p1 : ℝ) - 1024 * x) * (100 * x - C) * 16 + b * (x * D - M) * 102400 := by exact_mod_cast h
    have : (x : ℝ) * z ≤ x * (D - C / 100) := mul_le_mul_of_nonneg_left hz1 (by linarith)
    nlinarith
  · split_ifs at h with hh
    · simp only [Bool.or_eq_true, decide_eq_true_eq] at h
      -- the edge condition gives an upper bound for S
      set hZ : ℤ := 2 * (x * x + D * D) * 1048576 - p2 * p2 + 4096 * p2 with hhZ
      have hlt : S * x * hZ < 16 * x * x * D * D * 1048576 - M * D * hZ := by
        have hHq : ((hZ : ℝ)) / 1048576 ≤ 2 * x ^ 2 + 2 * D ^ 2 - q ^ 2 + 4 * q := by
          rw [hhZ]; push_cast
          nlinarith [mul_nonneg (sub_nonneg.2 h2) (by linarith : (0 : ℝ) ≤ q + (p2 : ℝ) / 1024 - 4)]
        have hhR : (0 : ℝ) < hZ := by exact_mod_cast hh
        have hSR : (0 : ℝ) < S := by
          have : (D : ℝ) ≤ S := by exact_mod_cast hDS
          linarith
        have hpos : 0 ≤ (M : ℝ) / x + S / D := by positivity
        have h5 : ((M : ℝ) / x + S / D) * (hZ / 1048576) < 16 * x * D :=
          lt_of_le_of_lt (mul_le_mul_of_nonneg_left hHq hpos) hE
        have h6 : ((M : ℝ) * D + S * x) * hZ < 16 * x * x * D * D * 1048576 := by
          have e : ((M : ℝ) / x + S / D) * (hZ / 1048576) * (x * D * 1048576) = ((M : ℝ) * D + S * x) * hZ := by
            field_simp
          have := mul_lt_mul_of_pos_right h5 (by positivity : (0 : ℝ) < x * D * 1048576)
          rw [e] at this
          linarith
        have h7 : ((M * D + S * x) * hZ : ℤ) < 16 * x * x * D * D * 1048576 := by exact_mod_cast h6
        linarith
      rcases h with h | h
      · exfalso
        have : (x + D - 1) * x * hZ ≤ S * x * hZ := by
          have : 0 ≤ x * hZ := by positivity
          nlinarith
        linarith
      · refine finish hx hC0 hC hD h1 hDq hDS ?_ hz2 h
        refine le_min hS2 ?_
        rw [Int.le_ediv_iff_mul_le (by positivity)]
        have : S * (x * hZ) = S * x * hZ := by ring
        omega
    · simp only [decide_eq_true_eq] at h
      exact finish hx hC0 hC hD h1 hDq hDS hS2 hz2 h


theorem chkX_sound {p1 p2 C x : ℤ} {q : ℝ} (h : chkX p1 p2 C x = true)
    (hx : 1 ≤ x) (hC0 : 0 ≤ C) (hC : C < 100)
    (h1 : (p1 : ℝ) / 1024 < q) (h2 : q ≤ (p2 : ℝ) / 1024) (hq2 : 2 ≤ q)
    {ι : Type*} (T : Finset ι) (D S : ι → ℤ) (z : ι → ℝ) (Δ : ℤ) (hΔ : (Δ : ℝ) + 1 ≤ q)
    (hcard : (T.card : ℤ) = x)
    (hD : ∀ i ∈ T, 1 ≤ D i ∧ D i ≤ Δ)
    (hS : ∀ i ∈ T, x + D i - 1 ≤ S i ∧ S i ≤ x + (D i - 1) * Δ)
    (hE : ∀ i ∈ T, (((∑ j ∈ T, D j : ℤ) : ℝ) / x + S i / D i) *
      (2 * x ^ 2 + 2 * D i ^ 2 - q ^ 2 + 4 * q) < 16 * x * D i)
    (hz1 : ∀ i ∈ T, z i ≤ D i - C / 100)
    (hz2 : ∀ i ∈ T, (q - D i) * z i ≤ S i - C / 100 * D i)
    (hsum : (q - x) * (x - C / 100) ≤ ∑ i ∈ T, z i) : False := by
  set M : ℤ := ∑ j ∈ T, D j with hM
  set dm : ℤ := (p2 - 1024) / 1024 with hdm
  have hxR : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hCR : (C : ℝ) < 100 := by exact_mod_cast hC
  have hC0R : (0 : ℝ) ≤ C := by exact_mod_cast hC0
  have hΔdm : Δ ≤ dm := by
    rw [hdm, Int.le_ediv_iff_mul_le (by norm_num)]
    have : ((Δ * 1024 : ℤ) : ℝ) ≤ ((p2 - 1024 : ℤ) : ℝ) := by
      push_cast
      have : q * 1024 ≤ p2 := by
        have := mul_le_mul_of_nonneg_right h2 (by norm_num : (0 : ℝ) ≤ 1024)
        rwa [div_mul_cancel₀ _ (by norm_num : (1024 : ℝ) ≠ 0)] at this
      nlinarith
    exact_mod_cast this
  have hxM : x ≤ M := by
    rw [hM, ← hcard]
    calc (T.card : ℤ) = ∑ _j ∈ T, (1 : ℤ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i hi => (hD i hi).1
  have hMx : M ≤ x * dm := by
    rw [hM, ← hcard]
    calc ∑ j ∈ T, D j ≤ ∑ _j ∈ T, dm := Finset.sum_le_sum fun i hi => ((hD i hi).2).trans hΔdm
      _ = _ := by simp
  -- the check for this `M`
  unfold chkX at h
  simp only [List.all_eq_true, List.mem_range] at h
  have hk := h (M - x).toNat (by rw [← hdm]; omega)
  rw [show x + ((M - x).toNat : ℤ) = M by omega] at hk
  unfold chkM at hk
  simp only [List.any_eq_true, List.all_eq_true, List.mem_range] at hk
  obtain ⟨b, -, hb⟩ := hk
  -- bound for every neighbour
  have hbound : ∀ i ∈ T, (x : ℝ) * z i ≤
      ((p1 : ℝ) / 1024 - x) * (x - C / 100) + b / 16 * (x * D i - M) := by
    intro i hi
    obtain ⟨hD1, hD2⟩ := hD i hi
    have hb' := hb (D i - 1).toNat (by rw [← hdm]; omega)
    rw [show (((D i - 1).toNat : ℤ) + 1) = D i by omega] at hb'
    have hDq : ((D i : ℤ) : ℝ) + 1 ≤ q := by
      have : ((D i : ℤ) : ℝ) ≤ Δ := by exact_mod_cast hD2
      linarith
    refine chkD_sound hb' hx hC0 hC hD1 (by omega) h1 h2 hq2 hDq (hS i hi).1 ?_ (hE i hi) (hz1 i hi) (hz2 i hi)
    have : (D i - 1) * Δ ≤ (D i - 1) * dm := mul_le_mul_of_nonneg_left hΔdm (by omega)
    linarith [(hS i hi).2]
  have htot : (x : ℝ) * ∑ i ∈ T, z i ≤ x * (((p1 : ℝ) / 1024 - x) * (x - C / 100)) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum hbound).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have e1 : (T.card : ℝ) = x := by exact_mod_cast hcard
    have e2 : ∑ i ∈ T, ((D i : ℤ) : ℝ) = M := by rw [hM]; push_cast; rfl
    rw [e1, e2]; ring
  have h3 : ∑ i ∈ T, z i ≤ ((p1 : ℝ) / 1024 - x) * (x - C / 100) :=
    le_of_mul_le_mul_left htot (by linarith)
  have h4 : ((p1 : ℝ) / 1024 - x) * (x - C / 100) < (q - x) * (x - C / 100) := by
    apply mul_lt_mul_of_pos_right <;> linarith
  linarith

end Bound46
