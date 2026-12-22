import GraphConjectures.RandicRadius.Reduce

/-!
# Inequalities between square roots of integers
-/

namespace RandicRadius

/-- the four numbers `√(d-1)`, `√d` etc. -/
theorem roots {d : ℕ} (hd : 2 ≤ d) : ∃ a b : ℝ, 0 < a ∧ a < b ∧ a ^ 2 = d - 1 ∧ b ^ 2 = d ∧ 1 ≤ a ∧
    gg d = 1 / b ∧ ee d = b - a ∧ DD d = 1 / a - 1 / b := by
  have h1 : ((d - 1 : ℕ) : ℝ) = d - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ d)]; ring
  have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨√((d - 1 : ℕ) : ℝ), √(d : ℝ), ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · rw [h1]; exact Real.sqrt_pos.2 (by linarith)
  · rw [h1]; exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  · rw [h1, Real.sq_sqrt (by linarith)]
  · rw [Real.sq_sqrt (by linarith)]
  · rw [h1]; exact Real.one_le_sqrt.2 (by linarith)

theorem DD_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 1 / a - 1 / b = (b - a) / (a * b) := by field_simp

theorem ee_anti {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : ee n ≤ ee m := by
  rcases Nat.lt_or_ge m 2 with h | h
  · have : m = 1 := by omega
    subst this
    unfold ee
    have h1 : √(n : ℝ) ≤ √((n - 1 : ℕ) : ℝ) + 1 := by
      have h2 : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : n = n - 1 + 1)
      have h3 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (n - 1))
      have h4 := Real.sqrt_nonneg ((n - 1 : ℕ) : ℝ)
      refine (Real.sqrt_le_left (by linarith)).2 ?_
      nlinarith
    simp; linarith
  · obtain ⟨a, b, ha, hab, ha2, hb2, -, -, he, -⟩ := roots h
    obtain ⟨c, d, hc, hcd, hc2, hd2, -, -, he', -⟩ := roots (h.trans hmn)
    have hmnR : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have h1 : a ≤ c := by nlinarith
    have h2 : b ≤ d := by nlinarith
    rw [he, he']
    have e1 : (b - a) * (b + a) = 1 := by nlinarith
    have e2 : (d - c) * (d + c) = 1 := by nlinarith
    by_contra hcon
    push Not at hcon
    nlinarith

/-- `√(δ(δ-1)) - (δ-1)` increases with `δ` -/
theorem mono_f {α β a b : ℝ} (hα : 0 < α) (hαβ : α < β) (ha : 0 < a) (hab : a < b) (h1 : β ^ 2 = α ^ 2 + 1)
    (h2 : b ^ 2 = a ^ 2 + 1) (h : α ≤ a) : α * (β - α) ≤ a * (b - a) := by
  have e1 : (β - α) * (β + α) = 1 := by nlinarith
  have e2 : (b - a) * (b + a) = 1 := by nlinarith
  have hβ : 0 < β := hα.trans hαβ
  have h3 : α * b ≤ a * β := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [mul_pos hα ha]
  have h4 : α * (b + a) ≤ a * (β + α) := by nlinarith
  have p1 : 0 < β - α := by linarith
  have p2 : 0 < b - a := by linarith
  calc α * (β - α) = α * (β - α) * ((b - a) * (b + a)) := by rw [e2]; ring
    _ = (α * (b + a)) * ((β - α) * (b - a)) := by ring
    _ ≤ (a * (β + α)) * ((β - α) * (b - a)) := mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = a * (b - a) * ((β - α) * (β + α)) := by ring
    _ = a * (b - a) := by rw [e1]; ring

/-- (c2): the contribution of a neighbour without a leaf -/
theorem num_c2 {δ d k : ℕ} (hδ : 2 ≤ δ) (hd : δ ≤ d) (hk : k ≤ δ - 1) :
    gg δ * gg d / 2 ≤ gg δ * ee d - DD d * (k * (DD δ / 2)) := by
  obtain ⟨α, β, hα, hαβ, hα2, hβ2, -, hg, -, hD⟩ := roots hδ
  obtain ⟨a, b, ha, hab, ha2, hb2, -, hg', he, hD'⟩ := roots (hδ.trans hd)
  have hdR : (δ : ℝ) ≤ d := by exact_mod_cast hd
  have hβ : 0 < β := hα.trans hαβ
  have hb : 0 < b := ha.trans hab
  have h1 : α ≤ a := by nlinarith
  have hf := mono_f hα hαβ ha hab (by linarith) (by linarith) h1
  have hDn := DD_nonneg hδ
  have hDn' := DD_nonneg (hδ.trans hd)
  have hkR : (k : ℝ) ≤ δ - 1 := by
    have : ((k + 1 : ℕ) : ℝ) ≤ δ := by exact_mod_cast (by omega : k + 1 ≤ δ)
    push_cast at this; linarith
  have h2 : (k : ℝ) * (DD δ / 2) ≤ α * (β - α) / (2 * β) := by
    calc (k : ℝ) * (DD δ / 2) ≤ (δ - 1) * (DD δ / 2) := mul_le_mul_of_nonneg_right hkR (by linarith)
      _ = α ^ 2 * ((β - α) / (α * β) / 2) := by rw [hD, DD_eq hα hβ, hα2]
      _ = _ := by field_simp
  have h3 : α * (β - α) / (2 * β) ≤ a * (b - a) / (2 * β) := by
    apply div_le_div_of_nonneg_right hf (by positivity)
  have h4 : DD d * (k * (DD δ / 2)) ≤ (b - a) / (a * b) * (a * (b - a) / (2 * β)) := by
    rw [← DD_eq ha hb, ← hD']
    exact mul_le_mul_of_nonneg_left (h2.trans h3) hDn'
  have h5 : (b - a) / (a * b) * (a * (b - a) / (2 * β)) = 1 / β * ((b - a) - 1 / (2 * b)) := by
    field_simp
    nlinarith
  rw [h5] at h4
  rw [hg, hg', he]
  have h6 : 1 / β * (1 / b) / 2 = 1 / β * (1 / (2 * b)) := by field_simp
  rw [h6]
  linarith

theorem num_del_key0 {α β p : ℝ} (hα : 1 ≤ α) (hαβ : α < β) (hp : α * β ≤ p) :
    β * (α * (β - α) / 2) ≤ p * (β - 1) := by
  have h3 : α * β * (β - 1) ≤ p * (β - 1) := mul_le_mul_of_nonneg_right hp (by linarith)
  have h4 : β - α ≤ 2 * (β - 1) := by linarith
  have h5 : 0 < α * β := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h4 h5.le]

theorem num_del_key1 {α β p D E : ℝ} (hα : 1 ≤ α) (hαβ : α < β) (hp : α * β ≤ p) (h1 : α ^ 2 = D - 1)
    (h2 : β ^ 2 = D) (h3 : p ^ 2 = (E - 1) * E) (hE : 3 ≤ E) (hD : D = 2 ∨ 3 ≤ D) :
    β * ((β - 1) + α * (β - α) / 2) ≤ p * (β - 1) := by
  have h4 : α * (β - α) ≤ 1 / 2 := by nlinarith [sq_nonneg (β - α)]
  have h5 : β / 4 ≤ (β - 1) * (p - β) := by
    rcases hD with rfl | hD
    · have b1 : 1.414 < β := by nlinarith
      have b2 : β < 1.4143 := by nlinarith
      have hp0 : 0 < p := by nlinarith
      have b3 : 2.449 < p := by nlinarith
      nlinarith
    · have b1 : 1.732 < β := by nlinarith
      have b2 : 1.414 < α := by nlinarith
      have b3 : β * (α - 1) ≤ p - β := by linarith
      have b4 : (0.732 : ℝ) * 0.414 ≤ (β - 1) * (α - 1) := by
        apply mul_le_mul <;> linarith
      have b5 := mul_le_mul_of_nonneg_left b3 (by linarith : (0 : ℝ) ≤ β - 1)
      nlinarith
  nlinarith

/-- the contribution of a neighbour with at most one leaf when `v` is deleted -/
theorem num_del {δ d k l : ℕ} (hδ : 2 ≤ δ) (hd : δ ≤ d) (hk : k ≤ δ - 1) (hl : l ≤ 1) (hl3 : l = 1 → 3 ≤ d) :
    ee d / δ ≤ gg δ * ee d - DD d * (l * (1 - gg δ) + k * (DD δ / 2)) := by
  obtain ⟨α, β, hα, hαβ, hα2, hβ2, hα1, hg, -, hD⟩ := roots hδ
  obtain ⟨a, b, ha, hab, ha2, hb2, -, hg', he, hD'⟩ := roots (hδ.trans hd)
  have hdR : (δ : ℝ) ≤ d := by exact_mod_cast hd
  have hβ : 0 < β := hα.trans hαβ
  have hb : 0 < b := ha.trans hab
  have h1 : α ≤ a := by nlinarith
  have h1' : β ≤ b := by nlinarith
  have hDn := DD_nonneg hδ
  have hDn' := DD_nonneg (hδ.trans hd)
  have hkR : (k : ℝ) ≤ δ - 1 := by
    have : ((k + 1 : ℕ) : ℝ) ≤ δ := by exact_mod_cast (by omega : k + 1 ≤ δ)
    push_cast at this; linarith
  have h2 : (k : ℝ) * (DD δ / 2) ≤ α * (β - α) / (2 * β) := by
    calc (k : ℝ) * (DD δ / 2) ≤ (δ - 1) * (DD δ / 2) := mul_le_mul_of_nonneg_right hkR (by linarith)
      _ = α ^ 2 * ((β - α) / (α * β) / 2) := by rw [hD, DD_eq hα hβ, hα2]
      _ = _ := by field_simp
  have hab1 : α * β ≤ a * b := mul_le_mul h1 h1' hβ.le ha.le
  -- the main inequality
  have key : β * (l * (β - 1) + α * (β - α) / 2) ≤ a * b * (β - 1) := by
    have hl' : l = 0 ∨ l = 1 := by omega
    rcases hl' with rfl | rfl
    · have := num_del_key0 hα1 hαβ hab1
      push_cast; rw [zero_mul, zero_add]; exact this
    · have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hl3 rfl
      have hD23 : (δ : ℝ) = 2 ∨ (3 : ℝ) ≤ δ := by
        rcases Nat.lt_or_ge δ 3 with h7 | h7
        · left; exact_mod_cast (by omega : δ = 2)
        · right; exact_mod_cast h7
      have := num_del_key1 (p := a * b) (E := d) hα1 hαβ hab1 hα2 hβ2 (by rw [mul_pow, ha2, hb2]) hd3 hD23
      push_cast; rw [one_mul]; exact this
  have hba : 0 < b - a := by linarith
  have hab0 : 0 < a * b := by positivity
  have h8 : DD d * (l * (1 - gg δ) + k * (DD δ / 2)) ≤
      (b - a) / (a * b) * (l * (1 - 1 / β) + α * (β - α) / (2 * β)) := by
    rw [← DD_eq ha hb, ← hD', hg]
    exact mul_le_mul_of_nonneg_left (by linarith) hDn'
  have h9 : (b - a) / (a * b) * (l * (1 - 1 / β) + α * (β - α) / (2 * β)) =
      (b - a) / (a * b) * (β * (l * (β - 1) + α * (β - α) / 2)) / β ^ 2 := by
    field_simp
  have h10 : (b - a) / (a * b) * (β * (l * (β - 1) + α * (β - α) / 2)) / β ^ 2 ≤
      (b - a) / (a * b) * (a * b * (β - 1)) / β ^ 2 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left key (by positivity)
  have h11 : (b - a) / (a * b) * (a * b * (β - 1)) / β ^ 2 = 1 / β * (b - a) - (b - a) / β ^ 2 := by
    field_simp
  rw [he, hg, ← hβ2]
  rw [hg] at h8
  linarith

theorem gg4 : gg 4 = 1 / 2 := by
  unfold gg
  rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- the last step for `δ = 4` -/
theorem num_end4 {d l : ℕ} (hd : 4 ≤ d) (hl : l ≤ 1) :
    ee d / 3 ≤ gg 4 * ee d - DD d * (l * (1 - gg 4) + (2 : ℕ) * (DD 4 / 2)) := by
  obtain ⟨a, b, ha, hab, ha2, hb2, -, -, he, hD'⟩ := roots (by omega : 2 ≤ d)
  have hb : 0 < b := ha.trans hab
  have hdR : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have h3 : gg 3 ^ 2 = 1 / 3 := by rw [gg_sq]; norm_num
  have h30 := gg_nonneg 3
  have hD4 : DD 4 = gg 3 - 1 / 2 := by unfold DD; rw [gg4]
  have hlR : (l : ℝ) ≤ 1 := by exact_mod_cast hl
  have hp : 0 < a * b := by positivity
  have h12 : gg 3 * 6 ≤ a * b := by
    apply le_of_sq_le_sq _ hp.le
    rw [mul_pow, mul_pow, h3, ha2, hb2]; nlinarith
  have h1 : (l : ℝ) * (1 - gg 4) + (2 : ℕ) * (DD 4 / 2) ≤ gg 3 := by
    rw [hD4, gg4]; push_cast; linarith
  have h2 : DD d * (l * (1 - gg 4) + (2 : ℕ) * (DD 4 / 2)) ≤ (b - a) / (a * b) * gg 3 := by
    rw [← DD_eq ha hb, ← hD']
    exact mul_le_mul_of_nonneg_left h1 (DD_nonneg (by omega))
  have h4 : (b - a) / (a * b) * gg 3 ≤ (b - a) / 6 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hp (by norm_num)]
    nlinarith
  rw [gg4, he]
  rw [gg4] at h2
  linarith

/-- the last step for `δ = 3` -/
theorem num_end3 {d l : ℕ} (hd : 3 ≤ d) (hl : l ≤ 1) :
    ee d * (√3 / 4 + √2 / 4 - √2 * √3 / 6) ≤ gg 3 * ee d - DD d * (l * (1 - gg 3) + (1 : ℕ) * (DD 3 / 2)) := by
  obtain ⟨a, b, ha, hab, ha2, hb2, -, -, he, hD'⟩ := roots (by omega : 2 ≤ d)
  have hb : 0 < b := ha.trans hab
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hlR : (l : ℝ) ≤ 1 := by exact_mod_cast hl
  have hp : 0 < a * b := by positivity
  have s2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have s3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have p2 : 0 < √(2 : ℝ) := by positivity
  have p3 : 0 < √(3 : ℝ) := by positivity
  have g3 : gg 3 = √3 / 3 := by
    unfold gg; push_cast
    rw [div_eq_div_iff p3.ne' (by norm_num)]; nlinarith
  have g2 : gg 2 = √2 / 2 := by
    unfold gg; push_cast
    rw [div_eq_div_iff p2.ne' (by norm_num)]; nlinarith
  have hD3 : DD 3 = √2 / 2 - √3 / 3 := by unfold DD; rw [show 3 - 1 = 2 by rfl, g2, g3]
  have u3 : √(3 : ℝ) < 2 := by nlinarith
  have h1 : (l : ℝ) * (1 - gg 3) + (1 : ℕ) * (DD 3 / 2) ≤ 1 - √3 / 2 + √2 / 4 := by
    rw [hD3, g3]; push_cast; nlinarith
  have h6 : √2 * √3 ≤ a * b := by
    apply le_of_sq_le_sq _ hp.le
    rw [mul_pow, mul_pow, s2, s3, ha2, hb2]; nlinarith
  have h0 : 0 ≤ 1 - √3 / 2 + √2 / 4 := by linarith
  have h2 : DD d * (l * (1 - gg 3) + (1 : ℕ) * (DD 3 / 2)) ≤ (b - a) / (a * b) * (1 - √3 / 2 + √2 / 4) := by
    rw [← DD_eq ha hb, ← hD']
    exact mul_le_mul_of_nonneg_left h1 (DD_nonneg (by omega))
  have h4 : (b - a) / (a * b) * (1 - √3 / 2 + √2 / 4) ≤ (b - a) / (√2 * √3) * (1 - √3 / 2 + √2 / 4) := by
    apply mul_le_mul_of_nonneg_right _ h0
    apply div_le_div_of_nonneg_left (by linarith) (by positivity) h6
  have h5 : (b - a) / (√2 * √3) * (1 - √3 / 2 + √2 / 4) = (b - a) * (√2 * √3 / 6 - √2 / 4 + √3 / 12) := by
    have : (1 : ℝ) / (√2 * √3) = √2 * √3 / 6 := by
      rw [div_eq_div_iff (by positivity) (by norm_num)]; nlinarith
    calc (b - a) / (√2 * √3) * (1 - √3 / 2 + √2 / 4) =
        (b - a) * ((1 / (√2 * √3)) * (1 - √3 / 2 + √2 / 4)) := by ring
      _ = (b - a) * (√2 * √3 / 6 * (1 - √3 / 2 + √2 / 4)) := by rw [this]
      _ = (b - a) * (√2 * √3 / 6 - √2 * √3 ^ 2 / 12 + √2 ^ 2 * √3 / 24) := by ring
      _ = _ := by rw [s2, s3]; ring
  rw [g3, he] at *
  rw [h5] at h4
  linarith

theorem num_end3' {d : ℕ} (hd : 3 ≤ d) :
    1 / 2 + ee d ≤ gg 3 + 2 * (ee d * (√3 / 4 + √2 / 4 - √2 * √3 / 6)) := by
  have s2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have s3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have p2 : 0 < √(2 : ℝ) := by positivity
  have p3 : 0 < √(3 : ℝ) := by positivity
  have g3 : gg 3 = √3 / 3 := by
    unfold gg; push_cast
    rw [div_eq_div_iff p3.ne' (by norm_num)]; nlinarith
  have h1 : ee d ≤ √3 - √2 := by
    have := ee_anti (by norm_num) hd
    unfold ee at this ⊢
    rw [show 3 - 1 = 2 by rfl] at this
    push_cast at this ⊢; exact this
  have b1 : √(2 : ℝ) < 1.4143 := by nlinarith
  have b2 : √(3 : ℝ) < 1.7321 := by nlinarith
  have b3 : 1.414 < √(2 : ℝ) := by nlinarith
  have b4 : 1.732 < √(3 : ℝ) := by nlinarith
  have h2 : 0 ≤ 1 - 2 * (√3 / 4 + √2 / 4 - √2 * √3 / 6) := by nlinarith
  have h3 := mul_le_mul_of_nonneg_right h1 h2
  have h4 : (√3 - √2) * (1 - 2 * (√3 / 4 + √2 / 4 - √2 * √3 / 6)) = √3 / 3 - 1 / 2 := by
    have : (√3 - √2) * (1 - 2 * (√3 / 4 + √2 / 4 - √2 * √3 / 6)) =
        √3 - √2 - √3 ^ 2 / 2 + √2 ^ 2 / 2 + √2 * √3 ^ 2 / 3 - √2 ^ 2 * √3 / 3 := by ring
    rw [this, s2, s3]; ring
  rw [g3]; linarith

end RandicRadius
