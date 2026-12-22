import GraphConjectures.LambdaTwo.Spectral

/-!
# Lower bounds for the Randić index of a cone

`A` is the adjacency matrix of a graph `H` with `N` vertices, `G` is the cone over `H` (one more vertex that is adjacent to
all others). `dg A v` is the degree of `v` in `G`, and `RH A` is the Randić index of `G`.
-/

open Finset

namespace LambdaTwo

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `A` is the adjacency matrix of a simple graph. -/
structure IsAdj (A : V → V → ℝ) : Prop where
  symm : ∀ v w, A v w = A w v
  zero_or_one : ∀ v w, A v w = 0 ∨ A v w = 1
  diag : ∀ v, A v v = 0

/-- The degree in the cone. -/
def dg (A : V → V → ℝ) (v : V) : ℝ := 1 + ∑ w, A v w

/-- The Randić index of the cone. -/
noncomputable def RH (A : V → V → ℝ) : ℝ :=
  ∑ v, 1 / √((Fintype.card V : ℝ) * dg A v) + (∑ v, ∑ w, A v w / √(dg A v * dg A w)) / 2

variable {A : V → V → ℝ}

theorem IsAdj.nonneg (h : IsAdj A) (v w : V) : 0 ≤ A v w := by
  rcases h.zero_or_one v w with h | h <;> rw [h]; norm_num

theorem IsAdj.one_le_dg (h : IsAdj A) (v : V) : 1 ≤ dg A v := by
  have := Finset.sum_nonneg fun w (_ : w ∈ univ) => h.nonneg v w
  unfold dg; linarith

theorem IsAdj.dg_le (h : IsAdj A) (v : V) : dg A v ≤ Fintype.card V := by
  have h1 : ∑ w, A v w ≤ ∑ w, (if w = v then (0 : ℝ) else 1) := by
    refine Finset.sum_le_sum fun w _ => ?_
    split_ifs with hw
    · rw [hw, h.diag]
    · rcases h.zero_or_one v w with h | h <;> rw [h]; norm_num
  have h2 : ∑ w, (if w = v then (0 : ℝ) else 1) = Fintype.card V - 1 := by
    have : ∀ w, (if w = v then (0 : ℝ) else 1) = 1 - if w = v then 1 else 0 := fun w => by split_ifs <;> norm_num
    simp only [this, Finset.sum_sub_distrib]
    simp
  unfold dg; linarith

theorem sum_dg (A : V → V → ℝ) : ∑ v, dg A v = Fintype.card V + ∑ v, ∑ w, A v w := by
  simp [dg, Finset.sum_add_distrib]

/-- The bound of Bollobás and Erdős for cones. -/
theorem sqrt_card_le (h : IsAdj A) [Nonempty V] : √(Fintype.card V : ℝ) ≤ RH A := by
  set N : ℝ := (Fintype.card V : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have h1 : ∀ v w, A v w / √(N * dg A v) ≤ A v w / √(dg A v * dg A w) := fun v w => by
    have hv := h.one_le_dg v; have hw := h.one_le_dg w
    refine div_le_div_of_nonneg_left (h.nonneg v w) (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt ?_)
    nlinarith [h.dg_le w]
  have h2 : ∑ _v : V, 1 / √N ≤ ∑ v, (1 / √(N * dg A v) + (∑ w, A v w / √(N * dg A v)) / 2) := by
    refine Finset.sum_le_sum fun v _ => ?_
    have hv := h.one_le_dg v
    have e1 : ∑ w, A v w / √(N * dg A v) = (dg A v - 1) / √(N * dg A v) := by
      rw [← Finset.sum_div, dg]; ring
    rw [e1, Real.sqrt_mul hN0.le]
    have hs : 0 < √N := Real.sqrt_pos.2 hN0
    have hd : 0 < √(dg A v) := Real.sqrt_pos.2 (by linarith)
    have hq := Real.sq_sqrt (show 0 ≤ dg A v by linarith)
    have : 1 / (√N * √(dg A v)) + (dg A v - 1) / (√N * √(dg A v)) / 2 - 1 / √N =
        (√(dg A v) - 1) ^ 2 / (2 * √N * √(dg A v)) := by
      rw [show (√(dg A v) - 1) ^ 2 = dg A v - 2 * √(dg A v) + 1 by linear_combination hq]
      field_simp; ring
    have := div_nonneg (sq_nonneg (√(dg A v) - 1)) (show 0 ≤ 2 * √N * √(dg A v) by positivity)
    linarith
  have h3 : ∑ _v : V, 1 / √N = √N := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN]
    have := Real.mul_self_sqrt hN0.le
    have hs : 0 < √N := Real.sqrt_pos.2 hN0
    field_simp; linarith
  rw [h3, Finset.sum_add_distrib, ← Finset.sum_div] at h2
  have h4 : ∑ v, ∑ w, A v w / √(N * dg A v) ≤ ∑ v, ∑ w, A v w / √(dg A v * dg A w) :=
    Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun w _ => h1 v w
  unfold RH
  linarith

/-- The form of `A + 1/l`. -/
theorem form_add (A : V → V → ℝ) (c : ℝ) (x : V → ℝ) :
    form (fun v w => A v w + c) x = form A x + c * (∑ v, x v) ^ 2 := by
  have : (∑ v, x v) ^ 2 = ∑ v, ∑ w, x v * x w := by rw [pow_two, Finset.sum_mul_sum]
  rw [this, form, form, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun w _ => by ring

/-- The form of `A` at a vector plus a constant. -/
theorem form_const (h : IsAdj A) (z : V → ℝ) (k : ℝ) :
    form A (fun v => z v + k) = form A z + 2 * k * ∑ v, z v * (dg A v - 1) + k ^ 2 * ∑ v, ∑ w, A v w := by
  have h1 : form A (fun v => z v + k) = form A z + k * ∑ v, ∑ w, z v * A v w + k * ∑ v, ∑ w, A v w * z w +
      k ^ 2 * ∑ v, ∑ w, A v w := by
    simp only [form, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by ring
  have h2 : ∑ v, ∑ w, A v w * z w = ∑ v, ∑ w, z v * A v w := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by rw [h.symm]; ring
  have h3 : ∑ v, ∑ w, z v * A v w = ∑ v, z v * (dg A v - 1) :=
    Finset.sum_congr rfl fun v _ => by rw [← Finset.mul_sum, dg]; ring
  rw [h1, h2, h3]; ring

/-- Linearisation of the weights of the edges of `H`: if `dg v = c · z v ^ 2`, then the edges of `H` contribute at least
`2e/(c s) - zAz/(c s²)`. -/
theorem edges_ge (h : IsAdj A) {c s : ℝ} (hc : 0 < c) (hs : 0 < s) {z : V → ℝ} (hz : ∀ v, 0 < z v)
    (hd : ∀ v, dg A v = c * z v ^ 2) :
    2 * (∑ v, ∑ w, A v w) / (c * s) - form A z / (c * s ^ 2) ≤ ∑ v, ∑ w, A v w / √(dg A v * dg A w) := by
  rw [form, Finset.mul_sum, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [Finset.mul_sum, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  have h1 : √(dg A v * dg A w) = c * (z v * z w) := by
    rw [hd, hd, show c * z v ^ 2 * (c * z w ^ 2) = (c * (z v * z w)) ^ 2 by ring]
    exact Real.sqrt_sq (mul_pos hc (mul_pos (hz v) (hz w))).le
  rw [h1]
  have hp := mul_pos (hz v) (hz w)
  have hv := (hz v).ne'
  have hw := (hz w).ne'
  rcases h.zero_or_one v w with h0 | h0
  · simp [h0]
  · rw [h0]
    have : 1 / (c * (z v * z w)) - (2 * 1 / (c * s) - z v * 1 * z w / (c * s ^ 2)) =
        (z v * z w - s) ^ 2 / (c * s ^ 2 * (z v * z w)) := by field_simp; ring
    have := div_nonneg (sq_nonneg (z v * z w - s)) (show 0 ≤ c * s ^ 2 * (z v * z w) by positivity)
    linarith

/-- The main lower bound. `b` is an upper bound for the form of `A + 1/l`, `E = b - N/l + 1`, `g = √(E/N)`, `e` is twice the
number of edges of `H`. -/
theorem main_bound (h : IsAdj A) [Nonempty V] {l b E g s K : ℝ} (hl : 0 < l) (hs : 0 < s) (hg : 0 < g)
    (hb : ∀ x : V → ℝ, form (fun v w => A v w + 1 / l) x ≤ b * ∑ v, x v ^ 2)
    (hE : E = b - (Fintype.card V : ℝ) / l + 1) (hgE : E = g ^ 2 * Fintype.card V)
    (hK : ∀ z : ℝ, 0 < z → 0 ≤ s ^ 2 * g * (z + 2) + 2 * K * z * (1 + z) - (Fintype.card V : ℝ) / l * z) :
    1 / g + (2 * s - 1) * (∑ v, ∑ w, A v w) / (2 * E * s ^ 2) -
      (K + K ^ 2 / (2 * E) + (1 - s ^ 2 * g) / 2) * (Fintype.card V * (E - 1) - ∑ v, ∑ w, A v w) / (E ^ 2 * s ^ 2)
      ≤ RH A := by
  set N : ℝ := (Fintype.card V : ℝ) with hN
  set e := ∑ v, ∑ w, A v w with he
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have hE0 : 0 < E := by rw [hgE]; positivity
  obtain ⟨z, hz⟩ : ∃ z : V → ℝ, ∀ v, z v = √(dg A v / E) := ⟨_, fun _ => rfl⟩
  have hz0 : ∀ v, 0 < z v := fun v => by
    rw [hz]; exact Real.sqrt_pos.2 (div_pos (by linarith [h.one_le_dg v]) hE0)
  have hzd : ∀ v, dg A v = E * z v ^ 2 := fun v => by
    rw [hz, Real.sq_sqrt (div_nonneg (by linarith [h.one_le_dg v]) hE0.le)]; field_simp
  have hedge := edges_ge h hE0 hs hz0 hzd
  rw [← he] at hedge
  have hapex : ∀ v, 1 / √(N * dg A v) = 1 / (N * g) * (1 / z v) := fun v => by
    have : √(N * dg A v) = N * g * z v := by
      rw [hzd, hgE, show N * (g ^ 2 * N * z v ^ 2) = (N * g * z v) ^ 2 by ring]
      exact Real.sqrt_sq (by have := hz0 v; positivity)
    rw [this]; field_simp
  set S1 := ∑ v, z v with hS1
  set S2 := ∑ v, z v ^ 2 with hS2
  set S3 := ∑ v, z v ^ 3 with hS3
  set Si := ∑ v, 1 / z v with hSi
  have he2 : e = E * S2 - N := by
    have := sum_dg A
    rw [← he, ← hN] at this
    simp only [hzd, ← Finset.mul_sum] at this
    linarith
  have hR : RH A = 1 / (N * g) * Si + (∑ v, ∑ w, A v w / √(dg A v * dg A w)) / 2 := by
    unfold RH
    simp only [← hN, hapex, ← Finset.mul_sum]
    rfl
  obtain ⟨k, hk⟩ : ∃ k, K = k * E := ⟨K / E, by field_simp⟩
  -- the form at `z + k`
  have hform := hb fun v => z v + k
  have e1 : ∑ v, (z v + k) = S1 + k * N := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN]; ring
  have e2 : ∑ v, (z v + k) ^ 2 = S2 + 2 * k * S1 + k ^ 2 * N := by
    simp only [add_sq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN, ← Finset.sum_mul,
      ← Finset.mul_sum]
    rw [← hS1, ← hS2]; ring
  have e3 : ∑ v, z v * (dg A v - 1) = E * S3 - S1 := by
    rw [hS3, hS1, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by rw [hzd]; ring
  rw [form_add, form_const h, e1, e2, e3, ← he] at hform
  -- the sum over the vertices
  have hvert : 0 ≤ s ^ 2 * g * (2 * Si - 3 * N + S2) + 2 * K * (N - S1 - S2 + S3) - N / l * (S2 - 2 * S1 + N) := by
    have : ∀ v, 0 ≤ s ^ 2 * g * (2 * (1 / z v) - 3 + z v ^ 2) + 2 * K * (1 - z v - z v ^ 2 + z v ^ 3) -
        N / l * (z v ^ 2 - 2 * z v + 1) := fun v => by
      have hv := hz0 v
      have h1 := mul_nonneg (div_nonneg (sq_nonneg (z v - 1)) hv.le) (hK (z v) hv)
      have h2 : (z v - 1) ^ 2 / z v * (s ^ 2 * g * (z v + 2) + 2 * K * z v * (1 + z v) - N / l * z v) =
          s ^ 2 * g * (2 * (1 / z v) - 3 + z v ^ 2) + 2 * K * (1 - z v - z v ^ 2 + z v ^ 3) -
          N / l * (z v ^ 2 - 2 * z v + 1) := by field_simp; ring
      linarith
    have h3 := Finset.sum_nonneg fun v (_ : v ∈ univ) => this v
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← hN] at h3
    rw [← hS1, ← hS2, ← hS3, ← hSi] at h3
    linarith
  have hsq : 0 ≤ 1 / l * (N - S1) ^ 2 := by positivity
  -- everything together
  set q := form A z with hq
  have hbE : b = E - 1 + N / l := by rw [hE]; ring
  have key : 0 ≤ 2 * (s ^ 2 * g) * Si - 2 * (s ^ 2 * g) * N + e - q + (2 * k * E + k ^ 2 * E + 1 - s ^ 2 * g) * (N - S2) := by
    have h1 : 2 * (s ^ 2 * g) * Si - 2 * (s ^ 2 * g) * N + e - q + (2 * k * E + k ^ 2 * E + 1 - s ^ 2 * g) * (N - S2) =
        (s ^ 2 * g * (2 * Si - 3 * N + S2) + 2 * K * (N - S1 - S2 + S3) - N / l * (S2 - 2 * S1 + N)) +
        (b * (S2 + 2 * k * S1 + k ^ 2 * N) -
          (q + 2 * k * (E * S3 - S1) + k ^ 2 * e + 1 / l * (S1 + k * N) ^ 2)) + 1 / l * (N - S1) ^ 2 := by
      rw [hbE, hk, he2]; ring
    rw [h1]
    have := sub_nonneg.2 hform
    linarith
  rw [hR]
  have h2 : 1 / (N * g) * Si + (2 * e / (E * s) - q / (E * s ^ 2)) / 2 -
      (1 / g + (2 * s - 1) * e / (2 * E * s ^ 2) - (K + K ^ 2 / (2 * E) + (1 - s ^ 2 * g) / 2) * (N * (E - 1) - e) / (E ^ 2 * s ^ 2)) =
      (2 * (s ^ 2 * g) * Si - 2 * (s ^ 2 * g) * N + e - q + (2 * k * E + k ^ 2 * E + 1 - s ^ 2 * g) * (N - S2)) /
        (2 * E * s ^ 2) := by
    have h3 : N * (E - 1) - e = E * (N - S2) := by rw [he2]; ring
    rw [h3, hk]
    have h4 : 1 / (N * g) * Si = 2 * (s ^ 2 * g) * Si / (2 * E * s ^ 2) := by rw [hgE]; field_simp
    have h5 : 1 / g = 2 * (s ^ 2 * g) * N / (2 * E * s ^ 2) := by rw [hgE]; field_simp
    rw [h4, h5]
    field_simp
    ring
  have h6 := div_nonneg key (show 0 ≤ 2 * E * s ^ 2 by positivity)
  linarith

/-- `1/q + q²/(2b²l) ≥ 9/(2(l+2b))`, a weighted inequality of arithmetic and geometric means. -/
theorem am_gm {q b l : ℝ} (hq : 0 < q) (hb : 0 < b) (hl : 0 < l) :
    9 / (2 * (l + 2 * b)) ≤ 1 / q + q ^ 2 / (2 * b ^ 2 * l) := by
  have h0 : 0 < l + 2 * b := by linarith
  obtain ⟨p, hp0, hp⟩ : ∃ p : ℝ, 0 ≤ p ∧ (l + 2 * b) * p ^ 2 = 3 * (b ^ 2 * l) := by
    refine ⟨√(3 * (b ^ 2 * l) / (l + 2 * b)), Real.sqrt_nonneg _, ?_⟩
    rw [Real.sq_sqrt (by positivity)]; field_simp
  have h1 : p ^ 3 ≤ b ^ 2 * l := by
    have h27 : 27 * (b ^ 2 * l) ≤ (l + 2 * b) ^ 3 := by
      nlinarith [mul_nonneg (sq_nonneg (l - b)) (show 0 ≤ l + 8 * b by linarith)]
    have h2 : (l + 2 * b) ^ 3 * (p ^ 3) ^ 2 = 27 * (b ^ 2 * l) ^ 3 := by
      calc (l + 2 * b) ^ 3 * (p ^ 3) ^ 2 = ((l + 2 * b) * p ^ 2) ^ 3 := by ring
        _ = _ := by rw [hp]; ring
    have h3 : (l + 2 * b) ^ 3 * (p ^ 3) ^ 2 ≤ (l + 2 * b) ^ 3 * (b ^ 2 * l) ^ 2 := by
      rw [h2]; nlinarith [mul_le_mul_of_nonneg_right h27 (sq_nonneg (b ^ 2 * l))]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 (le_of_mul_le_mul_left h3 (by positivity))
  have h2 : 9 * (b ^ 2 * l) * q ≤ (l + 2 * b) * (2 * (b ^ 2 * l) + q ^ 3) := by
    have h3 : 0 ≤ (q - p) ^ 2 * (q + 2 * p) := by positivity
    nlinarith [mul_nonneg h0.le h3, mul_nonneg h0.le (sub_nonneg.2 h1)]
  have h3 : 1 / q + q ^ 2 / (2 * b ^ 2 * l) - 9 / (2 * (l + 2 * b)) =
      ((l + 2 * b) * (2 * (b ^ 2 * l) + q ^ 3) - 9 * (b ^ 2 * l) * q) / (2 * b ^ 2 * l * q * (l + 2 * b)) := by
    field_simp
  have := div_nonneg (sub_nonneg.2 h2) (show 0 ≤ 2 * b ^ 2 * l * q * (l + 2 * b) by positivity)
  linarith

/-- The bound for the sparse region. -/
theorem sparse_bound (h : IsAdj A) [Nonempty V] {l b : ℝ} (hl : 0 < l) (hb0 : 0 < b)
    (hb : ∀ x : V → ℝ, form (fun v w => A v w + 1 / l) x ≤ b * ∑ v, x v ^ 2) :
    ((∑ v, ∑ w, A v w) - Fintype.card V) / (2 * b) + 9 * Fintype.card V / (2 * (l + 2 * b)) ≤ RH A := by
  set N : ℝ := (Fintype.card V : ℝ) with hN
  set e := ∑ v, ∑ w, A v w with he
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  obtain ⟨y, hy⟩ : ∃ y : V → ℝ, ∀ v, y v = √(dg A v) := ⟨_, fun _ => rfl⟩
  have hy0 : ∀ v, 0 < y v := fun v => by rw [hy]; exact Real.sqrt_pos.2 (by linarith [h.one_le_dg v])
  have hyd : ∀ v, dg A v = 1 * y v ^ 2 := fun v => by rw [hy, Real.sq_sqrt (by linarith [h.one_le_dg v]), one_mul]
  have hedge := edges_ge h one_pos hb0 hy0 hyd
  rw [← he, one_mul, one_mul] at hedge
  have hform := hb y
  have e1 : ∑ v, y v ^ 2 = N + e := by
    rw [hN, he, ← sum_dg]; exact Finset.sum_congr rfl fun v _ => by rw [hyd]; ring
  rw [form_add, e1] at hform
  set Y := ∑ v, y v with hY
  have hY0 : 0 < Y := Finset.sum_pos (fun v _ => hy0 v) univ_nonempty
  have hcs : N ^ 2 / Y ≤ ∑ v, 1 / y v := by
    have h1 : ∀ v ∈ (univ : Finset V), 2 * (N / Y) - (N / Y) ^ 2 * y v ≤ 1 / y v := fun v _ => by
      have hv := hy0 v
      have : 1 / y v - (2 * (N / Y) - (N / Y) ^ 2 * y v) = (N / Y * y v - 1) ^ 2 / y v := by field_simp; ring
      have := div_nonneg (sq_nonneg (N / Y * y v - 1)) hv.le
      linarith
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← hN, ← hY] at h2
    have h3 : N * (2 * (N / Y)) - (N / Y) ^ 2 * Y = N ^ 2 / Y := by field_simp; ring
    linarith
  have hs : 0 < √N := Real.sqrt_pos.2 hN0
  have hsq := Real.sq_sqrt hN0.le
  have hapex : ∑ v, 1 / √(N * dg A v) = 1 / √N * ∑ v, 1 / y v := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Real.sqrt_mul hN0.le, ← hy]; have := hy0 v; field_simp
  have ham := am_gm (q := Y / √N) (by positivity) hb0 hl
  have h1 : 1 / √N * (N ^ 2 / Y) + Y ^ 2 / (2 * b ^ 2 * l) = N * (1 / (Y / √N) + (Y / √N) ^ 2 / (2 * b ^ 2 * l)) := by
    rw [div_pow, hsq]
    have h2 : N ^ 2 = √N ^ 2 * N := by rw [hsq]; ring
    rw [h2]
    field_simp
  have h2 : 1 / √N * (N ^ 2 / Y) ≤ 1 / √N * ∑ v, 1 / y v := mul_le_mul_of_nonneg_left hcs (by positivity)
  have h3 : N * (9 / (2 * (l + 2 * b))) ≤ N * (1 / (Y / √N) + (Y / √N) ^ 2 / (2 * b ^ 2 * l)) :=
    mul_le_mul_of_nonneg_left ham hN0.le
  have h4 : form A y / b ^ 2 ≤ (N + e) / b - Y ^ 2 / (b ^ 2 * l) := by
    have : form A y ≤ b * (N + e) - 1 / l * Y ^ 2 := by linarith
    calc form A y / b ^ 2 ≤ (b * (N + e) - 1 / l * Y ^ 2) / b ^ 2 := by gcongr
      _ = _ := by field_simp
  have h5 : (e - N) / (2 * b) + 9 * N / (2 * (l + 2 * b)) =
      e / b - (N + e) / (2 * b) + N * (9 / (2 * (l + 2 * b))) := by field_simp; ring
  have h6 : Y ^ 2 / (2 * b ^ 2 * l) = Y ^ 2 / (b ^ 2 * l) / 2 := by field_simp
  have h7 : (N + e) / (2 * b) = (N + e) / b / 2 := by field_simp
  have h8 : 2 * e / b = 2 * (e / b) := by ring
  unfold RH
  rw [← hN, hapex, h5]
  linarith

end LambdaTwo
