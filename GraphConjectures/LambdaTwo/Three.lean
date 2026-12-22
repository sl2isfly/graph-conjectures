import GraphConjectures.LambdaTwo.Cone

/-!
# Three eigenvalues

`B = A + 1/l` has two eigenvalues that are at least `l`. If `H` contains an induced path with three vertices, then `B` has an
eigenvalue that is at most `-4/3`. If `H` is a union of at least three cliques, then `B` has a third eigenvalue that is
nonnegative, and all eigenvalues are `-1` or nonnegative.
-/

open Finset

namespace LambdaTwo

variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → ℝ}

/-- The indicator function of a vertex. -/
def dl (p v : V) : ℝ := if v = p then 1 else 0

theorem sum_dl (p : V) (f : V → ℝ) : ∑ v, dl p v * f v = f p := by simp [dl]

theorem form_three (B : V → V → ℝ) (p q r : V) (a b c : ℝ) :
    form B (fun v => a * dl p v + b * dl q v + c * dl r v) =
      a ^ 2 * B p p + b ^ 2 * B q q + c ^ 2 * B r r + a * b * (B p q + B q p) + a * c * (B p r + B r p) +
        b * c * (B q r + B r q) := by
  have h1 : ∀ v, ∑ w, B v w * (a * dl p w + b * dl q w + c * dl r w) = a * B v p + b * B v q + c * B v r := fun v => by
    have : ∀ w, B v w * (a * dl p w + b * dl q w + c * dl r w) =
        a * (dl p w * B v w) + b * (dl q w * B v w) + c * (dl r w * B v w) := fun w => by ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, sum_dl]
  have h2 : form B (fun v => a * dl p v + b * dl q v + c * dl r v) =
      ∑ v, (a * dl p v + b * dl q v + c * dl r v) * (a * B v p + b * B v q + c * B v r) := by
    unfold form
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => by ring
  have h3 : ∀ v, (a * dl p v + b * dl q v + c * dl r v) * (a * B v p + b * B v q + c * B v r) =
      a * (dl p v * (a * B v p + b * B v q + c * B v r)) + b * (dl q v * (a * B v p + b * B v q + c * B v r)) +
        c * (dl r v * (a * B v p + b * B v q + c * B v r)) := fun v => by ring
  rw [h2]
  simp only [h3, Finset.sum_add_distrib, ← Finset.mul_sum, sum_dl]
  ring

theorem norm_three {p q r : V} (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) (a b c : ℝ) :
    ∑ v, (a * dl p v + b * dl q v + c * dl r v) ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  have h1 : ∀ v, (a * dl p v + b * dl q v + c * dl r v) ^ 2 =
      a * (dl p v * (a * dl p v + b * dl q v + c * dl r v)) + b * (dl q v * (a * dl p v + b * dl q v + c * dl r v)) +
        c * (dl r v * (a * dl p v + b * dl q v + c * dl r v)) := fun v => by ring
  simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum, sum_dl]
  simp only [dl, hpq, hpq.symm, hqr, hqr.symm, hpr, hpr.symm, ite_true, ite_false]
  ring

theorem sum_three {p q r : V} (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) {f : V → ℝ} (hf : ∀ v, 0 ≤ f v) :
    f p + f q + f r ≤ ∑ v, f v := by
  have h1 : ∑ v ∈ ({p, q, r} : Finset V), f v = f p + f q + f r := by
    rw [Finset.sum_insert (by simp [hpq, hpr]), Finset.sum_insert (by simp [hqr]), Finset.sum_singleton]; ring
  rw [← h1]
  exact Finset.sum_le_univ_sum_of_nonneg hf

/-- Adjacency is transitive: `H` is a union of cliques. -/
def Trans (A : V → V → ℝ) : Prop := ∀ u v w, A u v = 1 → A v w = 1 → u ≠ w → A u w = 1

/-- In a union of cliques adjacent vertices have the same closed neighbourhood. -/
theorem IsAdj.closed_eq (h : IsAdj A) (ht : Trans A) {v w : V} (hvw : A v w = 1) (u : V) :
    A v u + dl v u = A w u + dl w u := by
  have hne : v ≠ w := fun e => by rw [e, h.diag] at hvw; norm_num at hvw
  have hwv : A w v = 1 := by rw [h.symm]; exact hvw
  unfold dl
  by_cases h1 : u = v
  · subst h1; simp [h.diag, hne, hwv]
  by_cases h2 : u = w
  · subst h2; simp [h.diag, hne.symm, hvw]
  simp only [h1, h2, ite_false, add_zero]
  rcases h.zero_or_one v u with h3 | h3 <;> rcases h.zero_or_one w u with h4 | h4
  · rw [h3, h4]
  · have := ht v w u hvw h4 (Ne.symm h1); rw [h3] at this; norm_num at this
  · have := ht w v u hwv h3 (Ne.symm h2); rw [h4] at this; norm_num at this
  · rw [h3, h4]

theorem IsAdj.dg_eq (h : IsAdj A) (ht : Trans A) {v w : V} (hvw : A v w = 1) : dg A v = dg A w := by
  have h1 : ∀ v, dg A v = ∑ u, (A v u + dl v u) := fun v => by
    rw [Finset.sum_add_distrib, dg]; simp [dl, add_comm]
  rw [h1, h1]
  exact Finset.sum_congr rfl fun u _ => h.closed_eq ht hvw u

/-- For a union of cliques every eigenvalue of `A + 1/l` is `-1` or nonnegative. -/
theorem Spec.dichotomy (h : IsAdj A) (ht : Trans A) {l : ℝ} (hl : 0 < l) {β : V → ℝ} {u : V → V → ℝ}
    (hs : Spec (fun v w => A v w + 1 / l) β u) (i : V) : β i = -1 ∨ 0 ≤ β i := by
  by_cases hβ : β i = -1
  · exact Or.inl hβ
  right
  set x := u i with hx
  set S := ∑ w, x w with hS
  have h1 : ∀ v, ∑ w, A v w * x w + S / l = β i * x v := fun v => by
    rw [← hs.eig i v, hS, Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => by rw [hx]; ring
  have h2 : ∀ v w, A v w = 1 → x v = x w := fun v w hvw => by
    have h3 : ∑ u, A v u * x u + x v = ∑ u, A w u * x u + x w := by
      have e : ∀ v, ∑ u, A v u * x u + x v = ∑ u, (A v u + dl v u) * x u := fun v => by
        rw [← sum_dl v x, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ => by ring
      rw [e, e]
      exact Finset.sum_congr rfl fun u _ => by rw [h.closed_eq ht hvw u]
    have h4 := h1 v
    have h5 := h1 w
    have h6 : (β i + 1) * (x v - x w) = 0 := by linarith
    rcases mul_eq_zero.1 h6 with h7 | h7
    · exact absurd (by linarith) hβ
    · linarith
  have h3 : ∀ v, dg A v * x v ^ 2 + S / l * x v = (β i + 1) * x v ^ 2 := fun v => by
    have h4 : ∑ w, A v w * x w = (dg A v - 1) * x v := by
      rw [dg, add_sub_cancel_left, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ => ?_
      rcases h.zero_or_one v w with h5 | h5
      · rw [h5]; ring
      · rw [h2 v w h5]
    have := h1 v
    rw [h4] at this
    linear_combination x v * this
  have h4 : ∑ v, dg A v * x v ^ 2 + S / l * S = β i + 1 := by
    have h5 := Finset.sum_congr rfl fun v (_ : v ∈ univ) => h3 v
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs.one i, ← hS] at h5
    linarith
  have h5 : ∑ v, x v ^ 2 ≤ ∑ v, dg A v * x v ^ 2 := Finset.sum_le_sum fun v _ => by
    nlinarith [h.one_le_dg v, sq_nonneg (x v)]
  rw [hs.one i] at h5
  have h6 : 0 ≤ S / l * S := by rw [div_mul_eq_mul_div]; exact div_nonneg (mul_self_nonneg S) hl.le
  linarith

/-- The trace and the Frobenius norm of `A + 1/l`. -/
theorem sum_shift (h : IsAdj A) {l : ℝ} {β : V → ℝ} {u : V → V → ℝ}
    (hs : Spec (fun v w => A v w + 1 / l) β u) (ν : ℝ) :
    ∑ i, (β i + 1 - ν) ^ 2 = (∑ v, ∑ w, A v w) + 2 * (∑ v, ∑ w, A v w) / l + (Fintype.card V / l) ^ 2 +
      2 * (1 - ν) * (Fintype.card V / l) + (1 - ν) ^ 2 * Fintype.card V := by
  have h1 : ∑ i, β i = Fintype.card V / l := by
    rw [← hs.tr]
    simp only [h.diag, zero_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have h2 : ∑ i, β i ^ 2 = (∑ v, ∑ w, A v w) + 2 * (∑ v, ∑ w, A v w) / l + (Fintype.card V / l) ^ 2 := by
    rw [← hs.tr2]
    have h3 : ∀ v w, (A v w + 1 / l) ^ 2 = A v w + 2 / l * A v w + 1 / l ^ 2 := fun v w => by
      rcases h.zero_or_one v w with h | h <;> rw [h] <;> ring
    simp only [h3, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have h3 : ∀ i, (β i + 1 - ν) ^ 2 = β i ^ 2 + 2 * (1 - ν) * β i + (1 - ν) ^ 2 := fun i => by ring
  simp only [h3, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h1, h2]
  ring

/-- The space on which the form of the cone is at least `l` gives a space on which the form of `A + 1/l` is at least `l`. -/
def TwoDim (A : V → V → ℝ) (l : ℝ) : Prop :=
  ∃ X : Fin 2 → V → ℝ,
    (∀ a : Fin 2 → ℝ, l * ∑ v, (∑ j, a j * X j v) ^ 2 ≤ form (fun v w => A v w + 1 / l) fun v => ∑ j, a j * X j v) ∧
    ∀ a : Fin 2 → ℝ, (∀ v, ∑ j, a j * X j v = 0) → a = 0

/-- `H` contains an induced path with three vertices. -/
def HasPath (A : V → V → ℝ) : Prop := ∃ p q r, A p q = 1 ∧ A q r = 1 ∧ A p r = 0 ∧ p ≠ r

/-- `H` contains three pairwise nonadjacent vertices. -/
def HasTriple (A : V → V → ℝ) : Prop :=
  ∃ p q r, p ≠ q ∧ q ≠ r ∧ p ≠ r ∧ A p q = 0 ∧ A q r = 0 ∧ A p r = 0

theorem spectral_bound (h : IsAdj A) {l : ℝ} (hl : 0 < l) (h2 : TwoDim A l) (hc : HasPath A ∨ (Trans A ∧ HasTriple A)) :
    3 ≤ Fintype.card V ∧ ∃ b, (∀ x : V → ℝ, form (fun v w => A v w + 1 / l) x ≤ b * ∑ v, x v ^ 2) ∧ l ≤ b ∧
      (∀ ν : ℝ, 0 ≤ ν → ν ≤ 1 / 2 → (ν ≤ 1 / 3 ∨ 5 ≤ Fintype.card V) →
        (b + 1 - ν) ^ 2 + (l + 1 - ν) ^ 2 + (1 / 3 + ν) ^ 2 ≤ (∑ v, ∑ w, A v w) + 2 * (∑ v, ∑ w, A v w) / l +
          (Fintype.card V / l) ^ 2 + 2 * (1 - ν) * (Fintype.card V / l) + (1 - ν) ^ 2 * Fintype.card V) ∧
      (4 ≤ ∑ v, ∑ w, A v w ∨ (b + 1) ^ 2 + (l + 1) ^ 2 + 1 ≤ (∑ v, ∑ w, A v w) + 2 * (∑ v, ∑ w, A v w) / l +
          (Fintype.card V / l) ^ 2 + 2 * (Fintype.card V / l) + Fintype.card V) := by
  obtain ⟨β, u, hs⟩ := exists_spec (fun v w => A v w + 1 / l) fun v w => by rw [h.symm]
  have hne : (univ : Finset V).Nonempty := by
    rcases hc with ⟨p, _⟩ | ⟨_, p, _⟩ <;> exact ⟨p, mem_univ p⟩
  obtain ⟨i0, _, h0⟩ := Finset.exists_max_image univ β hne
  have h0' : ∀ i, β i ≤ β i0 := fun i => h0 i (mem_univ i)
  obtain ⟨X, hX, hXi⟩ := h2
  obtain ⟨i1, hi1, h1⟩ := hs.exists_ge {i0} (by simp) X hX hXi
  have h01 : i0 ≠ i1 := fun e => hi1 (by simp [e])
  have hcard : 3 ≤ Fintype.card V := by
    have : ∃ p q r : V, p ≠ q ∧ q ≠ r ∧ p ≠ r := by
      rcases hc with ⟨p, q, r, hpq, hqr, _, hpr⟩ | ⟨_, p, q, r, hpq, hqr, hpr, _⟩
      · refine ⟨p, q, r, fun e => ?_, fun e => ?_, hpr⟩
        · rw [e, h.diag] at hpq; norm_num at hpq
        · rw [e, h.diag] at hqr; norm_num at hqr
      · exact ⟨p, q, r, hpq, hqr, hpr⟩
    obtain ⟨p, q, r, hpq, hqr, hpr⟩ := this
    have h3 : #({p, q, r} : Finset V) = 3 := Finset.card_eq_three.2 ⟨p, q, r, hpq, hpr, hqr, rfl⟩
    rw [← h3]; exact Finset.card_le_univ _
  refine ⟨hcard, β i0, hs.form_le h0', h1.trans (h0' i1), ?_⟩
  have hsum := sum_shift h hs
  rcases hc with ⟨p, q, r, hpq, hqr, hpr, hne'⟩ | ⟨ht, p, q, r, hpq, hqr, hpr, epq, eqr, epr⟩
  · -- an induced path
    have npq : p ≠ q := fun e => by rw [e, h.diag] at hpq; norm_num at hpq
    have nqr : q ≠ r := fun e => by rw [e, h.diag] at hqr; norm_num at hqr
    have hqp : A q p = 1 := by rw [h.symm]; exact hpq
    have hrq : A r q = 1 := by rw [h.symm]; exact hqr
    have hrp : A r p = 0 := by rw [h.symm]; exact hpr
    obtain ⟨i2, hi2⟩ := hs.exists_le (x := fun v => 1 * dl p v + (-2) * dl q v + 1 * dl r v) (r := -4 / 3) (by
      rw [form_three, norm_three npq nqr hne']
      simp only [h.diag, hpq, hqp, hqr, hrq, hpr, hrp]
      ring_nf; norm_num) (by rw [norm_three npq nqr hne']; norm_num)
    have h02 : i0 ≠ i2 := fun e => by have := h0' i1; rw [e] at this; linarith
    have h12 : i1 ≠ i2 := fun e => by rw [e] at h1; linarith
    refine ⟨fun ν hν0 hν1 _ => ?_, Or.inl ?_⟩
    · rw [← hsum ν]
      refine le_trans ?_ (sum_three h01 h12 h02 fun i => sq_nonneg (β i + 1 - ν))
      have e1 : (l + 1 - ν) ^ 2 ≤ (β i1 + 1 - ν) ^ 2 := by nlinarith
      have e2 : (1 / 3 + ν) ^ 2 ≤ (β i2 + 1 - ν) ^ 2 := by nlinarith
      linarith
    · have e0 : ∀ v, 0 ≤ ∑ w, A v w := fun v => Finset.sum_nonneg fun w _ => h.nonneg v w
      have e1 := sum_three npq nqr hne' e0
      have e2 : 1 ≤ ∑ w, A p w := by
        rw [← hpq]; exact Finset.single_le_sum (fun w _ => h.nonneg p w) (mem_univ q)
      have e3 : 1 ≤ ∑ w, A r w := by
        rw [← hrq]; exact Finset.single_le_sum (fun w _ => h.nonneg r w) (mem_univ q)
      have e4 : 2 ≤ ∑ w, A q w := by
        have := sum_three npq nqr hne' (fun w => h.nonneg q w)
        rw [hqp, hqr, h.diag] at this; linarith
      linarith
  · -- a union of at least three cliques
    have erp : A r p = 0 := by rw [h.symm]; exact epr
    have eqp : A q p = 0 := by rw [h.symm]; exact epq
    have erq : A r q = 0 := by rw [h.symm]; exact eqr
    obtain ⟨i2, hi2, h22⟩ := hs.exists_ge (k := 3) {i0, i1} (by rw [Finset.card_pair h01]; norm_num)
      (fun j => ![dl p, dl q, dl r] j) (r := 0) (fun a => by
        have e : (fun v => ∑ j, a j * ![dl p, dl q, dl r] j v) = fun v => a 0 * dl p v + a 1 * dl q v + a 2 * dl r v := by
          ext v; simp [Fin.sum_univ_three]
        rw [e, form_three]
        simp only [h.diag, epq, eqp, eqr, erq, epr, erp]
        have : 0 ≤ (a 0 + a 1 + a 2) ^ 2 * (1 / l) := by positivity
        linarith) (fun a ha => by
        have e : ∀ v, a 0 * dl p v + a 1 * dl q v + a 2 * dl r v = 0 := fun v => by
          have := ha v; simpa [Fin.sum_univ_three] using this
        have e1 := norm_three hpq hqr hpr (a 0) (a 1) (a 2)
        simp only [e] at e1
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero] at e1
        have h3 : a 0 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 2)]
        have h4 : a 1 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 2)]
        have h5 : a 2 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 2)]
        ext j; fin_cases j <;> simp [h3, h4, h5])
    have h02 : i0 ≠ i2 := fun e => hi2 (by simp [e])
    have h12 : i1 ≠ i2 := fun e => hi2 (by simp [e])
    have hd := Spec.dichotomy h ht hl hs
    have key : ∀ ν : ℝ, 0 ≤ ν → ν ≤ 1 / 2 → (β i0 + 1 - ν) ^ 2 + (l + 1 - ν) ^ 2 + (1 - ν) ^ 2 + (Fintype.card V - 3) * ν ^ 2 ≤
        ∑ i, (β i + 1 - ν) ^ 2 := by
      intro ν hν0 hν1
      have e0 : ∀ i, 0 ≤ (β i + 1 - ν) ^ 2 - ν ^ 2 := fun i => by
        rcases hd i with h3 | h3
        · rw [h3]; ring_nf; exact le_refl _
        · nlinarith
      have e1 := sum_three h01 h12 h02 e0
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at e1
      have e2 : (l + 1 - ν) ^ 2 ≤ (β i1 + 1 - ν) ^ 2 := by nlinarith
      have e3 : (1 - ν) ^ 2 ≤ (β i2 + 1 - ν) ^ 2 := by nlinarith
      linarith
    refine ⟨fun ν hν0 hν1 hν2 => ?_, Or.inr ?_⟩
    · rw [← hsum ν]
      refine le_trans ?_ (key ν hν0 hν1)
      have e1 : (1 / 3 + ν) ^ 2 ≤ (1 - ν) ^ 2 + (Fintype.card V - 3) * ν ^ 2 := by
        have e2 : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard
        rcases hν2 with h3 | h3
        · nlinarith [mul_nonneg (sub_nonneg.2 e2) (sq_nonneg ν)]
        · have e3 : (5 : ℝ) ≤ Fintype.card V := by exact_mod_cast h3
          nlinarith [mul_nonneg (sub_nonneg.2 e3) (sq_nonneg ν), sq_nonneg (ν - 2 / 3)]
      linarith
    · have e1 := key 0 (le_refl _) (by norm_num)
      rw [hsum 0] at e1
      linarith

end LambdaTwo
