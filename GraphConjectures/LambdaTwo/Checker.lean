import Mathlib

/-!
# A checker for sum-of-squares certificates

`check P g Z B = true` certifies `0 ≤ P` on the set where all `g i` are nonnegative: up to positive factors
`P = ∑ₖ (product of some g i) * ∑ⱼ wⱼ * lⱼ ^ 2` with `wⱼ ≥ 0`. Polynomials in three variables are nested lists of integers,
and the identity is checked by expanding both sides. The kernel does the computation.
-/

namespace SOS

/-- Horner's rule. -/
def horner {α : Type} (f : α → ℝ) (x : ℝ) : List α → ℝ
  | [] => 0
  | a :: l => f a + x * horner f x l

/-- Addition of coefficient lists. -/
def addL {α : Type} (add : α → α → α) : List α → List α → List α
  | [], m => m
  | a :: l, [] => a :: l
  | a :: l, b :: m => add a b :: addL add l m

/-- Multiplication of coefficient lists. -/
def mulL {α : Type} (add mul : α → α → α) (zero : α) : List α → List α → List α
  | [], _ => []
  | a :: l, m => addL add (m.map (mul a)) (zero :: mulL add mul zero l m)

theorem horner_addL {α : Type} {f : α → ℝ} {add : α → α → α} (h : ∀ a b, f (add a b) = f a + f b) (x : ℝ)
    (l m : List α) : horner f x (addL add l m) = horner f x l + horner f x m := by
  induction l generalizing m with
  | nil => simp [addL, horner]
  | cons a l ih =>
    cases m with
    | nil => simp [addL, horner]
    | cons b m => simp only [addL, horner, h, ih]; ring

theorem horner_map {α : Type} {f : α → ℝ} {g : α → α} {c : ℝ} (h : ∀ a, f (g a) = c * f a) (x : ℝ)
    (l : List α) : horner f x (l.map g) = c * horner f x l := by
  induction l with
  | nil => simp [horner]
  | cons a l ih => simp only [List.map_cons, horner, h, ih]; ring

theorem horner_mulL {α : Type} {f : α → ℝ} {add mul : α → α → α} {zero : α} (h : ∀ a b, f (add a b) = f a + f b)
    (h' : ∀ a b, f (mul a b) = f a * f b) (h0 : f zero = 0) (x : ℝ)
    (l m : List α) : horner f x (mulL add mul zero l m) = horner f x l * horner f x m := by
  induction l with
  | nil => simp [mulL, horner]
  | cons a l ih =>
    simp only [mulL, horner_addL h, horner_map (h' a), horner, h0, ih]; ring

theorem horner_all {α : Type} {f : α → ℝ} {p : α → Bool} (h : ∀ a, p a = true → f a = 0) (x : ℝ) (l : List α)
    (hl : l.all p = true) : horner f x l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hl
    simp [horner, h a hl.1, ih hl.2]

/-- Polynomials in one, two and three variables. -/
abbrev P1 := List ℤ
abbrev P2 := List P1
abbrev P3 := List P2

def add1 : P1 → P1 → P1 := addL (· + ·)
def add2 : P2 → P2 → P2 := addL add1
def add3 : P3 → P3 → P3 := addL add2
def mul1 : P1 → P1 → P1 := mulL (· + ·) (· * ·) 0
def mul2 : P2 → P2 → P2 := mulL add1 mul1 []
def mul3 : P3 → P3 → P3 := mulL add2 mul2 []
def smul3 (c : ℤ) (p : P3) : P3 := p.map fun q => q.map fun r => r.map fun n => c * n
def isZero3 (p : P3) : Bool := p.all fun q => q.all fun r => r.all fun n => n == 0

noncomputable def e1 (x : ℝ) : P1 → ℝ := horner (fun n : ℤ => (n : ℝ)) x
noncomputable def e2 (x y : ℝ) : P2 → ℝ := horner (e1 x) y
noncomputable def e3 (x y z : ℝ) : P3 → ℝ := horner (e2 x y) z

variable (x y z : ℝ)

theorem e1_add (p q : P1) : e1 x (add1 p q) = e1 x p + e1 x q := horner_addL (fun a b => by push_cast; rfl) x p q
theorem e2_add (p q : P2) : e2 x y (add2 p q) = e2 x y p + e2 x y q := horner_addL (e1_add x) y p q
theorem e3_add (p q : P3) : e3 x y z (add3 p q) = e3 x y z p + e3 x y z q := horner_addL (e2_add x y) z p q
theorem e1_mul (p q : P1) : e1 x (mul1 p q) = e1 x p * e1 x q :=
  horner_mulL (fun a b => by push_cast; rfl) (fun a b => by push_cast; rfl) (by simp) x p q
theorem e2_mul (p q : P2) : e2 x y (mul2 p q) = e2 x y p * e2 x y q :=
  horner_mulL (e1_add x) (e1_mul x) rfl y p q
theorem e3_mul (p q : P3) : e3 x y z (mul3 p q) = e3 x y z p * e3 x y z q :=
  horner_mulL (e2_add x y) (e2_mul x y) rfl z p q
theorem e3_smul (c : ℤ) (p : P3) : e3 x y z (smul3 c p) = c * e3 x y z p :=
  horner_map (horner_map (horner_map (fun a => by push_cast; rfl) x) y) z p
theorem e3_zero {p : P3} (h : isZero3 p = true) : e3 x y z p = 0 :=
  horner_all (fun q hq => horner_all (fun r hr => horner_all (fun n hn => by simpa using hn) x r hr) y q hq) z p h

/-- Polynomial expressions with rational constants. -/
inductive Ex
  | q (n : ℤ) (d : ℕ)
  | x | y | z
  | add (a b : Ex) | sub (a b : Ex) | mul (a b : Ex)

namespace Ex

instance : Add Ex := ⟨add⟩
instance : Sub Ex := ⟨sub⟩
instance : Mul Ex := ⟨mul⟩
instance (n : ℕ) : OfNat Ex n := ⟨q n 1⟩

end Ex

/-- The value of an expression. -/
noncomputable def ev : Ex → ℝ
  | .q n d => (n : ℝ) / d
  | .x => x
  | .y => y
  | .z => z
  | .add a b => ev a + ev b
  | .sub a b => ev a - ev b
  | .mul a b => ev a * ev b

@[simp] theorem ev_q (n : ℤ) (d : ℕ) : ev x y z (.q n d) = (n : ℝ) / d := rfl
@[simp] theorem ev_ofNat (n : ℕ) : ev x y z (no_index (OfNat.ofNat n)) = n := by
  change ((n : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = n
  simp
@[simp] theorem ev_x : ev x y z .x = x := rfl
@[simp] theorem ev_y : ev x y z .y = y := rfl
@[simp] theorem ev_z : ev x y z .z = z := rfl
@[simp] theorem ev_add (a b : Ex) : ev x y z (a + b) = ev x y z a + ev x y z b := rfl
@[simp] theorem ev_sub (a b : Ex) : ev x y z (a - b) = ev x y z a - ev x y z b := rfl
@[simp] theorem ev_mul (a b : Ex) : ev x y z (a * b) = ev x y z a * ev x y z b := rfl

/-- Common denominator of a sum. -/
def addQ (p q : P3 × ℕ) : P3 × ℕ :=
  if p.2 = q.2 then (add3 p.1 q.1, p.2) else (add3 (smul3 q.2 p.1) (smul3 p.2 q.1), p.2 * q.2)

/-- Numerator (a polynomial with integer coefficients) and denominator of an expression. -/
def toPoly : Ex → P3 × ℕ
  | .q n d => if d = 0 then ([], 1) else ([[[n]]], d)
  | .x => ([[[0, 1]]], 1)
  | .y => ([[[], [1]]], 1)
  | .z => ([[], [[1]]], 1)
  | .add a b => addQ (toPoly a) (toPoly b)
  | .sub a b => addQ (toPoly a) (smul3 (-1) (toPoly b).1, (toPoly b).2)
  | .mul a b => (mul3 (toPoly a).1 (toPoly b).1, (toPoly a).2 * (toPoly b).2)

theorem addQ_spec {p q : P3 × ℕ} {a b : ℝ} (hp : 0 < p.2 ∧ e3 x y z p.1 = p.2 * a)
    (hq : 0 < q.2 ∧ e3 x y z q.1 = q.2 * b) :
    0 < (addQ p q).2 ∧ e3 x y z (addQ p q).1 = (addQ p q).2 * (a + b) := by
  unfold addQ
  split_ifs with h
  · refine ⟨hp.1, ?_⟩
    rw [e3_add, hp.2, hq.2, ← h]; ring
  · refine ⟨Nat.mul_pos hp.1 hq.1, ?_⟩
    simp only [e3_add, e3_smul, hp.2, hq.2]
    push_cast; ring

theorem toPoly_spec (e : Ex) : 0 < (toPoly e).2 ∧ e3 x y z (toPoly e).1 = (toPoly e).2 * ev x y z e := by
  induction e with
  | q n d =>
    unfold toPoly
    split_ifs with h
    · simp [e3, horner, ev, h]
    · refine ⟨Nat.pos_of_ne_zero h, ?_⟩
      have : (d : ℝ) ≠ 0 := by exact_mod_cast h
      simp only [e3, e2, e1, horner, ev]
      field_simp; ring
  | x => simp [toPoly, e3, e2, e1, horner, ev]
  | y => simp [toPoly, e3, e2, e1, horner, ev]
  | z => simp [toPoly, e3, e2, e1, horner, ev]
  | add a b ha hb => exact addQ_spec x y z ha hb
  | sub a b ha hb =>
    have hb' : 0 < (toPoly b).2 ∧ e3 x y z (smul3 (-1) (toPoly b).1) = (toPoly b).2 * (- ev x y z b) :=
      ⟨hb.1, by rw [e3_smul, hb.2]; push_cast; ring⟩
    have := addQ_spec x y z (q := (smul3 (-1) (toPoly b).1, (toPoly b).2)) ha hb'
    simpa only [toPoly, ev, sub_eq_add_neg] using this
  | mul a b ha hb =>
    refine ⟨Nat.mul_pos ha.1 hb.1, ?_⟩
    simp only [toPoly, ev, e3_mul, ha.2, hb.2]
    push_cast; ring

/-- `∑ l ^ 2`. -/
def sumSq : List P3 → P3
  | [] => []
  | l :: L => add3 (mul3 l l) (sumSq L)

/-- `∑ w * ∑ l ^ 2`. -/
def parts : List (ℕ × List P3) → P3
  | [] => []
  | p :: L => add3 (smul3 p.1 (sumSq p.2)) (parts L)

/-- The product of the constraints with the given indices and a polynomial. -/
def mulG (g : List P3) : List ℕ → P3 → P3
  | [], p => p
  | i :: I, p => mul3 (g.getD i []) (mulG g I p)

/-- The right hand side of the certificate. -/
def total (g : List P3) : List (List ℕ × List (ℕ × List P3)) → P3
  | [] => []
  | b :: B => add3 (mulG g b.1 (parts b.2)) (total g B)

theorem sumSq_nonneg (L : List P3) : 0 ≤ e3 x y z (sumSq L) := by
  induction L with
  | nil => exact le_refl _
  | cons l L ih => rw [sumSq, e3_add, e3_mul]; nlinarith [mul_self_nonneg (e3 x y z l)]

theorem parts_nonneg (L : List (ℕ × List P3)) : 0 ≤ e3 x y z (parts L) := by
  induction L with
  | nil => exact le_refl _
  | cons p L ih =>
    rw [parts, e3_add, e3_smul]
    exact add_nonneg (mul_nonneg (by exact_mod_cast Nat.zero_le _) (sumSq_nonneg x y z _)) ih

theorem mulG_nonneg {g : List P3} (hg : ∀ p ∈ g, 0 ≤ e3 x y z p) (I : List ℕ) {p : P3} (hp : 0 ≤ e3 x y z p) :
    0 ≤ e3 x y z (mulG g I p) := by
  induction I with
  | nil => exact hp
  | cons i I ih =>
    rw [mulG, e3_mul]
    refine mul_nonneg ?_ ih
    by_cases hi : i < g.length
    · rw [List.getD_eq_getElem _ _ hi]; exact hg _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ (not_lt.1 hi)]; exact le_refl _

theorem total_nonneg {g : List P3} (hg : ∀ p ∈ g, 0 ≤ e3 x y z p) (B : List (List ℕ × List (ℕ × List P3))) :
    0 ≤ e3 x y z (total g B) := by
  induction B with
  | nil => exact le_refl _
  | cons b B ih =>
    rw [total, e3_add]
    exact add_nonneg (mulG_nonneg x y z hg _ (parts_nonneg x y z _)) ih

/-- The checker. -/
def check (P : Ex) (g : List Ex) (Z : ℕ) (B : List (List ℕ × List (ℕ × List P3))) : Bool :=
  !(Z == 0) && isZero3 (add3 (smul3 (-Z) (toPoly P).1) (total (g.map fun e => (toPoly e).1) B))

theorem check_sound {P : Ex} {g : List Ex} {Z : ℕ} {B : List (List ℕ × List (ℕ × List P3))}
    (h : check P g Z B = true) (hg : ∀ e ∈ g, 0 ≤ ev x y z e) : 0 ≤ ev x y z P := by
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at h
  have h0 := e3_zero x y z h.2
  have hp := toPoly_spec x y z P
  rw [e3_add, e3_smul, hp.2] at h0
  have ht : 0 ≤ e3 x y z (total (g.map fun e => (toPoly e).1) B) := by
    refine total_nonneg x y z (fun p hp => ?_) B
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
    rw [(toPoly_spec x y z e).2]
    exact mul_nonneg (Nat.cast_nonneg _) (hg e he)
  have hZ : (0 : ℝ) < Z := by exact_mod_cast Nat.pos_of_ne_zero h.1
  have hd : (0 : ℝ) < (toPoly P).2 := by exact_mod_cast hp.1
  push_cast at h0
  by_contra hc
  have := mul_neg_of_pos_of_neg (mul_pos hZ hd) (not_le.1 hc)
  nlinarith

end SOS
