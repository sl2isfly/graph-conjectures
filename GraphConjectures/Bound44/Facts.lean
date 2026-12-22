import GraphConjectures.Bound44.PolyLow
import GraphConjectures.Bound44.PolyH1
import GraphConjectures.Bound44.PolyH1A
import GraphConjectures.Bound44.PolyH2
import GraphConjectures.Bound44.PolyH2N
import GraphConjectures.Bound44.PolyH2A
import GraphConjectures.Bound44.PolyH2B

/-! The polynomial inequalities, combined into the form in which they are used when the degree `x`
of the central vertex is larger than `h = q/2`. -/

namespace Bound44

/-- `A = 4 h x α`, where `α = (2h-x) ω(x) / x` and `ω(x) = min (x-1) ((1-1/(2h)) (x-1/2))`. -/
def Reg (h x A : ℝ) : Prop :=
  (h ≤ x ∧ 2 * x ≤ 2 * h + 1 ∧ A = 4 * h * ((2 * h - x) * (x - 1))) ∨
    (2 * h + 1 ≤ 2 * x ∧ A = (2 * h - x) * ((2 * h - 1) * (2 * x - 1)))

variable {h x A b M : ℝ}

theorem f_SS (hr : Reg h x A) (h4 : 4 ≤ x) (hb : b = x ∨ x + 1 ≤ b) (hbq : b + 1 ≤ 2 * h) :
    (2 * h - 1) * x * (2 * Phi h 1 b - b) ≤ (A - h * x) * (2 * h - b) := by
  rcases hr with ⟨h1, h2, rfl⟩ | ⟨h1, rfl⟩
  · rcases hb with rfl | hb
    · linarith [H1_SS0 (x := b) (h := h) (by linarith) (by linarith) (by linarith)]
    · linarith [H1_SS1 (x := x) (h := h) (b := b) (by linarith) (by linarith) (by linarith)]
  · rcases hb with rfl | hb
    · linarith [H2_SS0 (x := b) (h := h) (by linarith) (by linarith) (by linarith)]
    · linarith [H2_SS1 (x := x) (h := h) (b := b) (by linarith) (by linarith) (by linarith)]

theorem f_B1 (hr : Reg h x A) (hq : x + 1 ≤ 2 * h) (hb : x + 1 ≤ b ∨ b ≤ x - 2) (hb2 : 2 ≤ b)
    (hbq : b + 1 ≤ 2 * h) :
    4 * h * x * (Phi h x b - 1) ≤ A * (2 * h - b + 1) := by
  rcases hr with ⟨h1, h2, rfl⟩ | ⟨h1, rfl⟩
  · rcases hb with hb | hb
    · linarith [H1_B1p (x := x) (h := h) (b := b) (by linarith) (by linarith) (by linarith)]
    · linarith [H1_B1m (x := x) (h := h) (b := b) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith)]
  · rcases hb with hb | hb
    · linarith [H2_B1p (x := x) (h := h) (b := b) (by linarith) (by linarith) (by linarith)]
    · linarith [H2_B1m (x := x) (h := h) (b := b) (by linarith) (by linarith) (by linarith)
        (by linarith)]

theorem f_K (hr : Reg h x A) (hq : x + 1 ≤ 2 * h) (hb : b ≤ x - 2) (hb2 : 2 ≤ b) :
    (2 * h - 1) * (8 * h * x * Phi h x b - 4 * h * x - A) ≤ 4 * h * A * (2 * h - b) := by
  rcases hr with ⟨h1, h2, rfl⟩ | ⟨h1, rfl⟩
  · linarith [H1_K (x := x) (h := h) (b := b) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)]
  · linarith [H2_K (x := x) (h := h) (b := b) (by linarith) (by linarith) (by linarith)
      (by linarith)]

theorem f_B4 (hr : Reg h x A) (h4 : 4 ≤ x) (hq : x + 1 ≤ 2 * h) :
    (2 * x + 1) * (2 * h - 1) * (2 * Phi h 1 x - x) ≤ 2 * A * (2 * h - x) := by
  rcases hr with ⟨h1, h2, rfl⟩ | ⟨h1, rfl⟩
  · linarith [H1_B4 (x := x) (h := h) (by linarith) (by linarith) (by linarith) (by linarith)]
  · linarith [H2_B4 (x := x) (h := h) (by linarith) (by linarith) (by linarith)]

theorem f_B32 (hr : Reg h x A) (h4 : 4 ≤ x) (hq : x + 1 ≤ 2 * h) :
    (2 * h - 1) ^ 2 * x * (2 * Phi h x (x - 1) - ((x - 1) + 2)) ≤
      A * ((2 * h - 1) * (2 * h - (x - 1)) - 2) := by
  rcases hr with ⟨h1, h2, rfl⟩ | ⟨h1, rfl⟩
  · linarith [H1_B32 (x := x) (h := h) (by linarith) (by linarith) (by linarith) (by linarith)]
  · rcases le_total (h + 1) x with h5 | h5
    · linarith [H2_B32p (x := x) (h := h) (by linarith) (by linarith) (by linarith)]
    · linarith [H2_B32m (x := x) (h := h) (by linarith) (by linarith)]

theorem f_B31 (hr : Reg h x A) (h4 : 4 ≤ x) (hq : x + 1 ≤ 2 * h) :
    ∃ m : ℝ, 0 ≤ m ∧ m ≤ 1 ∧
      m * (4 * h * x * (2 * h - 1) * (Phi h x (x - 1) - (x - 1))) +
        (1 - m) * ((2 * h - 1) ^ 2 * x * (2 * Phi h x (x - 1) - ((x - 1) + 1))) ≤
      A * ((2 * h - 1) * (2 * h - (x - 1)) - 1) := by
  rcases hr with ⟨h1, h2, rfl⟩ | ⟨h1, rfl⟩
  · exact ⟨1, by norm_num, by norm_num, by
      linarith [H1_B31 (x := x) (h := h) (by linarith) (by linarith) (by linarith) (by linarith)]⟩
  · exact ⟨3 / 5, by norm_num, by norm_num, by
      linarith [H2_B31 (x := x) (h := h) (by linarith) (by linarith) (by linarith)]⟩

theorem f_C1 (hr : Reg h x A) (hb : x + 1 ≤ b) (hbq : b + 1 ≤ 2 * h) :
    4 * h * x * ((2 * b - 2 * x - 1) * (4 * b + (2 * h - b))) ≤
      8 * (b * (A * (2 * h - b) - 4 * h * x * (Phi h x b - b))) := by
  rcases hr with ⟨h1, h2, rfl⟩ | ⟨h1, rfl⟩
  · linarith [H1_C1 (x := x) (h := h) (b := b) (by linarith) (by linarith) (by linarith)]
  · linarith [H2_C1 (x := x) (h := h) (b := b) (by linarith) (by linarith) (by linarith)]

theorem f_E (hr : Reg h x A) (h4 : 4 ≤ x) (hq : x + 1 ≤ 2 * h) (hb : b = x ∨ b ≤ x - 1)
    (hb2 : 2 ≤ b) : 4 * h * x * (Phi h x b - b) ≤ A * (2 * h - b) := by
  rcases hr with ⟨h1, h2, rfl⟩ | ⟨h1, rfl⟩
  · rcases hb with rfl | hb
    · linarith [H1_E0 (x := b) (h := h) (by linarith) (by linarith) (by linarith)]
    · linarith [H1_Em (x := x) (h := h) (b := b) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith)]
  · rcases hb with rfl | hb
    · linarith [H2_E0 (x := b) (h := h) (by linarith) (by linarith) (by linarith)]
    · linarith [H2_Em (x := x) (h := h) (b := b) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith)]

theorem f_C2 (hr : Reg h x A) (h4 : 4 ≤ x) (hq : x + 1 ≤ 2 * h) (hb : b ≤ x - 1) (hb2 : 2 ≤ b) :
    (2 * h - 1) * x * (4 * Phi h x b - (2 * x + 1)) ≤ 2 * A * (2 * h - b) := by
  rcases hr with ⟨h1, h2, rfl⟩ | ⟨h1, rfl⟩
  · linarith [H1_C2 (x := x) (h := h) (b := b) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)]
  · linarith [H2_C2 (x := x) (h := h) (b := b) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)]

theorem f_C3 (hr : Reg h x A) (h4 : 4 ≤ x) (hq : x + 1 ≤ 2 * h) (hS : 0 ≤ Phi h 1 x) :
    2 * (2 * h - 1) * x * Phi h x x * (2 * Phi h 1 x - x) ≤
      2 * A * (2 * h - x) * Phi h 1 x + 2 * h * x * (2 * h - x) * (x - 1) := by
  rcases hr with ⟨h1, h2, rfl⟩ | ⟨h1, rfl⟩
  · linarith [H1_C3 (x := x) (h := h) (by linarith) (by linarith) (by linarith) (by linarith)]
  · have h5 : 0 ≤ 2 * h ^ 2 - 4 * h - x ^ 2 + 3 * x + 1 := by unfold Phi at hS; linarith
    linarith [H2_C3 (x := x) (h := h) (by linarith) (by linarith) (by linarith) h5]

theorem f_C4 (hr : Reg h x A) (h4 : 4 ≤ x) (hb : b = x + 1 ∨ x + 2 ≤ b) (hbq : b + 1 ≤ 2 * h) :
    2 * (2 * h - 1) * x * Phi h x b * (2 * Phi h 1 b - b) ≤ 2 * A * (2 * h - b) * Phi h 1 b ∨
      (2 * h - 1) * x * (2 * Phi h x b - b) ≤ A * (2 * h - b) := by
  rcases hr with ⟨h1, h2, rfl⟩ | ⟨h1, rfl⟩
  · rcases hb with rfl | hb
    · left
      linarith [H1_C41 (x := x) (h := h) (by linarith) (by linarith) (by linarith) (by linarith)]
    · right
      linarith [H1_C4 (x := x) (h := h) (b := b) (by linarith) (by linarith) (by linarith)]
  · right
    have hb' : x + 1 ≤ b := by rcases hb with h | h <;> linarith
    linarith [H2_C4 (x := x) (h := h) (b := b) (by linarith) (by linarith) (by linarith)]

/-- The facts used in the third regime, with a common multiplier `Λ`. -/
structure FactsA (h x A M Λ : ℝ) : Prop where
  pos : 0 ≤ Λ
  ltx : M ≤ x
  N : ∀ b : ℝ, 2 ≤ b → b + 1 ≤ 2 * h → (b = x ∨ x + 1 ≤ b ∨ b = x - 1 ∨ b ≤ x - 2) →
    4 * h * x * ((b - M) * (b * M - Λ * (h * (2 * h - b)))) ≤
      b * M * (A * (2 * h - b) - 4 * h * x * (Phi h x b - b))
  A4 : ∀ b : ℝ, 3 ≤ b → b ≤ x - 2 →
    (2 * h - 1) * x * (2 * Phi h x b - M) * (b * M) ≤
      b * M * A * (2 * h - b) + Λ * (4 * h ^ 2 * x * (2 * h - b) * (b - M))
  A5 : (x + 1) * M ≤ 2 * Phi h x 2 →
    4 * h * x * (2 * h - 1) * (x - 1) * M ^ 2 <
      (2 * A * M - Λ * (4 * h ^ 2 * x * (M - 2))) * ((2 * h - 1) * (2 * h - 2) - 1)
  A32a : x - 1 ≤ M →
    x * (2 * h - 1) ^ 2 * M * (2 * (x - 1) * Phi h x (x - 1) - M * ((x - 1) + 2)) ≤
      ((x - 1) * A * M + Λ * (4 * h ^ 2 * x * ((x - 1) - M))) *
        ((2 * h - 1) * (2 * h - (x - 1)) - 2)
  A32b : M ≤ x - 1 →
    x * (2 * h - 1) ^ 2 * M ^ 2 * (2 * Phi h x (x - 1) - ((x - 1) + 2)) ≤
      ((x - 1) * A * M + Λ * (4 * h ^ 2 * x * ((x - 1) - M))) *
        ((2 * h - 1) * (2 * h - (x - 1)) - 2)
  A31 : ∃ m : ℝ, 0 ≤ m ∧ m ≤ 1 ∧
    (x - 1 ≤ M →
      m * (4 * h * x * (2 * h - 1) * M * ((x - 1) * Phi h x (x - 1) - M * (x - 1))) +
        (1 - m) * (x * (2 * h - 1) ^ 2 * M * (2 * (x - 1) * Phi h x (x - 1) - M * ((x - 1) + 1))) ≤
      ((x - 1) * A * M + Λ * (4 * h ^ 2 * x * ((x - 1) - M))) *
        ((2 * h - 1) * (2 * h - (x - 1)) - 1)) ∧
    (M ≤ x - 1 →
      m * (4 * h * x * (2 * h - 1) * M ^ 2 * (Phi h x (x - 1) - (x - 1))) +
        (1 - m) * (x * (2 * h - 1) ^ 2 * M ^ 2 * (2 * Phi h x (x - 1) - ((x - 1) + 1))) ≤
      ((x - 1) * A * M + Λ * (4 * h ^ 2 * x * ((x - 1) - M))) *
        ((2 * h - 1) * (2 * h - (x - 1)) - 1))

theorem factsA (hr : Reg h x A) (h3 : 3 ≤ h) (h4 : 4 ≤ x) (hq : x + 1 ≤ 2 * h)
    (hE0 : A ≤ 4 * h * x * (M - 1))
    (hA : A * (2 * h - x) - 4 * h * x * (Phi h x x - x) < 4 * h * x * (x - M) ∨
      A * (2 * h - (x - 1)) - 4 * h * x * (Phi h x (x - 1) - (x - 1)) < 4 * h * x * (x - 1 - M)) :
    ∃ Λ, FactsA h x A M Λ := by
  have hhx : 0 < 4 * h * x := by positivity
  have hMx : M ≤ x := by
    rcases hA with hA | hA
    · have := f_E hr h4 hq (Or.inl rfl) (by linarith)
      have h5 : 0 ≤ 4 * h * x * (x - M) := by linarith
      linarith [nonneg_of_mul_nonneg_right h5 hhx]
    · have := f_E hr h4 hq (b := x - 1) (Or.inr le_rfl) (by linarith)
      have h5 : 0 ≤ 4 * h * x * (x - 1 - M) := by linarith
      linarith [nonneg_of_mul_nonneg_right h5 hhx]
  have hrA := hr
  rcases hr with ⟨h1, h2, rfl⟩ | ⟨h1, rfl⟩
  · -- `x ≤ h + 1/2`, multiplier `1`
    have c1 : 0 ≤ M * x - 2 * h * x + 2 * h + x ^ 2 - 2 * x := by
      have h5 : 0 ≤ 4 * h * (M * x - 2 * h * x + 2 * h + x ^ 2 - 2 * x) := by linarith
      exact nonneg_of_mul_nonneg_right h5 (by linarith)
    have hM1 : x - 1 < M := by
      have h5 : 0 < x * (M - (x - 1)) := by nlinarith
      linarith [(mul_pos_iff_of_pos_left (by linarith : (0 : ℝ) < x)).1 h5]
    have c2 : 0 ≤ -M*x - 2*h^2*x + 4*h^2 + 4*h*x^2 - 8*h*x - 2*x^3 + 5*x^2 := by
      rcases hA with hA | hA
      · have h5 : 0 ≤ 4 * h * (-M*x - 2*h^2*x + 4*h^2 + 4*h*x^2 - 8*h*x - 2*x^3 + 5*x^2) := by
          unfold Phi at hA; linarith
        exact nonneg_of_mul_nonneg_right h5 (by linarith)
      · exfalso
        have := f_E hrA h4 hq (b := x - 1) (Or.inr le_rfl) (by linarith)
        have h5 : 0 < 4 * h * x * (x - 1 - M) := by linarith
        linarith [(mul_pos_iff_of_pos_left hhx).1 h5]
    refine ⟨1, by norm_num, hMx, ?_, ?_, ?_, ?_, ?_, ⟨0, le_rfl, by norm_num, ?_, ?_⟩⟩
    · intro b hb2 hbq hb
      rcases hb with rfl | hb | rfl | hb
      · linarith [H1_N0 (x := b) (h := h) (M := M) (by linarith) (by linarith) (by linarith)
          (by linarith) c1 c2]
      · linarith [H1_N1 (x := x) (h := h) (b := b) (M := M) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) c1]
      · linarith [H1_Nm1 (x := x) (h := h) (M := M) (by linarith) (by linarith) (by linarith)
          (by linarith) c1 c2 (by linarith)]
      · linarith [H1_Nm2 (x := x) (h := h) (b := b) (M := M) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) c1 c2 (by linarith)]
    · intro b hb3 hbx
      linarith [H1_A4 (x := x) (h := h) (b := b) (M := M) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) c1 c2 (by linarith)]
    · intro _
      linarith [H1_A5 (x := x) (h := h) (M := M) (by linarith) (by linarith) (by linarith)
        (by linarith) c1 c2 (by linarith)]
    · intro _
      linarith [H1_A32 (x := x) (h := h) (M := M) (by linarith) (by linarith) (by linarith)
        (by linarith) c1 c2 (by linarith)]
    · intro h5; linarith
    · intro _
      linarith [H1_A31 (x := x) (h := h) (M := M) (by linarith) (by linarith) (by linarith)
        (by linarith) (by nlinarith [sq_nonneg (2 * h - 2 * x + 1)]) c1 c2]
    · intro h5; linarith
  · -- `x ≥ h + 1/2`, multiplier `17/20`
    have c0 : 0 ≤ 4*M*h*x - 8*h^2*x + 4*h^2 + 4*h*x^2 - 2*h*x - 2*h - 2*x^2 + x := by linarith
    have c2 : 0 ≤ h - x + 2 := by
      by_contra hcon
      push Not at hcon
      rcases hA with hA | hA
      · have := H2_big0 (x := x) (h := h) (by linarith) (by linarith) (by linarith)
        linarith
      · have := H2_big1 (x := x) (h := h) (by linarith) (by linarith) (by linarith)
        linarith
    have hAx : (0 ≤ -4*M*h*x - 8*h^3*x + 8*h^3 + 16*h^2*x^2 - 16*h^2*x - 4*h^2 - 8*h*x^3 + 10*h*x^2
          + 4*h*x + 2*x^3 - x^2) ∨
        (0 ≤ -4*M*h*x - 8*h^3*x + 8*h^3 + 16*h^2*x^2 - 24*h^2*x - 8*h*x^3 + 18*h*x^2 - 6*h*x - 2*h
          + 2*x^3 - 3*x^2 + x) := by
      rcases hA with hA | hA
      · left; unfold Phi at hA; linarith
      · right; unfold Phi at hA; linarith
    refine ⟨17 / 20, by norm_num, hMx, ?_, ?_, ?_, ?_, ?_, ⟨4 / 5, by norm_num, by norm_num, ?_, ?_⟩⟩
    · intro b hb2 hbq hb
      rcases hb with rfl | hb | rfl | hb
      · linarith [H2_N0 (x := b) (h := h) (M := M) (by linarith) (by linarith) (by linarith)
          c0 (by linarith)]
      · linarith [H2_N1 (x := x) (h := h) (b := b) (M := M) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) c0]
      · linarith [H2_Nm1 (x := x) (h := h) (M := M) (by linarith) (by linarith) (by linarith)
          c0 (by linarith)]
      · linarith [H2_Nm2 (x := x) (h := h) (b := b) (M := M) (by linarith) (by linarith)
          (by linarith) (by linarith) c0 (by linarith) c2]
    · intro b hb3 hbx
      rcases hAx with hAx | hAx
      · linarith [H2_A4a (x := x) (h := h) (b := b) (M := M) (by linarith) (by linarith)
          (by linarith) (by linarith) c0 (by linarith) c2 hAx]
      · linarith [H2_A4b (x := x) (h := h) (b := b) (M := M) (by linarith) (by linarith)
          (by linarith) (by linarith) c0 (by linarith) c2 hAx]
    · intro h5
      have c3 : 0 ≤ -M*x - M + 4*h^2 - 8*h - 2*x^2 + 8*x := by unfold Phi at h5; linarith
      linarith [H2_A5 (x := x) (h := h) (M := M) (by linarith) (by linarith) (by linarith)
        c0 (by linarith) c2 c3]
    · intro h5
      rcases hAx with hAx | hAx
      · linarith [H2_A32ax (x := x) (h := h) (M := M) (by linarith) (by linarith) (by linarith)
          c0 (by linarith) c2 hAx (by linarith)]
      · linarith [H2_A32ay (x := x) (h := h) (M := M) (by linarith) (by linarith) (by linarith)
          c0 (by linarith) c2 hAx (by linarith)]
    · intro h5
      rcases hAx with hAx | hAx
      · linarith [H2_A32bx (x := x) (h := h) (M := M) (by linarith) (by linarith) (by linarith)
          c0 (by linarith) c2 hAx]
      · linarith [H2_A32by (x := x) (h := h) (M := M) (by linarith) (by linarith) (by linarith)
          c0 (by linarith) c2 hAx]
    · intro h5
      rcases hAx with hAx | hAx
      · linarith [H2_A31ax (x := x) (h := h) (M := M) (by linarith) (by linarith) (by linarith)
          c0 (by linarith) c2 hAx (by linarith)]
      · linarith [H2_A31ay (x := x) (h := h) (M := M) (by linarith) (by linarith) (by linarith)
          c0 (by linarith) c2 hAx (by linarith)]
    · intro h5
      rcases hAx with hAx | hAx
      · linarith [H2_A31bx (x := x) (h := h) (M := M) (by linarith) (by linarith) (by linarith)
          c0 (by linarith) c2 hAx]
      · linarith [H2_A31by (x := x) (h := h) (M := M) (by linarith) (by linarith) (by linarith)
          c0 (by linarith) c2 hAx]

end Bound44
