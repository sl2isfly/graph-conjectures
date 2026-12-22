import GraphConjectures.Bound44.Small
import GraphConjectures.Bound46.Main

/-! # Bound 44 of Brankov, Hansen and Stevanović -/

namespace Bound44

open Finset SimpleGraph Matrix Bound46

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The expression under the square root in Bound 44 of Brankov, Hansen and Stevanović:
`2 ((d_i - 1)² + (d_j - 1)² + m_i m_j - d_i d_j)`, where `m_i` is the average degree of the
neighbours of `i`. -/
noncomputable def W (i j : V) : ℝ :=
  2 * (((G.degree i : ℝ) - 1) ^ 2 + ((G.degree j : ℝ) - 1) ^ 2 +
    Bound46.avgDeg G i * Bound46.avgDeg G j - (G.degree i : ℝ) * G.degree j)

variable {G}

theorem ec_of_lt {q : ℝ} (h : ∀ i j, G.Adj i j → W G i j < (q - 2) ^ 2) : EC G (q / 2) := by
  intro i j hij
  have hW := h i j hij
  have h1 : (0 : ℝ) < dZ G i := by exact_mod_cast dZ_pos hij
  have h2 : (0 : ℝ) < dZ G j := by exact_mod_cast dZ_pos hij.symm
  have e1 : (G.degree i : ℝ) = dZ G i := by unfold dZ; push_cast; rfl
  have e2 : (G.degree j : ℝ) = dZ G j := by unfold dZ; push_cast; rfl
  unfold W at hW
  rw [avgDeg_eq, avgDeg_eq, e1, e2] at hW
  have h3 : (sZ G i : ℝ) / dZ G i * (sZ G j / dZ G j) < Phi (q / 2) (dZ G i) (dZ G j) := by
    unfold Phi; linarith
  have h4 := mul_lt_mul_of_pos_left h3 (mul_pos h1 h2)
  have e : (dZ G i : ℝ) * dZ G j * ((sZ G i : ℝ) / dZ G i * (sZ G j / dZ G j)) =
      sZ G i * sZ G j := by field_simp
  rwa [e] at h4

/-- A non-negative, non-zero `y` with `(D + A) y ≥ q y` and `q ≥ Δ + 1` forces an edge with
`W i j ≥ (q - 2)²`. -/
theorem exists_edge_of_sub {q : ℝ} (hq2 : 2 ≤ q) (hdq : ∀ v, (G.degree v : ℝ) + 1 ≤ q) {y : V → ℝ}
    (hy : ∀ v, 0 ≤ y v) (hy0 : ∃ v, 0 < y v)
    (hsub : ∀ v, (q - G.degree v) * y v ≤ ∑ w ∈ G.neighborFinset v, y w) :
    ∃ i j, G.Adj i j ∧ (q - 2) ^ 2 ≤ W G i j := by
  by_contra hcon
  push Not at hcon
  have hE := ec_of_lt hcon
  have e : ∀ v, (G.degree v : ℝ) = dZ G v := fun v => by unfold dZ; push_cast; rfl
  have hdq' : ∀ v, (dZ G v : ℝ) + 1 ≤ q := fun v => by rw [← e]; exact hdq v
  have hy' : SubSol G q y := ⟨hy, fun v => by rw [← e]; exact hsub v⟩
  rcases le_total q 6 with h6 | h6
  · exact no_subSol_small hq2 h6 hE hdq' hy' hy0
  · have e2 : 2 * (q / 2) = q := by ring
    exact no_subSol_large (h := q / 2) (by linarith) hE (by rw [e2]; exact hdq')
      (by rw [e2]; exact hy') hy0

/-- **Bound 44 of Brankov, Hansen and Stevanović.**  Let `G` be a finite simple graph with at least
one edge.  Every eigenvalue `μ` of its Laplacian matrix (in particular the largest one) satisfies
`μ ≤ 2 + √(2 ((d_i - 1)² + (d_j - 1)² + m_i m_j - d_i d_j))` for some edge `ij`, where `d` are the
degrees and `m` the average degrees of the neighbours. -/
theorem bound44 (hG : ∃ i j, G.Adj i j) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (G.lapMatrix ℝ).mulVecLin μ) :
    ∃ i j, G.Adj i j ∧ 0 ≤ W G i j ∧ μ ≤ 2 + √(W G i j) := by
  -- it suffices to find `q ≥ μ`, `q ≥ 2`, with the property of the previous theorem
  suffices h : ∃ q : ℝ, μ ≤ q ∧ 2 ≤ q ∧ ∃ i j, G.Adj i j ∧ (q - 2) ^ 2 ≤ W G i j by
    obtain ⟨q, h1, h2, i, j, hij, hW⟩ := h
    refine ⟨i, j, hij, (sq_nonneg _).trans hW, ?_⟩
    have : q - 2 ≤ √(W G i j) := Real.le_sqrt_of_sq_le hW
    linarith
  obtain ⟨i0, j0, h0⟩ := hG
  have : Nonempty V := ⟨i0⟩
  obtain ⟨v0, hv0⟩ := G.exists_maximal_degree_vertex
  have hdv0 : 1 ≤ G.degree v0 := by
    have h1 := dZ_pos h0
    have h2 := G.degree_le_maxDegree i0
    unfold dZ at h1
    rw [hv0] at h2
    omega
  have hdv0R : (1 : ℝ) ≤ G.degree v0 := by exact_mod_cast hdv0
  have hmax : ∀ v, (G.degree v : ℝ) ≤ G.degree v0 := fun v => by
    rw [← hv0]; exact_mod_cast G.degree_le_maxDegree v
  rcases le_or_gt ((G.degree v0 : ℝ) + 1) μ with hcase | hcase
  · -- `μ ≥ Δ + 1`: use the absolute values of an eigenvector
    obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
    have hx0 : x ≠ 0 := hx.2
    have hxe : ∀ v, G.degree v * x v - ∑ w ∈ G.neighborFinset v, x w = μ * x v := by
      intro v
      have := congrFun hx.apply_eq_smul v
      rw [Matrix.mulVecLin_apply, SimpleGraph.lapMatrix_mulVec_apply] at this
      simpa using this
    refine ⟨μ, le_rfl, by linarith, exists_edge_of_sub (by linarith) (fun v => by linarith [hmax v])
      (y := fun v => |x v|) (fun v => abs_nonneg _) ?_ ?_⟩
    · obtain ⟨v, hv⟩ := Function.ne_iff.1 hx0
      exact ⟨v, abs_pos.2 hv⟩
    · intro v
      have h1 : (μ - G.degree v) * |x v| ≤ |(μ - G.degree v) * x v| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
      have h2 : (μ - G.degree v) * x v = -∑ w ∈ G.neighborFinset v, x w := by
        have := hxe v; linarith
      rw [h2, abs_neg] at h1
      exact h1.trans (Finset.abs_sum_le_sum_abs _ _)
  · -- otherwise `q = Δ + 1` and the vector of a star
    refine ⟨G.degree v0 + 1, hcase.le, by linarith,
      exists_edge_of_sub (by linarith) (fun v => by linarith [hmax v])
      (y := fun v => if v = v0 then (G.degree v0 : ℝ) else if G.Adj v0 v then 1 else 0) ?_ ?_ ?_⟩
    · intro v; split_ifs <;> linarith
    · exact ⟨v0, by simp; linarith⟩
    · intro v
      have hnn : ∀ w, (0 : ℝ) ≤ if w = v0 then (G.degree v0 : ℝ) else if G.Adj v0 w then 1 else 0 := by
        intro w; split_ifs <;> linarith
      by_cases hv : v = v0
      · subst hv
        have : ∑ w ∈ G.neighborFinset v, (if w = v then (G.degree v : ℝ) else if G.Adj v w then 1 else 0) =
            G.degree v := by
          rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ))]
          · simp
          · intro w hw
            have ha := (G.mem_neighborFinset v w).1 hw
            rw [ite_eq_right ha.ne', ite_eq_left ha]
        rw [this]; simp
      · by_cases ha : G.Adj v0 v
        · have hmem : v0 ∈ G.neighborFinset v := (G.mem_neighborFinset v v0).2 ha.symm
          have h1 := Finset.single_le_sum (f := fun w => if w = v0 then (G.degree v0 : ℝ) else
            if G.Adj v0 w then 1 else 0) (fun w _ => hnn w) hmem
          simp only [ite_true] at h1
          rw [ite_eq_right hv, ite_eq_left ha]
          have : (1 : ℝ) ≤ G.degree v := by
            have := dZ_pos ha.symm
            unfold dZ at this; exact_mod_cast this
          linarith
        · rw [ite_eq_right hv, ite_eq_right ha, mul_zero]
          exact Finset.sum_nonneg fun w _ => hnn w

#print axioms bound44

end Bound44
