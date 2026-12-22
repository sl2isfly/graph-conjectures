import GraphConjectures.Bound46.Large

namespace Bound46

open Finset SimpleGraph Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `m_i`, the average degree of the neighbours of `i`. -/
noncomputable def avgDeg (i : V) : ℝ :=
  (∑ j ∈ G.neighborFinset i, (G.degree j : ℝ)) / G.degree i

/-- The expression under the square root in Bound 46 of Brankov, Hansen and Stevanović:
`2 (d_i² + d_j²) - 16 d_i d_j / (m_i + m_j) + 4`. -/
noncomputable def W (i j : V) : ℝ :=
  2 * ((G.degree i : ℝ) ^ 2 + (G.degree j : ℝ) ^ 2) -
    16 * (G.degree i : ℝ) * G.degree j / (avgDeg G i + avgDeg G j) + 4

variable {G}

theorem avgDeg_eq (i : V) : avgDeg G i = (sZ G i : ℝ) / dZ G i := by
  unfold avgDeg sZ dZ; push_cast; rfl

theorem edgeCond_of_lt {q : ℝ} (h : ∀ i j, G.Adj i j → W G i j < (q - 2) ^ 2) : EdgeCond G q := by
  intro i j hij
  have hW := h i j hij
  have h1 : (1 : ℝ) ≤ dZ G i := by exact_mod_cast dZ_pos hij
  have h2 : (1 : ℝ) ≤ dZ G j := by exact_mod_cast dZ_pos hij.symm
  have hs1 : (1 : ℝ) ≤ sZ G i := by
    have := sZ_ge hij.symm
    have h3 := dZ_pos hij
    have h4 := dZ_pos hij.symm
    exact_mod_cast (by linarith : (1 : ℤ) ≤ sZ G i)
  have hs2 : (1 : ℝ) ≤ sZ G j := by
    have := sZ_ge hij
    have h3 := dZ_pos hij
    have h4 := dZ_pos hij.symm
    exact_mod_cast (by linarith : (1 : ℤ) ≤ sZ G j)
  have e1 : (G.degree i : ℝ) = dZ G i := by unfold dZ; push_cast; rfl
  have e2 : (G.degree j : ℝ) = dZ G j := by unfold dZ; push_cast; rfl
  unfold W at hW
  rw [avgDeg_eq, avgDeg_eq, e1, e2] at hW
  set m : ℝ := (sZ G i : ℝ) / dZ G i + sZ G j / dZ G j with hm
  have hmpos : 0 < m := by rw [hm]; positivity
  have h5 : 2 * (dZ G i : ℝ) ^ 2 + 2 * (dZ G j : ℝ) ^ 2 - q ^ 2 + 4 * q <
      16 * (dZ G i : ℝ) * dZ G j / m := by nlinarith
  rw [lt_div_iff₀ hmpos] at h5
  linarith

theorem localData_of_sub {q : ℝ} {y : V → ℝ} (hq : 0 < q) (hy : ∀ v, 0 ≤ y v) (hy0 : ∃ v, 0 < y v)
    (hsub : ∀ v, (q - G.degree v) * y v ≤ ∑ w ∈ G.neighborFinset v, y w) {C : ℤ} (hC : C < 100) :
    LocalData G q C := by
  have hCR : (C : ℝ) < 100 := by exact_mod_cast hC
  set c : ℝ := -(C : ℝ) / 100 with hc
  have hc1 : -1 < c := by rw [hc]; linarith
  have hdeg : ∀ v, 0 < y v → 1 ≤ dZ G v := by
    intro v hv
    by_contra hcon
    have h0 : G.degree v = 0 := by unfold dZ at hcon; omega
    have h1 := hsub v
    have h2 : G.neighborFinset v = ∅ := by
      rw [← Finset.card_eq_zero, G.card_neighborFinset_eq_degree]; exact h0
    rw [h0, h2, Finset.sum_empty] at h1
    push_cast at h1
    nlinarith
  obtain ⟨v0, hv0⟩ := hy0
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun v => 0 < y v)
    (fun v => y v / (dZ G v + c)) ⟨v0, by simp [hv0]⟩
  have hyu : 0 < y u := by simpa using hu
  have hdu := hdeg u hyu
  have hduR : (1 : ℝ) ≤ dZ G u := by exact_mod_cast hdu
  have hg : ∀ v, 1 ≤ dZ G v → y v * (dZ G u + c) / y u ≤ dZ G v + c := by
    intro v hv
    have hvR : (1 : ℝ) ≤ dZ G v := by exact_mod_cast hv
    rw [div_le_iff₀ hyu]
    rcases (hy v).eq_or_lt with h | h
    · rw [← h, zero_mul]; nlinarith
    · have h1 := hmax v (by simp [h])
      rw [div_le_div_iff₀ (by linarith) (by linarith)] at h1
      linarith
  have hnb : ∀ v, ∀ w ∈ G.neighborFinset v, 1 ≤ dZ G w := fun v w hw =>
    dZ_pos ((G.mem_neighborFinset v w).1 hw).symm
  have e : ∀ v, (G.degree v : ℝ) = dZ G v := fun v => by unfold dZ; push_cast; rfl
  have hr : 0 ≤ (dZ G u + c) / y u := div_nonneg (by linarith) hyu.le
  refine ⟨u, fun v => y v * (dZ G u + c) / y u, hdu, ?_, ?_, ?_⟩
  · intro w hw
    have := hg w (hnb u w hw)
    rw [hc] at this ⊢
    linarith
  · intro w _
    have h1 := mul_le_mul_of_nonneg_right (hsub w) hr
    rw [Finset.sum_mul] at h1
    have h2 : ∑ v ∈ G.neighborFinset w, y v * ((dZ G u + c) / y u) ≤
        ∑ v ∈ G.neighborFinset w, ((dZ G v : ℝ) + c) := by
      refine Finset.sum_le_sum fun v hv => ?_
      have := hg v (hnb w v hv)
      rwa [mul_div_assoc] at this
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h2
    have h3 : ((G.neighborFinset w).card : ℝ) = dZ G w := by exact_mod_cast card_eq (G := G) w
    have h4 : ∑ v ∈ G.neighborFinset w, (dZ G v : ℝ) = sZ G w := by unfold sZ; push_cast; rfl
    rw [h3, h4] at h2
    rw [e w] at h1
    have h5 : (q - dZ G w) * (y w * (dZ G u + c) / y u) = (q - dZ G w) * y w * ((dZ G u + c) / y u) := by
      ring
    simp only
    rw [h5]
    rw [hc] at h1 h2 ⊢
    linarith
  · have h1 := mul_le_mul_of_nonneg_right (hsub u) hr
    rw [Finset.sum_mul, e u] at h1
    have h2 : (q - dZ G u) * y u * ((dZ G u + c) / y u) = (q - dZ G u) * (dZ G u + c) := by
      field_simp
    rw [h2] at h1
    have h3 : ∑ w ∈ G.neighborFinset u, y w * (dZ G u + c) / y u =
        ∑ w ∈ G.neighborFinset u, y w * ((dZ G u + c) / y u) :=
      Finset.sum_congr rfl fun w _ => by rw [mul_div_assoc]
    simp only
    rw [h3]
    have h4 : (dZ G u : ℝ) - C / 100 = dZ G u + c := by rw [hc]; ring
    rw [h4]; exact h1

/-- The heart of the matter: a non-negative, non-zero `y` with `(D + A) y ≥ q y` and `q ≥ Δ + 1`
forces an edge with `W i j ≥ (q - 2)²`. -/
theorem exists_edge_of_sub {q : ℝ} (hdq : ∀ v, (G.degree v : ℝ) + 1 ≤ q) {y : V → ℝ}
    (hy : ∀ v, 0 ≤ y v) (hy0 : ∃ v, 0 < y v)
    (hsub : ∀ v, (q - G.degree v) * y v ≤ ∑ w ∈ G.neighborFinset v, y w) :
    ∃ i j, G.Adj i j ∧ (q - 2) ^ 2 ≤ W G i j := by
  by_contra hcon
  push Not at hcon
  have hE := edgeCond_of_lt hcon
  have hq0 : 0 < q := by
    obtain ⟨v, _⟩ := hy0
    have := hdq v
    have : (0 : ℝ) ≤ G.degree v := Nat.cast_nonneg _
    linarith
  have hloc : ∀ C : ℤ, 0 ≤ C → C < 100 → LocalData G q C := fun C _ hC =>
    localData_of_sub hq0 hy hy0 hsub hC
  have hq2 : 2 ≤ q := by
    obtain ⟨u, _, hu, _⟩ := hloc 0 le_rfl (by norm_num)
    have h1 := hdq u
    have h2 : (1 : ℝ) ≤ G.degree u := by unfold dZ at hu; exact_mod_cast hu
    linarith
  have hΔ : ∀ v, dZ G v ≤ (G.maxDegree : ℤ) := fun v => by
    unfold dZ; exact_mod_cast G.degree_le_maxDegree v
  have hΔq : (((G.maxDegree : ℤ)) : ℝ) + 1 ≤ q := by
    obtain ⟨v, _⟩ := hy0
    have : Nonempty V := ⟨v⟩
    obtain ⟨w, hw⟩ := G.exists_maximal_degree_vertex
    rw [hw]; push_cast; exact hdq w
  rcases le_or_gt q (7 / 2) with h1 | h1
  · exact case_small hq2 h1 hΔ hΔq hE hloc
  · rcases le_or_gt q 8 with h2 | h2
    · exact case_mid h1 h2 hΔ hΔq hE hloc
    · exact case_large h2 hΔ hΔq hE (hloc 0 le_rfl (by norm_num))

/-- **Bound 46 of Brankov, Hansen and Stevanović.**  Let `G` be a finite simple graph with at least
one edge.  Every eigenvalue `μ` of its Laplacian matrix (in particular the largest one) satisfies
`μ ≤ 2 + √(2 (d_i² + d_j²) - 16 d_i d_j / (m_i + m_j) + 4)` for some edge `ij`, where `d` are the
degrees and `m` the average degrees of the neighbours. -/
theorem bound46 (hG : ∃ i j, G.Adj i j) {μ : ℝ}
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
    refine ⟨μ, le_rfl, by linarith, exists_edge_of_sub (fun v => by linarith [hmax v])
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
    refine ⟨G.degree v0 + 1, hcase.le, by linarith, exists_edge_of_sub (fun v => by linarith [hmax v])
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

#print axioms bound46

end Bound46
