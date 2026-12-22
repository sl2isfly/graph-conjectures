import GraphConjectures.LambdaTwo.Connected

/-!
# The second largest eigenvalue and the Randić index

For a connected graph `G` with at least two vertices let `λ₂` be the second largest eigenvalue of the adjacency matrix, `R` the Randić
index and `rad` the radius.

* `lambda2_add_sqrt_two_le`: `λ₂ + √2 ≤ R` if some vertex is adjacent to all others and `n ≥ 3`;
* `lambda2_add_one_le`: `λ₂ + 1 ≤ R` (conjecture #643, proved earlier by R. Maskrey with a theorem of Liu, Tang and Zhang);
* `row2`: `λ₂ ≤ R - √(2/rad)` and `row3`: `λ₂ ≤ R - √2/rad`, rows 2 and 3 of Table 1 of T. Cazenave, *Lemmas and conjectures in
  spectral graph theory*, arXiv:2611.03879.
-/

open Finset SimpleGraph

namespace LambdaTwo

variable {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W} [DecidableRel G.Adj]

/-- A graph of radius one has a vertex that is adjacent to all others. -/
theorem exists_apex (hG : G.Connected) (hr : G.radius.toNat = 1) : ∃ a, ∀ v, v ≠ a → G.Adj a v := by
  have := hG.nonempty
  obtain ⟨a, ha⟩ := G.exists_eccent_eq_radius
  refine ⟨a, fun v hv => ?_⟩
  have h1 : G.edist a v ≤ G.radius := by rw [← ha]; exact edist_le_eccent
  have h2 : G.radius = 1 := by
    rw [← ENat.natCast_toNat (radius_ne_top_iff.2 hG), hr]; rfl
  rw [h2, ← (hG.preconnected a v).coe_dist_eq_edist] at h1
  have h3 : G.dist a v ≤ 1 := by exact_mod_cast h1
  have h4 : G.dist a v ≠ 0 := fun h => hv ((hG.preconnected a v).dist_eq_zero_iff.1 h).symm
  exact dist_eq_one_iff_adj.1 (by omega)

/-- Both rows follow from this: `λ₂ + √2 ≤ R` for radius one, and `λ₂ + 1 ≤ R` always. -/
theorem lambda2_add_sqrt_two_le' (hG : G.Connected) (hn : 1 < Fintype.card W) (hr : G.radius.toNat = 1) :
    lambda2 G hn + √2 ≤ randic G := by
  rcases Nat.lt_or_ge (Fintype.card W) 3 with h | h
  · obtain ⟨b, h1, h2, h3⟩ := exists_eigenvalues hG hn
    have h4 := h3 (by omega)
    have h5 : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith [le_max_right b 0]
  · obtain ⟨a, ha⟩ := exists_apex hG hr
    exact lambda2_add_sqrt_two_le ha h

theorem radius_pos (hG : G.Connected) (hn : 1 < Fintype.card W) : 1 ≤ G.radius.toNat := by
  have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.1 hn
  rw [Nat.one_le_iff_ne_zero, ne_eq, ENat.toNat_eq_zero]
  exact fun h => h.elim radius_ne_zero_of_nontrivial (radius_ne_top_iff.2 hG)

/-- **Row 2** of the table: `λ₂ ≤ R - √(2/rad)` for every connected graph with at least two vertices. -/
theorem row2 (hG : G.Connected) (hn : 1 < Fintype.card W) :
    lambda2 G hn ≤ randic G - √(2 / (G.radius.toNat : ℝ)) := by
  rcases (radius_pos hG hn).eq_or_lt with hr | hr
  · have := lambda2_add_sqrt_two_le' hG hn hr.symm
    rw [← hr]; norm_num; linarith
  · have h1 := lambda2_add_one_le hG hn
    have h2 : (2 : ℝ) ≤ G.radius.toNat := by exact_mod_cast hr
    have h3 : √(2 / (G.radius.toNat : ℝ)) ≤ 1 := by
      rw [Real.sqrt_le_left zero_le_one, one_pow, div_le_one (by linarith)]; exact h2
    linarith

/-- **Row 3** of the table: `λ₂ ≤ R - √2/rad` for every connected graph with at least two vertices. -/
theorem row3 (hG : G.Connected) (hn : 1 < Fintype.card W) :
    lambda2 G hn ≤ randic G - √2 / (G.radius.toNat : ℝ) := by
  rcases (radius_pos hG hn).eq_or_lt with hr | hr
  · have := lambda2_add_sqrt_two_le' hG hn hr.symm
    rw [← hr]; norm_num; linarith
  · have h1 := lambda2_add_one_le hG hn
    have h2 : (2 : ℝ) ≤ G.radius.toNat := by exact_mod_cast hr
    have h3 : √2 / (G.radius.toNat : ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]
      have : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      linarith
    linarith

/-- The number `lambda2 G hn` is an eigenvalue of the adjacency matrix, and apart from one index all eigenvalues are at most
`lambda2 G hn`. -/
theorem lambda2_spec (hn : 1 < Fintype.card W) :
    lambda2 G hn ∈ spectrum ℝ (G.adjMatrix ℝ) ∧
      ∃ i, lambda2 G hn ≤ (G.isHermitian_adjMatrix (R := ℝ)).eigenvalues i ∧
        ∀ j, j ≠ i → (G.isHermitian_adjMatrix (R := ℝ)).eigenvalues j ≤ lambda2 G hn := by
  set hA := G.isHermitian_adjMatrix (R := ℝ) with hAdef
  set q := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card W)) with hq
  have h0 : ∀ k, hA.eigenvalues (q k) = hA.eigenvalues₀ k := fun k => by
    simp only [Matrix.IsHermitian.eigenvalues, hq, Equiv.symm_apply_apply]
  refine ⟨?_, q ⟨0, by omega⟩, ?_, fun j hj => ?_⟩
  · have := hA.eigenvalues_mem_spectrum_real (q ⟨1, hn⟩)
    rwa [h0] at this
  · rw [h0]; exact hA.eigenvalues₀_antitone (by rw [Fin.le_def]; exact Nat.zero_le _)
  · obtain ⟨k, rfl⟩ := q.surjective j
    rw [h0]
    refine hA.eigenvalues₀_antitone ?_
    rw [Fin.le_def]
    have : (k : ℕ) ≠ 0 := fun h => hj (by congr 1; exact Fin.ext h)
    change 1 ≤ (k : ℕ)
    omega

end LambdaTwo

#print axioms LambdaTwo.lambda2_add_sqrt_two_le
#print axioms LambdaTwo.lambda2_add_one_le
#print axioms LambdaTwo.row2
#print axioms LambdaTwo.row3
