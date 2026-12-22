import GraphConjectures.LaplacianEnergy.Lines

/-!
# The graph on 63 vertices

The 27 lines, four complete graphs `K₉`, and one edge from line `0` to each complete graph.
-/

open Finset SimpleGraph

namespace LaplacianEnergy

/-- The 27 lines and the vertices of four complete graphs `K₉`. -/
abbrev LVertex := Fin 27 ⊕ (Fin 4 × Fin 9)

/-- The adjacency relation. -/
def LRel : LVertex → LVertex → Prop
  | .inl i, .inl j => meet i j = true
  | .inr p, .inr q => p.1 = q.1 ∧ p.2 ≠ q.2
  | .inl i, .inr q => i = 0 ∧ q.2 = 0
  | .inr p, .inl j => j = 0 ∧ p.2 = 0

instance : DecidableRel LRel
  | .inl i, .inl j => inferInstanceAs (Decidable (meet i j = true))
  | .inr p, .inr q => inferInstanceAs (Decidable (p.1 = q.1 ∧ p.2 ≠ q.2))
  | .inl i, .inr q => inferInstanceAs (Decidable (i = 0 ∧ q.2 = 0))
  | .inr p, .inl j => inferInstanceAs (Decidable (j = 0 ∧ p.2 = 0))

/-- The 27 lines with four complete graphs `K₉` attached to line `0`. -/
def linesGraph : SimpleGraph LVertex where
  Adj := LRel
  symm := ⟨by
    rintro (i | p) (j | q) h
    · exact (meet_symm j i).trans h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (i | p) h
    · have : meet i i = true := h
      rw [meet_self] at this
      exact Bool.false_ne_true this
    · exact h.2 rfl⟩

instance : DecidableRel linesGraph.Adj := inferInstanceAs (DecidableRel LRel)

theorem card_lvertex : Fintype.card LVertex = 63 := by
  simp [LVertex]

theorem linesGraph_connected : linesGraph.Connected := by
  have h0 : ∀ k : Fin 27, k = 0 ∨ meet 0 k = true → linesGraph.Reachable (.inl 0) (.inl k) := by
    rintro k (rfl | h)
    · rfl
    · exact Adj.reachable (show linesGraph.Adj (.inl 0) (.inl k) from h)
  have h3 : ∀ v, linesGraph.Reachable (.inl 0) v := by
    rintro (j | ⟨k, i⟩)
    · rcases meet_reach j with rfl | ⟨k, hk, hj⟩
      · rfl
      · exact (h0 k hk).trans (Adj.reachable (show linesGraph.Adj (.inl k) (.inl j) from hj))
    · have h2 : linesGraph.Reachable (.inl 0) (.inr (k, 0)) :=
        Adj.reachable (show linesGraph.Adj (.inl 0) (.inr (k, 0)) from ⟨rfl, rfl⟩)
      by_cases hi : i = 0
      · rw [hi]; exact h2
      · exact h2.trans (Adj.reachable (show linesGraph.Adj (.inr (k, 0)) (.inr (k, i)) from ⟨rfl, fun h => hi h.symm⟩))
  exact { preconnected := fun v w => (h3 v).symm.trans (h3 w), nonempty := ⟨.inl 0⟩ }

/-- A sum over the ordered pairs of adjacent vertices. -/
theorem sum_ladj (F : LVertex → LVertex → ℝ) : (∑ v, ∑ w, if linesGraph.Adj v w then F v w else 0) =
    (∑ i, ∑ j, if meet i j then F (.inl i) (.inl j) else 0) +
      ((∑ k, F (.inl 0) (.inr (k, 0))) + ∑ k, F (.inr (k, 0)) (.inl 0)) +
      ∑ k, ((∑ i, ∑ j, F (.inr (k, i)) (.inr (k, j))) - ∑ i, F (.inr (k, i)) (.inr (k, i))) := by
  have a1 : ∀ i j, linesGraph.Adj (.inl i) (.inl j) ↔ meet i j = true := fun _ _ => Iff.rfl
  have a2 : ∀ i k j, linesGraph.Adj (.inl i) (.inr (k, j)) ↔ i = 0 ∧ j = 0 := fun _ _ _ => Iff.rfl
  have a3 : ∀ k i j, linesGraph.Adj (.inr (k, i)) (.inl j) ↔ j = 0 ∧ i = 0 := fun _ _ _ => Iff.rfl
  have a4 : ∀ k i l j, linesGraph.Adj (.inr (k, i)) (.inr (l, j)) ↔ k = l ∧ i ≠ j := fun _ _ _ _ => Iff.rfl
  have b2 : (∑ i, ∑ k, ∑ j, if i = 0 ∧ j = 0 then F (.inl i) (.inr (k, j)) else 0) = ∑ k, F (.inl 0) (.inr (k, 0)) := by
    simp only [ite_and]
    rw [Finset.sum_comm]
    simp
  have b3 : (∑ k, ∑ i, ∑ j, if j = 0 ∧ i = 0 then F (.inr (k, i)) (.inl j) else 0) = ∑ k, F (.inr (k, 0)) (.inl 0) := by
    simp only [ite_and]
    simp
  have b4 : (∑ k, ∑ i, ∑ l, ∑ j, if k = l ∧ i ≠ j then F (.inr (k, i)) (.inr (l, j)) else 0) =
      ∑ k, ((∑ i, ∑ j, F (.inr (k, i)) (.inr (k, j))) - ∑ i, F (.inr (k, i)) (.inr (k, i))) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : ∀ l : Fin 4, ∀ j : Fin 9, (if k = l ∧ i ≠ j then F (.inr (k, i)) (.inr (l, j)) else 0) =
        if k = l then (F (.inr (k, i)) (.inr (l, j)) - if i = j then F (.inr (k, i)) (.inr (l, j)) else 0) else 0 := by
      intro l j; split_ifs <;> simp_all
    simp only [h]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, mem_univ, ite_true, Finset.sum_sub_distrib]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, a1, a2, a3, a4, Finset.sum_add_distrib, b2, b3, b4]
  ring

/-- Twice the number of edges is `566`. -/
theorem two_mul_card_ledges : 2 * (#linesGraph.edgeFinset : ℝ) = 566 := by
  have h1 : 2 * (#linesGraph.edgeFinset : ℝ) = ∑ v, ∑ w, if linesGraph.Adj v w then (1 : ℝ) else 0 := by
    have := linesGraph.sum_degrees_eq_twice_card_edges
    have h2 : (2 * #linesGraph.edgeFinset : ℝ) = ∑ v, (linesGraph.degree v : ℝ) := by exact_mod_cast this.symm
    rw [h2]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← card_neighborFinset_eq_degree, Finset.sum_boole]
    congr 2
    ext w; simp
  have a1 : ∀ i, ∑ j, (if meet i j then (1 : ℝ) else 0) = 10 := fun i => by
    have := congrArg (Int.cast (R := ℝ)) (meet_deg i)
    push_cast at this
    simpa using this
  rw [h1, sum_ladj fun _ _ => 1]
  simp only [a1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

theorem avgDeg_lines : avgDeg linesGraph = 566 / 63 := by
  rw [avgDeg, two_mul_card_ledges, card_lvertex]
  norm_num

/-- The Laplacian form is at least `9` times the squared distance to the space spanned by the indicator vectors of the five pieces, plus
the contribution of one connecting edge. -/
theorem le_lapForm_lines (x : LVertex → ℝ) :
    9 * ((∑ v, x v ^ 2) - ((∑ i, x (.inl i)) ^ 2 / 27 + ∑ k, (∑ i, x (.inr (k, i))) ^ 2 / 9)) +
      (x (.inl 0) - x (.inr (0, 0))) ^ 2 ≤ lapForm linesGraph x := by
  have h1 : ∀ f : Fin 9 → ℝ, ∑ i, ∑ j, (f i - f j) ^ 2 = 18 * ∑ i, f i ^ 2 - 2 * (∑ i, f i) ^ 2 := fun f => by
    have h2 : ∀ i j, (f i - f j) ^ 2 = f i ^ 2 + f j ^ 2 - 2 * f i * f j := fun i j => by ring
    simp only [h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    push_cast
    ring
  have h2 := lines_form fun i => x (.inl i)
  have h3 : (x (.inl 0) - x (.inr (0, 0))) ^ 2 ≤ ∑ k, (x (.inl 0) - x (.inr (k, 0))) ^ 2 :=
    Finset.single_le_sum (f := fun k : Fin 4 => (x (.inl 0) - x (.inr (k, 0))) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ 0)
  have h4 : ∑ k, (x (.inr (k, 0)) - x (.inl 0)) ^ 2 = ∑ k, (x (.inl 0) - x (.inr (k, 0))) ^ 2 :=
    Finset.sum_congr rfl fun k _ => by ring
  rw [lapForm, sum_ladj fun v w => (x v - x w) ^ 2, h4]
  simp only [h1, Fintype.sum_sum_type, Fintype.sum_prod_type, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, sub_zero, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div]
  linarith

/-- The indicator vectors of the five pieces. -/
def lind : Option (Fin 4) → LVertex → ℝ
  | none, .inl _ => 1
  | none, .inr _ => 0
  | some _, .inl _ => 0
  | some k, .inr p => if p.1 = k then 1 else 0

theorem lind_sq : ∀ j, ∑ v, lind j v ^ 2 = j.elim 27 fun _ => 9
  | none => by
    simp only [Fintype.sum_sum_type, lind, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Option.elim]
    norm_num
  | some k => by
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, lind, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, Option.elim, ite_pow, one_pow]
    rw [Finset.sum_comm]
    simp

theorem sum_lind_mul (x : LVertex → ℝ) : ∑ j, (∑ v, lind j v * x v) ^ 2 / ∑ v, lind j v ^ 2 =
    (∑ i, x (.inl i)) ^ 2 / 27 + ∑ k, (∑ i, x (.inr (k, i))) ^ 2 / 9 := by
  simp only [lind_sq, Fintype.sum_option, Option.elim]
  congr 1
  · simp only [Fintype.sum_sum_type, lind, one_mul, zero_mul, Finset.sum_const_zero, add_zero]
  · refine Finset.sum_congr rfl fun k _ => ?_
    congr 2
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, lind, zero_mul, Finset.sum_const_zero, zero_add, ite_mul, one_mul]
    rw [Finset.sum_comm]
    simp

/-- The Laplacian energy of the graph is less than `90`. -/
theorem lapEnergy_lines : lapEnergy linesGraph < 5660 / 63 := by
  have : Nonempty LVertex := ⟨.inl 0⟩
  have hD := avgDeg_lines
  have h := lapEnergy_lt linesGraph lind (fun j => by rw [lind_sq]; cases j <;> norm_num) (.inl 0) (.inr (0, 0)) (fun x => ?_) none
    (by simp [lind]) (by rw [hD]; norm_num)
  · rw [hD, Fintype.card_option, Fintype.card_fin] at h
    norm_num at h
    linarith
  · have h1 := le_lapForm_lines x
    rw [sum_lind_mul]
    set T := (∑ v, x v ^ 2) - ((∑ i, x (.inl i)) ^ 2 / 27 + ∑ k, (∑ i, x (.inr (k, i))) ^ 2 / 9) with hT
    have h2 : 0 ≤ T := by
      have c1 : (∑ i, x (.inl i)) ^ 2 ≤ 27 * ∑ i, x (.inl i) ^ 2 := by
        have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 27))) (f := fun i => x (.inl i))
        simpa using this
      have c2 : ∀ k, (∑ i, x (.inr (k, i))) ^ 2 / 9 ≤ ∑ i, x (.inr (k, i)) ^ 2 := fun k => by
        have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 9))) (f := fun i => x (.inr (k, i)))
        rw [div_le_iff₀ (by norm_num)]
        have h3 : (#(univ : Finset (Fin 9)) : ℝ) = 9 := by simp
        rw [h3] at this
        linarith
      have c3 := Finset.sum_le_sum fun k (_ : k ∈ (univ : Finset (Fin 4))) => c2 k
      rw [hT]
      simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]
      linarith
    have h5 : avgDeg linesGraph * T ≤ 9 * T := mul_le_mul_of_nonneg_right (by rw [hD]; norm_num) h2
    have h6 : avgDeg linesGraph * T = avgDeg linesGraph * ∑ v, x v ^ 2 - avgDeg linesGraph *
        ((∑ i, x (.inl i)) ^ 2 / 27 + ∑ k, (∑ i, x (.inr (k, i))) ^ 2 / 9) := by
      rw [hT]; ring
    linarith

/-- The independence number is at most `6 + 4`. -/
theorem indepNum_lines : linesGraph.indepNum ≤ 10 := by
  obtain ⟨s, hs⟩ := linesGraph.exists_isNIndepSet_indepNum
  rw [← hs.card_eq, ← Finset.card_toLeft_add_card_toRight]
  have h1 : #s.toLeft ≤ 6 := card_disjoint_le fun v hv w hw hne => by
    rw [Finset.mem_toLeft] at hv hw
    have := hs.isIndepSet hv hw (fun h => hne (Sum.inl_injective h))
    exact Bool.eq_false_iff.2 fun h => this h
  have h2 : #s.toRight ≤ 4 := by
    have := Finset.card_le_card_of_injOn (s := s.toRight) (t := (univ : Finset (Fin 4))) Prod.fst (fun _ _ => mem_univ _)
      fun v hv w hw h => by
        by_contra hne
        rw [mem_coe, Finset.mem_toRight] at hv hw
        exact hs.isIndepSet hv hw (fun h => hne (Sum.inr_injective h)) ⟨h, fun h' => hne (Prod.ext h h')⟩
    simpa using this
  omega

/-- Even with `1.7` in place of `2` the conjectured inequality fails for a connected graph. -/
theorem seventeen_tenths_false : ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
    G.Connected ∧ lapEnergy G < 17 / 10 * ((Fintype.card V : ℝ) - G.indepNum) := by
  refine ⟨LVertex, inferInstance, inferInstance, linesGraph, inferInstance, linesGraph_connected, ?_⟩
  have h1 := lapEnergy_lines
  have h2 : (linesGraph.indepNum : ℝ) ≤ 10 := by exact_mod_cast indepNum_lines
  rw [card_lvertex]
  push_cast
  linarith

end LaplacianEnergy

#print axioms LaplacianEnergy.seventeen_tenths_false
