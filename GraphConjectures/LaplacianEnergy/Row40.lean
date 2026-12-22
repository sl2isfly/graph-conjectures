import GraphConjectures.LaplacianEnergy.Energy

/-!
# Row 40 of Table 1 of T. Cazenave, arXiv:2611.03879, is false

The conjecture says `LE ≥ 2(n - α)` for every connected graph, with the Laplacian energy `LE` and the independence number `α`.
For every `a ≥ 6` the following graph on `3a` vertices is a counterexample: take the complete bipartite graph `K_{a,a}`, add one edge
inside each of its two sides, take a complete graph `K_a`, and join the two pieces by one edge.
-/

open Finset SimpleGraph

namespace LaplacianEnergy

/-- The vertices: the two sides of `K_{a,a}` and the vertices of `K_a`, where `a = b + 6`. -/
abbrev Vertex (b : ℕ) := Fin (b + 6) ⊕ Fin (b + 6) ⊕ Fin (b + 6)

/-- The adjacency relation. -/
def Rel (b : ℕ) : Vertex b → Vertex b → Prop
  | .inl i, .inl j => i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0
  | .inr (.inl i), .inr (.inl j) => i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0
  | .inl _, .inr (.inl _) => True
  | .inr (.inl _), .inl _ => True
  | .inr (.inr i), .inr (.inr j) => i ≠ j
  | .inl i, .inr (.inr j) => i = 0 ∧ j = 0
  | .inr (.inr j), .inl i => i = 0 ∧ j = 0
  | .inr (.inl _), .inr (.inr _) => False
  | .inr (.inr _), .inr (.inl _) => False

instance (b : ℕ) : DecidableRel (Rel b)
  | .inl i, .inl j => inferInstanceAs (Decidable (i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0))
  | .inr (.inl i), .inr (.inl j) => inferInstanceAs (Decidable (i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0))
  | .inl _, .inr (.inl _) => inferInstanceAs (Decidable True)
  | .inr (.inl _), .inl _ => inferInstanceAs (Decidable True)
  | .inr (.inr i), .inr (.inr j) => inferInstanceAs (Decidable (i ≠ j))
  | .inl i, .inr (.inr j) => inferInstanceAs (Decidable (i = 0 ∧ j = 0))
  | .inr (.inr j), .inl i => inferInstanceAs (Decidable (i = 0 ∧ j = 0))
  | .inr (.inl _), .inr (.inr _) => inferInstanceAs (Decidable False)
  | .inr (.inr _), .inr (.inl _) => inferInstanceAs (Decidable False)

/-- `K_{a,a}` with one more edge inside each side, joined by one edge to `K_a`, for `a = b + 6`. -/
def graph (b : ℕ) : SimpleGraph (Vertex b) where
  Adj := Rel b
  symm := ⟨by
    rintro (i | i | i) (j | j | j) h <;> simp only [Rel] at h ⊢ <;> first | exact h | tauto⟩
  loopless := ⟨by
    rintro (i | i | i) h <;> simp only [Rel, ne_eq, not_true_eq_false] at h <;>
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at h2 <;> simp at h2⟩

instance (b : ℕ) : DecidableRel (graph b).Adj := inferInstanceAs (DecidableRel (Rel b))

variable (b : ℕ)

theorem card_vertex : Fintype.card (Vertex b) = 3 * (b + 6) := by
  simp only [Vertex, Fintype.card_sum, Fintype.card_fin]
  omega

theorem graph_connected : (graph b).Connected := by
  have h1 : ∀ i j, (graph b).Adj (.inl i) (.inr (.inl j)) := fun i j => trivial
  have h2 : (graph b).Adj (.inl 0) (.inr (.inr 0)) := ⟨rfl, rfl⟩
  have h3 : ∀ v, (graph b).Reachable (.inl 0) v := by
    rintro (i | i | i)
    · exact (h1 0 0).reachable.trans (h1 i 0).symm.reachable
    · exact (h1 0 i).reachable
    · by_cases hi : i = 0
      · rw [hi]; exact h2.reachable
      · exact h2.reachable.trans (Adj.reachable (show (graph b).Adj (.inr (.inr 0)) (.inr (.inr i)) from fun h => hi h.symm))
  exact { preconnected := fun v w => (h3 v).symm.trans (h3 w), nonempty := ⟨.inl 0⟩ }

/-- A sum over the ordered pairs of adjacent vertices. -/
theorem sum_adj (F : Vertex b → Vertex b → ℝ) : (∑ v, ∑ w, if (graph b).Adj v w then F v w else 0) =
    (F (.inl 0) (.inl 1) + F (.inl 1) (.inl 0)) + (F (.inr (.inl 0)) (.inr (.inl 1)) + F (.inr (.inl 1)) (.inr (.inl 0))) +
      (F (.inl 0) (.inr (.inr 0)) + F (.inr (.inr 0)) (.inl 0)) +
      ((∑ i, ∑ j, F (.inl i) (.inr (.inl j))) + ∑ i, ∑ j, F (.inr (.inl i)) (.inl j)) +
      ((∑ i, ∑ j, F (.inr (.inr i)) (.inr (.inr j))) - ∑ i, F (.inr (.inr i)) (.inr (.inr i))) := by
  have two : ∀ f : Fin (b + 6) → Fin (b + 6) → ℝ,
      (∑ i, ∑ j, if i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 then f i j else 0) = f 0 1 + f 1 0 := fun f => by
    have h : ∀ i j : Fin (b + 6), (if i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 then f i j else 0) =
        (if i = 0 then (if j = 1 then f i j else 0) else 0) + if i = 1 then (if j = 0 then f i j else 0) else 0 := by
      intro i j
      by_cases hi : i = 0
      · subst hi; simp
      · by_cases hi1 : i = 1 <;> simp [hi, hi1]
    simp only [h, Finset.sum_add_distrib]
    simp
  have one : ∀ f : Fin (b + 6) → Fin (b + 6) → ℝ, (∑ i, ∑ j, if i = 0 ∧ j = 0 then f i j else 0) = f 0 0 := fun f => by
    simp only [ite_and]
    simp
  have off : ∀ f : Fin (b + 6) → Fin (b + 6) → ℝ,
      (∑ i, ∑ j, if i ≠ j then f i j else 0) = (∑ i, ∑ j, f i j) - ∑ i, f i i := fun f => by
    have h : ∀ i j : Fin (b + 6), (if i ≠ j then f i j else 0) = f i j - if i = j then f i j else 0 := by
      intro i j; split_ifs <;> simp_all
    simp only [h, Finset.sum_sub_distrib]
    simp
  have a1 : ∀ i j, (graph b).Adj (.inl i) (.inl j) ↔ i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := fun _ _ => Iff.rfl
  have a2 : ∀ i j, (graph b).Adj (.inr (.inl i)) (.inr (.inl j)) ↔ i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := fun _ _ => Iff.rfl
  have a3 : ∀ i j, (graph b).Adj (.inl i) (.inr (.inl j)) ↔ True := fun _ _ => Iff.rfl
  have a4 : ∀ i j, (graph b).Adj (.inr (.inl i)) (.inl j) ↔ True := fun _ _ => Iff.rfl
  have a5 : ∀ i j, (graph b).Adj (.inr (.inr i)) (.inr (.inr j)) ↔ i ≠ j := fun _ _ => Iff.rfl
  have a6 : ∀ i j, (graph b).Adj (.inl i) (.inr (.inr j)) ↔ i = 0 ∧ j = 0 := fun _ _ => Iff.rfl
  have a7 : ∀ i j, (graph b).Adj (.inr (.inr i)) (.inl j) ↔ i = 0 ∧ j = 0 := fun _ _ => and_comm
  have a8 : ∀ i j, (graph b).Adj (.inr (.inl i)) (.inr (.inr j)) ↔ False := fun _ _ => Iff.rfl
  have a9 : ∀ i j, (graph b).Adj (.inr (.inr i)) (.inr (.inl j)) ↔ False := fun _ _ => Iff.rfl
  simp only [Fintype.sum_sum_type, a1, a2, a3, a4, a5, a6, a7, a8, a9, Finset.sum_add_distrib, ite_true, ite_false]
  rw [two (fun i j => F (.inl i) (.inl j)), two (fun i j => F (.inr (.inl i)) (.inr (.inl j))),
    one (fun i j => F (.inl i) (.inr (.inr j))), one (fun i j => F (.inr (.inr i)) (.inl j)),
    off (fun i j => F (.inr (.inr i)) (.inr (.inr j)))]
  simp only [Finset.sum_const_zero]
  ring

/-- Twice the number of edges is `3a² - a + 6`. -/
theorem two_mul_card_edges : 2 * (#(graph b).edgeFinset : ℝ) = 3 * (b + 6) ^ 2 - (b + 6) + 6 := by
  have h1 : 2 * (#(graph b).edgeFinset : ℝ) = ∑ v, ∑ w, if (graph b).Adj v w then (1 : ℝ) else 0 := by
    have := (graph b).sum_degrees_eq_twice_card_edges
    have h2 : (2 * #(graph b).edgeFinset : ℝ) = ∑ v, ((graph b).degree v : ℝ) := by exact_mod_cast this.symm
    rw [h2]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← card_neighborFinset_eq_degree, Finset.sum_boole]
    congr 2
    ext w; simp
  rw [h1, sum_adj b fun _ _ => 1]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem avgDeg_eq : avgDeg (graph b) = (3 * (b + 6) ^ 2 - (b + 6) + 6) / (3 * (b + 6)) := by
  rw [avgDeg, two_mul_card_edges, card_vertex]
  push_cast
  ring

theorem avgDeg_pos : 0 < avgDeg (graph b) := by
  rw [avgDeg_eq]
  have : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  apply div_pos <;> nlinarith

theorem avgDeg_le : avgDeg (graph b) ≤ b + 6 := by
  rw [avgDeg_eq]
  have : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- The Laplacian form of the graph is at least `a` times the squared distance to the space spanned by the indicator vectors of the two
pieces, plus the contribution of the connecting edge. -/
theorem le_lapForm (x : Vertex b → ℝ) :
    (b + 6 : ℝ) * ((∑ v, x v ^ 2) - ((∑ i, x (.inl i) + ∑ i, x (.inr (.inl i))) ^ 2 / (2 * (b + 6)) +
      (∑ i, x (.inr (.inr i))) ^ 2 / (b + 6))) + (x (.inl 0) - x (.inr (.inr 0))) ^ 2 ≤ lapForm (graph b) x := by
  have hb : (0 : ℝ) < b + 6 := by positivity
  have h1 : ∀ f g : Fin (b + 6) → ℝ, ∑ i, ∑ j, (f i - g j) ^ 2 =
      (b + 6) * ∑ i, f i ^ 2 + (b + 6) * ∑ i, g i ^ 2 - 2 * (∑ i, f i) * ∑ i, g i := fun f g => by
    have h2 : ∀ i j, (f i - g j) ^ 2 = f i ^ 2 + g j ^ 2 - 2 * f i * g j := fun i j => by ring
    simp only [h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    push_cast
    ring
  rw [lapForm, sum_adj b fun v w => (x v - x w) ^ 2, h1 (fun i => x (.inl i)) fun j => x (.inr (.inl j)),
    h1 (fun i => x (.inr (.inl i))) fun j => x (.inl j), h1 (fun i => x (.inr (.inr i))) fun j => x (.inr (.inr j))]
  simp only [Fintype.sum_sum_type, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
  have h3 : ∀ p q r s t : ℝ, (b + 6 : ℝ) * ((p + (q + r)) - (s ^ 2 / (2 * (b + 6)) + t ^ 2 / (b + 6))) =
      (b + 6) * (p + q + r) - s ^ 2 / 2 - t ^ 2 := fun p q r s t => by field_simp; ring
  rw [h3]
  nlinarith [sq_nonneg (∑ i, x (.inl i) - ∑ i, x (.inr (.inl i))), sq_nonneg (x (.inl 0) - x (.inl 1)),
    sq_nonneg (x (.inr (.inl 0)) - x (.inr (.inl 1)))]

/-- The indicator vectors of the two pieces. -/
def ind (b : ℕ) : Bool → Vertex b → ℝ
  | false, .inl _ => 1
  | false, .inr (.inl _) => 1
  | false, .inr (.inr _) => 0
  | true, .inl _ => 0
  | true, .inr (.inl _) => 0
  | true, .inr (.inr _) => 1

theorem sum_ind_mul (x : Vertex b → ℝ) :
    ∑ j, (∑ v, ind b j v * x v) ^ 2 / ∑ v, ind b j v ^ 2 =
      (∑ i, x (.inl i) + ∑ i, x (.inr (.inl i))) ^ 2 / (2 * (b + 6)) + (∑ i, x (.inr (.inr i))) ^ 2 / (b + 6) := by
  simp only [Fintype.sum_bool, Fintype.sum_sum_type, ind, one_mul, zero_mul, Finset.sum_const_zero, zero_add, add_zero, one_pow,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  push_cast
  ring

theorem sum_ind_pos (j : Bool) : 0 < ∑ v, ind b j v ^ 2 := by
  have : (0 : ℝ) < b + 6 := by positivity
  cases j <;> simp only [Fintype.sum_sum_type, ind, Finset.sum_const_zero, zero_add, add_zero, one_pow,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] <;> push_cast <;> linarith

/-- The Laplacian energy of the graph is smaller than `4a`. -/
theorem lapEnergy_lt_four_mul : lapEnergy (graph b) < 4 * (b + 6) := by
  have : Nonempty (Vertex b) := ⟨.inl 0⟩
  have hD := avgDeg_le b
  have h := lapEnergy_lt (graph b) (ind b) (sum_ind_pos b) (.inl 0) (.inr (.inr 0)) (fun x => ?_) false (by simp [ind]) (avgDeg_pos b)
  · rw [Fintype.card_bool] at h
    push_cast at h
    linarith
  · have h1 := le_lapForm b x
    rw [sum_ind_mul]
    set T := (∑ v, x v ^ 2) - ((∑ i, x (.inl i) + ∑ i, x (.inr (.inl i))) ^ 2 / (2 * (b + 6)) +
      (∑ i, x (.inr (.inr i))) ^ 2 / (b + 6)) with hT
    have hb : (0 : ℝ) < b + 6 := by positivity
    have h2 : 0 ≤ T := by
      have cs : ∀ f : Fin (b + 6) → ℝ, (∑ i, f i) ^ 2 ≤ (b + 6) * ∑ i, f i ^ 2 := fun f => by
        have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin (b + 6)))) (f := f)
        simpa using this
      have c1 := cs fun i => x (.inl i)
      have c2 := cs fun i => x (.inr (.inl i))
      have c3 := cs fun i => x (.inr (.inr i))
      have h3 : (∑ i, x (.inl i) + ∑ i, x (.inr (.inl i))) ^ 2 / (2 * (b + 6)) ≤
          ∑ i, x (.inl i) ^ 2 + ∑ i, x (.inr (.inl i)) ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg (∑ i, x (.inl i) - ∑ i, x (.inr (.inl i)))]
      have h4 : (∑ i, x (.inr (.inr i))) ^ 2 / (b + 6) ≤ ∑ i, x (.inr (.inr i)) ^ 2 := by
        rw [div_le_iff₀ hb]
        linarith
      rw [hT]
      simp only [Fintype.sum_sum_type]
      linarith
    have h5 : avgDeg (graph b) * T ≤ (b + 6) * T := mul_le_mul_of_nonneg_right hD h2
    have h6 : avgDeg (graph b) * T = avgDeg (graph b) * ∑ v, x v ^ 2 - avgDeg (graph b) *
        ((∑ i, x (.inl i) + ∑ i, x (.inr (.inl i))) ^ 2 / (2 * (b + 6)) + (∑ i, x (.inr (.inr i))) ^ 2 / (b + 6)) := by
      rw [hT]; ring
    linarith

/-- A partition of the vertices into `a` cliques. -/
def part (b : ℕ) : Vertex b → Fin (b + 6)
  | .inl i => if i = 0 then 1 else i
  | .inr (.inl i) => if i = 0 then 1 else i
  | .inr (.inr _) => 0

theorem adj_of_part_eq {v w : Vertex b} (h : part b v = part b w) (hne : v ≠ w) : (graph b).Adj v w := by
  have h1 : ∀ i j : Fin (b + 6), i ≠ j → (if i = 0 then 1 else i) = (if j = 0 then 1 else j) →
      i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by
    intro i j hij h
    split_ifs at h with h1 h2 h2
    · exact absurd (h1.trans h2.symm) hij
    · exact .inl ⟨h1, h.symm⟩
    · exact .inr ⟨h, h2⟩
    · exact absurd h hij
  have h2 : ∀ i : Fin (b + 6), (if i = 0 then 1 else i) ≠ 0 := by
    intro i
    split_ifs with h
    · simp
    · exact h
  rcases v with i | i | i <;> rcases w with j | j | j <;> simp only [part] at h
  · exact h1 i j (fun e => hne (by rw [e])) h
  · trivial
  · exact absurd h (h2 i)
  · trivial
  · exact h1 i j (fun e => hne (by rw [e])) h
  · exact absurd h (h2 i)
  · exact absurd h.symm (h2 j)
  · exact absurd h.symm (h2 j)
  · exact fun e => hne (by rw [e])

/-- The independence number of the graph is `a`. -/
theorem indepNum_graph : (graph b).indepNum = b + 6 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs⟩ := (graph b).exists_isNIndepSet_indepNum
    rw [← hs.card_eq]
    have := Finset.card_le_card_of_injOn (s := s) (t := (univ : Finset (Fin (b + 6)))) (part b) (fun _ _ => mem_univ _)
      fun v hv w hw h => by
        by_contra hne
        exact hs.isIndepSet hv hw hne (adj_of_part_eq b h hne)
    simpa using this
  · let t : Finset (Vertex b) := insert (.inr (.inr 1)) ((univ.erase 0).map ⟨Sum.inl, Sum.inl_injective⟩)
    have ht : #t = b + 6 := by
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ,
        Fintype.card_fin]
      omega
    rw [← ht]
    refine IsIndepSet.card_le_indepNum ?_
    intro v hv w hw hne hadj
    simp only [t, coe_insert, coe_map, Function.Embedding.coeFn_mk, coe_erase, coe_univ, Set.mem_insert_iff, Set.mem_image,
      Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_singleton_iff] at hv hw
    rcases hv with rfl | ⟨i, hi, rfl⟩ <;> rcases hw with rfl | ⟨j, hj, rfl⟩
    · exact hne rfl
    · exact hj hadj.1
    · exact hi hadj.1
    · rcases hadj with ⟨h1, _⟩ | ⟨_, h1⟩
      · exact hi h1
      · exact hj h1

/-- For every `a = b + 6 ≥ 6` the graph is connected, has `3a` vertices and independence number `a`, and violates `LE ≥ 2(n - α)`. -/
theorem row40_false : (graph b).Connected ∧ Fintype.card (Vertex b) = 3 * (b + 6) ∧ (graph b).indepNum = b + 6 ∧
    lapEnergy (graph b) < 2 * ((Fintype.card (Vertex b) : ℝ) - (graph b).indepNum) := by
  refine ⟨graph_connected b, card_vertex b, indepNum_graph b, ?_⟩
  have := lapEnergy_lt_four_mul b
  rw [card_vertex, indepNum_graph]
  push_cast
  linarith

/-- The conjecture is false. -/
theorem conjecture_false : ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected →
    2 * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G := fun h =>
  absurd (h (Vertex 0) (graph 0) (graph_connected 0)) (not_le.2 (row40_false 0).2.2.2)

end LaplacianEnergy

#print axioms LaplacianEnergy.row40_false
#print axioms LaplacianEnergy.conjecture_false
