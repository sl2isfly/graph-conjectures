import GraphConjectures.LaplacianEnergy.Energy

/-!
# A larger violation from the 27 lines

Take the graph of the 27 lines on a smooth cubic surface (two lines are adjacent when they meet), four complete graphs `K₉`, and one
edge from a fixed line to each of the four complete graphs.  This connected graph on 63 vertices has independence number at most 10 and
Laplacian energy below 90, so even `LE ≥ 1.7 (n - α)` fails for connected graphs.
-/

open Finset SimpleGraph

namespace LaplacianEnergy

/-- Row `i` lists the lines that meet line `i`, as a bit mask.  The lines are `a₁, …, a₆`, `b₁, …, b₆` and the fifteen `cᵢⱼ`. -/
def rows : List ℕ := [4505472, 9002816, 17985216, 35884480, 71044032, 130025408, 4501566, 8998973, 17981499, 35881015, 71041071,
  130023455, 120717507, 111739205, 107250054, 93864521, 89399946, 80483084, 58934353, 54699154, 46241044, 29390360, 3885153,
  3582114, 2988324, 1866280, 261168]

/-- The lines `i` and `j` meet. -/
def meet (i j : Fin 27) : Bool := (rows.getD i 0).testBit j

theorem meet_symm : ∀ i j, meet i j = meet j i := by decide +kernel

theorem meet_self : ∀ i, meet i i = false := by decide +kernel

theorem meet_deg : ∀ i, ∑ j, (if meet i j then (1 : ℤ) else 0) = 10 := by decide +kernel

theorem meet_reach : ∀ j, j = 0 ∨ ∃ k, (k = 0 ∨ meet 0 k = true) ∧ meet k j = true := by decide +kernel

/-- The matrix `3I - 3A + J`, where `A` is the adjacency matrix of the 27 lines. -/
def gram (i j : Fin 27) : ℤ := (if i = j then 3 else 0) - 3 * (if meet i j then 1 else 0) + 1

theorem gram_sq : ∀ i j, ∑ k, gram k i * gram k j = 18 * gram i j := by decide +kernel

/-- The largest number of pairwise disjoint lines in a list (`n` bounds the length of the list). -/
def maxDisjoint : ℕ → List (Fin 27) → ℕ
  | 0, _ => 0
  | _ + 1, [] => 0
  | n + 1, v :: l => max (maxDisjoint n l) (1 + maxDisjoint n (l.filter fun w => !meet v w))

theorem maxDisjoint_eq : maxDisjoint 27 (List.finRange 27) = 6 := by decide +kernel

theorem card_le_maxDisjoint (n : ℕ) : ∀ (l : List (Fin 27)) (s : Finset (Fin 27)), l.length ≤ n → (∀ v ∈ s, v ∈ l) →
    (∀ v ∈ s, ∀ w ∈ s, v ≠ w → meet v w = false) → #s ≤ maxDisjoint n l := by
  induction n with
  | zero =>
    intro l s hl hs _
    have : l = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    subst this
    have : s = ∅ := Finset.eq_empty_of_forall_notMem fun v hv => by simpa using hs v hv
    simp [this]
  | succ n ih =>
    intro l s hl hs hd
    match l with
    | [] =>
      have : s = ∅ := Finset.eq_empty_of_forall_notMem fun v hv => by simpa using hs v hv
      simp [this]
    | v :: l =>
      have hl' : l.length ≤ n := by simpa using hl
      rw [maxDisjoint]
      by_cases hv : v ∈ s
      · refine le_max_of_le_right ?_
        have := ih (l.filter fun w => !meet v w) (s.erase v) ((List.length_filter_le _ _).trans hl') (fun w hw => ?_)
          fun w hw z hz => hd w (Finset.mem_of_mem_erase hw) z (Finset.mem_of_mem_erase hz)
        · rw [← Finset.card_erase_add_one hv]; omega
        · obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hw
          rw [List.mem_filter]
          refine ⟨(List.mem_cons.1 (hs w h2)).resolve_left h1, ?_⟩
          simp [hd v hv w h2 h1.symm]
      · refine le_max_of_le_left (ih l s hl' (fun w hw => ?_) hd)
        exact (List.mem_cons.1 (hs w hw)).resolve_left fun h => hv (h ▸ hw)

/-- Seven lines are never pairwise disjoint. -/
theorem card_disjoint_le {s : Finset (Fin 27)} (h : ∀ v ∈ s, ∀ w ∈ s, v ≠ w → meet v w = false) : #s ≤ 6 := by
  rw [← maxDisjoint_eq]
  exact card_le_maxDisjoint 27 _ s (by simp) (fun v _ => List.mem_finRange v) h

/-- The Laplacian form of the 27 lines is at least `9` times the squared distance to the constant vectors. -/
theorem lines_form (x : Fin 27 → ℝ) :
    9 * ∑ i, x i ^ 2 - (∑ i, x i) ^ 2 / 3 ≤ (∑ i, ∑ j, if meet i j then (x i - x j) ^ 2 else 0) / 2 := by
  set a : Fin 27 → Fin 27 → ℝ := fun i j => if meet i j then 1 else 0 with ha
  have a1 : ∀ i, ∑ j, a i j = 10 := fun i => by
    have := congrArg (Int.cast (R := ℝ)) (meet_deg i)
    push_cast at this
    simpa [ha] using this
  have a2 : ∀ i j, a i j = a j i := fun i j => by simp only [ha, meet_symm i j]
  have h1 : (∑ i, ∑ j, if meet i j then (x i - x j) ^ 2 else 0) = 20 * ∑ i, x i ^ 2 - 2 * ∑ i, ∑ j, a i j * (x i * x j) := by
    have e1 : ∀ i j, (if meet i j then (x i - x j) ^ 2 else 0) = a i j * x i ^ 2 + a j i * x j ^ 2 - 2 * (a i j * (x i * x j)) :=
      fun i j => by
        rw [a2 j i]; simp only [ha]; split_ifs <;> ring
    have e2 : ∑ i, ∑ j, a i j * x i ^ 2 = 10 * ∑ i, x i ^ 2 := by
      simp only [← Finset.sum_mul, a1, Finset.mul_sum]
    have e3 : ∑ i, ∑ j, a j i * x j ^ 2 = 10 * ∑ i, x i ^ 2 := by rw [Finset.sum_comm, e2]
    simp only [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib, e2, e3, ← Finset.mul_sum]
    ring
  have h2 : ∑ k, (∑ i, (gram k i : ℝ) * x i) ^ 2 = 18 * (3 * ∑ i, x i ^ 2 - 3 * ∑ i, ∑ j, a i j * (x i * x j) + (∑ i, x i) ^ 2) := by
    have e1 : ∀ i j, ∑ k, (gram k i : ℝ) * gram k j = 18 * gram i j := fun i j => by exact_mod_cast gram_sq i j
    have e2 : ∀ k, (∑ i, (gram k i : ℝ) * x i) ^ 2 = ∑ i, ∑ j, (gram k i : ℝ) * gram k j * (x i * x j) := fun k => by
      rw [pow_two, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have e3 : ∑ k, ∑ i, ∑ j, (gram k i : ℝ) * gram k j * (x i * x j) = ∑ i, ∑ j, 18 * (gram i j : ℝ) * (x i * x j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, e1]
    have e4 : ∀ i j, 18 * (gram i j : ℝ) * (x i * x j) =
        18 * (3 * (if i = j then x i * x j else 0) - 3 * (a i j * (x i * x j)) + x i * x j) := fun i j => by
      simp only [gram, ha]; push_cast; split_ifs <;> ring
    have e5 : (∑ i, x i) ^ 2 = ∑ i, ∑ j, x i * x j := by rw [pow_two, Finset.sum_mul_sum]
    rw [e5]
    simp only [e2, e3, e4, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq, mem_univ, ite_true,
      pow_two]
  have h3 : 0 ≤ ∑ k, (∑ i, (gram k i : ℝ) * x i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [h1]
  linarith

end LaplacianEnergy
