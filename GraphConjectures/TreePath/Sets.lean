import GraphConjectures.TreePath.Order

/-! # Extremal sets in rooted trees -/

open Finset

namespace TreePath
namespace Rooted

variable {V : Type*} [DecidableEq V] (R : Rooted V)

theorem card_lt {u v : V} (h : v ∈ R.C u) (hne : v ≠ u) : (R.C v).card < (R.C u).card := by
  apply Finset.card_lt_card
  refine ⟨R.trans h, fun hs => hne ?_⟩
  exact (R.antisymm h (hs (R.self_mem u))).symm

/-- The lowest element of a chain that is closed upwards. -/
theorem exists_lowest {K : Finset V} (hne : K.Nonempty)
    (hch : ∀ v ∈ K, ∀ w ∈ K, v ∈ R.C w ∨ w ∈ R.C v) (hup : ∀ v ∈ K, R.C v ⊆ K) :
    ∃ y ∈ K, R.C y = K := by
  obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image K (fun v => (R.C v).card) hne
  refine ⟨y, hy, Finset.Subset.antisymm (hup y hy) fun w hw => ?_⟩
  rcases hch y hy w hw with h | h
  · by_cases hyw : y = w
    · subst hyw; exact R.self_mem _
    · exact absurd (R.card_lt h hyw) (not_lt.2 (hmax w hw))
  · exact h

/-- The child of the root above `u`. -/
theorem exists_child {u : V} (h : u ≠ R.c) :
    ∃ b ∈ R.C u, b ≠ R.c ∧ R.C b = {R.c, b} ∧ ∀ v ∈ R.C u, v ≠ R.c → b ∈ R.C v := by
  obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image ((R.C u).erase R.c) (fun v => (R.C v).card)
    ⟨u, Finset.mem_erase.2 ⟨h, R.self_mem u⟩⟩
  rw [Finset.mem_erase] at hb
  have key : ∀ v ∈ R.C u, v ≠ R.c → b ∈ R.C v := by
    intro v hv hvc
    rcases R.chain hb.2 hv with h1 | h1
    · exact h1
    · by_cases hbv : v = b
      · subst hbv; exact R.self_mem _
      · exact absurd (R.card_lt h1 hbv) (not_lt.2 (hmin v (Finset.mem_erase.2 ⟨hvc, hv⟩)))
  refine ⟨b, hb.2, hb.1, ?_, key⟩
  ext v
  rw [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hv
    by_cases hvc : v = R.c
    · exact Or.inl hvc
    · exact Or.inr (R.antisymm (key v (R.trans hb.2 hv) hvc) hv)
  · rintro (rfl | rfl)
    · exact R.root_mem _
    · exact R.self_mem _

/-- exchange of one element -/
theorem card_swap {S : Finset V} {a b : V} (ha : a ∈ S) (hb : b ∉ S) :
    (insert b (S.erase a)).card = S.card := by
  rw [Finset.card_insert_of_notMem fun h => hb (Finset.mem_of_mem_erase h),
    Finset.card_erase_add_one ha]

theorem sum_swap {S : Finset V} {a b : V} (g : V → ℤ) (ha : a ∈ S) (hb : b ∉ S) :
    ∑ v ∈ insert b (S.erase a), g v = ∑ v ∈ S, g v - g a + g b := by
  rw [Finset.sum_insert fun h => hb (Finset.mem_of_mem_erase h), ← Finset.add_sum_erase S g ha]
  ring

theorem exists_opt {U : Finset V} (hU : ∀ u ∈ U, R.C u ⊆ U) (g : V → ℤ)
    (hmono : ∀ u ∈ U, ∀ v ∈ R.C u, g v ≤ g u) {k : ℕ} {X Y : Finset V}
    (hX : X ⊆ U) (hY : Y ⊆ U) (hXY : Disjoint X Y) (hXk : X.card = k) (hYk : Y.card = k) :
    ∃ X₀ Y₀ : Finset V, X₀ ⊆ U ∧ Y₀ ⊆ U ∧ Disjoint X₀ Y₀ ∧ X₀.card = k ∧ Y₀.card = k ∧
      (∀ y ∈ Y₀, R.C y ⊆ Y₀) ∧ (∀ x ∈ X₀, ∀ v ∈ U, x ∈ R.C v → v ∈ X₀) ∧
      ∑ x ∈ X, g x - ∑ y ∈ Y, g y ≤ ∑ x ∈ X₀, g x - ∑ y ∈ Y₀, g y := by
  classical
  let P : Finset (Finset V × Finset V) :=
    ((U.powersetCard k) ×ˢ (U.powersetCard k)).filter fun p => Disjoint p.1 p.2
  have hP : ∀ p : Finset V × Finset V, p ∈ P ↔
      p.1 ⊆ U ∧ p.1.card = k ∧ p.2 ⊆ U ∧ p.2.card = k ∧ Disjoint p.1 p.2 := by
    intro p
    simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard]
    tauto
  let F : Finset V × Finset V → ℤ := fun p => ∑ x ∈ p.1, g x - ∑ y ∈ p.2, g y
  let H : Finset V × Finset V → ℤ := fun p =>
    ∑ x ∈ p.1, ((R.C x).card : ℤ) - ∑ y ∈ p.2, ((R.C y).card : ℤ)
  obtain ⟨⟨X₀, Y₀⟩, hp0, hmax⟩ := Finset.exists_max_image P (fun p => toLex (F p, H p))
    ⟨(X, Y), (hP _).2 ⟨hX, hXk, hY, hYk, hXY⟩⟩
  have hno : ∀ p ∈ P, F (X₀, Y₀) ≤ F p → H (X₀, Y₀) < H p → False := by
    intro p hp h1 h2
    have h3 := hmax p hp
    rw [Prod.Lex.le_iff] at h3
    simp only [ofLex_toLex] at h3
    rcases h3 with h3 | h3
    · exact absurd h1 (not_le.2 h3)
    · exact absurd h2 (not_lt.2 h3.2)
  have hF : F (X, Y) ≤ F (X₀, Y₀) := by
    have h3 := hmax (X, Y) ((hP _).2 ⟨hX, hXk, hY, hYk, hXY⟩)
    rw [Prod.Lex.le_iff] at h3
    simp only [ofLex_toLex] at h3
    rcases h3 with h3 | h3
    · exact h3.le
    · exact h3.1.le
  obtain ⟨hX0, hX0k, hY0, hY0k, hd⟩ := (hP _).1 hp0
  simp only at hX0 hX0k hY0 hY0k hd
  refine ⟨X₀, Y₀, hX0, hY0, hd, hX0k, hY0k, ?_, ?_, hF⟩
  · intro y hy v hv
    by_contra hvY
    have hyU := hY0 hy
    have hvU := hU y hyU hv
    have hne : v ≠ y := fun h => hvY (h ▸ hy)
    have h1 := hmono y hyU v hv
    have h2 : ((R.C v).card : ℤ) < (R.C y).card := by exact_mod_cast R.card_lt hv hne
    have hyX : y ∉ X₀ := fun h => Finset.disjoint_left.1 hd h hy
    by_cases hvX : v ∈ X₀
    · refine hno (insert y (X₀.erase v), insert v (Y₀.erase y)) ((hP _).2 ⟨?_, ?_, ?_, ?_, ?_⟩) ?_ ?_
      · exact Finset.insert_subset hyU ((Finset.erase_subset _ _).trans hX0)
      · rw [card_swap hvX hyX, hX0k]
      · exact Finset.insert_subset hvU ((Finset.erase_subset _ _).trans hY0)
      · rw [card_swap hy hvY, hY0k]
      · rw [Finset.disjoint_left]
        intro w hw1 hw2
        simp only [Finset.mem_insert, Finset.mem_erase] at hw1 hw2
        rcases hw1 with rfl | hw1
        · rcases hw2 with h | h
          · exact hne h.symm
          · exact h.1 rfl
        · rcases hw2 with h | h
          · exact hw1.1 h
          · exact Finset.disjoint_left.1 hd hw1.2 h.2
      · simp only [F]; rw [sum_swap g hvX hyX, sum_swap g hy hvY]; linarith
      · simp only [H]
        rw [sum_swap (fun v => ((R.C v).card : ℤ)) hvX hyX, sum_swap (fun v => ((R.C v).card : ℤ)) hy hvY]
        linarith
    · refine hno (X₀, insert v (Y₀.erase y)) ((hP _).2 ⟨hX0, hX0k, ?_, ?_, ?_⟩) ?_ ?_
      · exact Finset.insert_subset hvU ((Finset.erase_subset _ _).trans hY0)
      · rw [card_swap hy hvY, hY0k]
      · rw [Finset.disjoint_left]
        intro w hw1 hw2
        simp only [Finset.mem_insert, Finset.mem_erase] at hw2
        rcases hw2 with rfl | h
        · exact hvX hw1
        · exact Finset.disjoint_left.1 hd hw1 h.2
      · simp only [F]; rw [sum_swap g hy hvY]; linarith
      · simp only [H]
        rw [sum_swap (fun v => ((R.C v).card : ℤ)) hy hvY]
        linarith
  · intro x hx v hvU hxv
    by_contra hvX
    have hxU := hX0 hx
    have hne : x ≠ v := fun h => hvX (h ▸ hx)
    have h1 := hmono v hvU x hxv
    have h2 : ((R.C x).card : ℤ) < (R.C v).card := by exact_mod_cast R.card_lt hxv hne
    have hxY : x ∉ Y₀ := fun h => Finset.disjoint_left.1 hd hx h
    by_cases hvY : v ∈ Y₀
    · refine hno (insert v (X₀.erase x), insert x (Y₀.erase v)) ((hP _).2 ⟨?_, ?_, ?_, ?_, ?_⟩) ?_ ?_
      · exact Finset.insert_subset hvU ((Finset.erase_subset _ _).trans hX0)
      · rw [card_swap hx hvX, hX0k]
      · exact Finset.insert_subset hxU ((Finset.erase_subset _ _).trans hY0)
      · rw [card_swap hvY hxY, hY0k]
      · rw [Finset.disjoint_left]
        intro w hw1 hw2
        simp only [Finset.mem_insert, Finset.mem_erase] at hw1 hw2
        rcases hw1 with rfl | hw1
        · rcases hw2 with h | h
          · exact hne h.symm
          · exact h.1 rfl
        · rcases hw2 with h | h
          · exact hw1.1 h
          · exact Finset.disjoint_left.1 hd hw1.2 h.2
      · simp only [F]; rw [sum_swap g hx hvX, sum_swap g hvY hxY]; linarith
      · simp only [H]
        rw [sum_swap (fun v => ((R.C v).card : ℤ)) hx hvX, sum_swap (fun v => ((R.C v).card : ℤ)) hvY hxY]
        linarith
    · refine hno (insert v (X₀.erase x), Y₀) ((hP _).2 ⟨?_, ?_, hY0, hY0k, ?_⟩) ?_ ?_
      · exact Finset.insert_subset hvU ((Finset.erase_subset _ _).trans hX0)
      · rw [card_swap hx hvX, hX0k]
      · rw [Finset.disjoint_left]
        intro w hw1 hw2
        simp only [Finset.mem_insert, Finset.mem_erase] at hw1
        rcases hw1 with rfl | h
        · exact hvY hw2
        · exact Finset.disjoint_left.1 hd h.2 hw2
      · simp only [F]; rw [sum_swap g hx hvX]; linarith
      · simp only [H]
        rw [sum_swap (fun v => ((R.C v).card : ℤ)) hx hvX]
        linarith

end Rooted
end TreePath
