import GraphConjectures.Perm22.Insertion

/-!
# From permutations to arrangements

`count n` is the number of permutations `π` of `{0, …, n-1}` without an `i` such that `π (i + 2) = π i + 2`.  After sorting positions and
values by parity (Matsuo's bijection) it becomes the number of arrangements without successions whose first list has length `⌈n/2⌉`.
-/

namespace Perm22

theorem erase_of_mem_ins {a : ℕ} {l x : List ℕ} (h : x ∈ List.permutations'Aux a l) (ha : a ∉ l) : x.erase a = l := by
  obtain ⟨l₁, l₂, rfl, rfl⟩ := mem_ins_iff.1 h
  rw [List.erase_append_right _ fun h' => ha (List.mem_append_left _ h'), List.erase_cons_head]

theorem mem_arr_iff {n : ℕ} : ∀ {q : List ℕ × List ℕ}, q ∈ arr n ↔ (q.1 ++ q.2).Perm (List.range n) := by
  induction n with
  | zero =>
    intro q
    simp only [arr, List.mem_singleton, List.range_zero, List.perm_nil, List.append_eq_nil_iff]
    exact ⟨fun h => by rw [h]; simp, fun h => Prod.ext h.1 h.2⟩
  | succ n ih =>
    refine fun {q} => ⟨perm_of_mem_arr, fun h => ?_⟩
    have h1 : n ∈ q.1 ++ q.2 := h.mem_iff.2 (List.mem_range.2 (Nat.lt_succ_self n))
    have h2 : (List.range (n + 1)).Perm (n :: List.range n) := by
      rw [List.range_succ]; exact List.perm_append_singleton n _
    simp only [arr, List.mem_flatMap, List.mem_append, List.mem_map]
    obtain ⟨x, y⟩ := q
    rcases List.mem_append.1 h1 with h3 | h3
    · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem h3
      refine ⟨(l₁ ++ l₂, y), ih.2 ?_, .inl ⟨_, mem_ins_iff.2 ⟨l₁, l₂, rfl, rfl⟩, rfl⟩⟩
      refine List.Perm.cons_inv (a := n) (.trans ?_ (h.trans h2))
      simp only [List.append_assoc, List.cons_append]
      exact List.perm_middle.symm
    · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem h3
      refine ⟨(x, l₁ ++ l₂), ih.2 ?_, .inr ⟨_, mem_ins_iff.2 ⟨l₁, l₂, rfl, rfl⟩, rfl⟩⟩
      refine List.Perm.cons_inv (a := n) (.trans ?_ (h.trans h2))
      simp only [← List.append_assoc]
      exact List.perm_middle.symm

theorem nodup_arr (n : ℕ) : (arr n).Nodup := by
  induction n with
  | zero => simp [arr]
  | succ n ih =>
    have hn : ∀ q ∈ arr n, n ∉ q.1 ∧ n ∉ q.2 := fun q hq =>
      ⟨fun h => Nat.lt_irrefl _ (lt_of_mem_arr hq (List.mem_append_left _ h)),
        fun h => Nat.lt_irrefl _ (lt_of_mem_arr hq (List.mem_append_right _ h))⟩
    have hx : ∀ {l x : List ℕ}, x ∈ List.permutations'Aux n l → n ∈ x := fun h => (mem_ins h).mem_iff.2 List.mem_cons_self
    rw [arr, List.nodup_flatMap]
    constructor
    · intro q hq
      rw [List.nodup_append]
      refine ⟨(List.nodup_permutations'Aux_of_notMem _ _ (hn q hq).1).map fun x y h => (Prod.ext_iff.1 h).1,
        (List.nodup_permutations'Aux_of_notMem _ _ (hn q hq).2).map fun x y h => (Prod.ext_iff.1 h).2, ?_⟩
      rintro a ha b hb rfl
      obtain ⟨x, h1, rfl⟩ := List.mem_map.1 ha
      obtain ⟨y, h2, h3⟩ := List.mem_map.1 hb
      have h4 : q.1 = x := (Prod.ext_iff.1 h3).1
      exact (hn q hq).1 (h4 ▸ hx h1)
    · refine List.Pairwise.imp_of_mem ?_ ih
      intro q r hq hr hne
      rw [Function.onFun, List.disjoint_left]
      intro a ha hb
      refine hne ?_
      have key : ∀ q ∈ arr n, a ∈ (List.permutations'Aux n q.1).map (fun x => (x, q.2)) ++
          (List.permutations'Aux n q.2).map (fun y => (q.1, y)) → (a.1.erase n, a.2.erase n) = q := by
        intro q hq ha
        rcases List.mem_append.1 ha with h | h
        · obtain ⟨x, h1, rfl⟩ := List.mem_map.1 h
          exact Prod.ext (erase_of_mem_ins h1 (hn q hq).1) (List.erase_of_not_mem (hn q hq).2)
        · obtain ⟨y, h1, rfl⟩ := List.mem_map.1 h
          exact Prod.ext (List.erase_of_not_mem (hn q hq).1) (erase_of_mem_ins h1 (hn q hq).2)
      rw [← key q hq ha, ← key r hr hb]

/-- The predicate of the successions that are forbidden when the values are cut before `h`. -/
abbrev cut (h : ℕ) (v : ℕ) : Prop := v + 1 ≠ h

/-- The arrangements without forbidden successions whose first list has length `h`. -/
def good (n h : ℕ) : Finset (List ℕ × List ℕ) :=
  (arr n).toFinset.filter fun q => q.1.length = h ∧ Free (cut h) q.1 ∧ Free (cut h) q.2

/-- The corresponding condition on permutations. -/
def Good (n h : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ p q : Fin n, (q : ℕ) = p + 1 → (q : ℕ) ≠ h → ¬ ((σ q : ℕ) = σ p + 1 ∧ (σ p : ℕ) + 1 ≠ h)

instance (n h : ℕ) : DecidablePred (Good n h) := fun σ => by unfold Good; infer_instance

/-- The list of values of a permutation. -/
def word {n : ℕ} (σ : Equiv.Perm (Fin n)) : List ℕ := List.ofFn fun p => (σ p : ℕ)

theorem word_length {n : ℕ} (σ : Equiv.Perm (Fin n)) : (word σ).length = n := by simp [word]

theorem word_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) : (word σ).Perm (List.range n) := by
  have h : List.ofFn (fun p : Fin n => (p : ℕ)) = List.range n := by
    refine List.ext_getElem (by simp) fun i h1 h2 => by simp
  rw [← h]
  exact Equiv.Perm.ofFn_comp_perm σ fun p : Fin n => (p : ℕ)

theorem word_injective {n : ℕ} : Function.Injective (word (n := n)) := fun σ τ h => by
  have h1 := List.ofFn_injective h
  exact Equiv.ext fun p => Fin.ext (congrFun h1 p)

theorem free_iff {n h : ℕ} (hh : h ≤ n) (σ : Equiv.Perm (Fin n)) :
    Free (cut h) ((word σ).take h) ∧ Free (cut h) ((word σ).drop h) ↔ Good n h σ := by
  have hl := word_length σ
  have hg : ∀ (i : ℕ) (hi : i < n), (word σ)[i]'(by rw [hl]; exact hi) = σ ⟨i, hi⟩ := fun i hi => by simp [word]
  unfold Free Good
  rw [List.isChain_iff_getElem, List.isChain_iff_getElem]
  simp only [List.length_take, List.length_drop, hl, List.getElem_take, List.getElem_drop]
  constructor
  · rintro ⟨h1, h2⟩ ⟨p, hp⟩ ⟨q, hq⟩ hpq hqh
    simp only at hpq hqh
    subst hpq
    rcases lt_or_gt_of_ne hqh with h3 | h3
    · have := h1 p (by omega)
      rwa [hg p hp, hg (p + 1) hq] at this
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show h ≤ p by omega)
      have := h2 r (by omega)
      rwa [hg (h + r) hp, hg (h + (r + 1)) hq] at this
  · intro h1
    constructor
    · intro i hi
      have := h1 ⟨i, by omega⟩ ⟨i + 1, by omega⟩ rfl (by simp only; omega)
      rwa [← hg i (by omega), ← hg (i + 1) (by omega)] at this
    · intro i hi
      have := h1 ⟨h + i, by omega⟩ ⟨h + (i + 1), by omega⟩ (by simp only; omega) (by simp only; omega)
      rwa [← hg (h + i) (by omega), ← hg (h + (i + 1)) (by omega)] at this

theorem card_Good {n h : ℕ} (hh : h ≤ n) : (Finset.univ.filter (Good n h)).card = (good n h).card := by
  refine Finset.card_bij (fun σ _ => ((word σ).take h, (word σ).drop h)) ?_ ?_ ?_
  · intro σ hσ
    have h1 : ((word σ).take h).length = h := by rw [List.length_take, word_length]; omega
    simp only [good, Finset.mem_filter, List.mem_toFinset, mem_arr_iff, List.take_append_drop, word_perm, true_and, h1]
    exact (free_iff hh σ).2 (Finset.mem_filter.1 hσ).2
  · intro σ _ τ _ h
    have h1 := congrArg (fun q : List ℕ × List ℕ => q.1 ++ q.2) h
    simp only [List.take_append_drop] at h1
    exact word_injective h1
  · intro q hq
    simp only [good, Finset.mem_filter, List.mem_toFinset, mem_arr_iff] at hq
    obtain ⟨h1, h2, h3⟩ := hq
    set l := q.1 ++ q.2 with hl
    have hlen : l.length = n := by rw [h1.length_eq, List.length_range]
    have hnd : l.Nodup := h1.nodup_iff.2 List.nodup_range
    have hlt : ∀ (i : ℕ) (hi : i < l.length), l[i] < n := fun i hi => List.mem_range.1 (h1.mem_iff.1 (List.getElem_mem hi))
    let g : Fin n → Fin n := fun p => ⟨l[(p : ℕ)]'(by rw [hlen]; exact p.2), hlt _ _⟩
    have hg : Function.Injective g := fun p r h => by
      have := (List.Nodup.getElem_inj_iff hnd).1 (Fin.ext_iff.1 h)
      exact Fin.ext this
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective g (Finite.injective_iff_bijective.1 hg)
    have hw : word σ = l := by
      refine List.ext_getElem (by rw [word_length, hlen]) fun i hi hi' => ?_
      simp [word, σ, g]
    have h4 : (word σ).take h = q.1 ∧ (word σ).drop h = q.2 := by
      rw [hw, hl, ← h2]; simp
    refine ⟨σ, Finset.mem_filter.2 ⟨Finset.mem_univ _, (free_iff hh σ).1 ?_⟩, Prod.ext h4.1 h4.2⟩
    rw [h4.1, h4.2]; exact h3

/-- The number of permutations `π` of `{0, …, n-1}` without an `i` such that `π (i + 2) = π i + 2`. -/
def count (n : ℕ) : ℕ :=
  (Finset.univ.filter fun π : Equiv.Perm (Fin n) => ∀ i j : Fin n, (j : ℕ) = i + 2 → (π j : ℕ) ≠ π i + 2).card

/-- The bijection that puts the even numbers before the odd ones. -/
def parity (n : ℕ) : Fin n ≃ Fin n where
  toFun i := ⟨if (i : ℕ) % 2 = 0 then i / 2 else (n + 1) / 2 + i / 2, by have := i.2; split_ifs <;> omega⟩
  invFun p := ⟨if (p : ℕ) < (n + 1) / 2 then 2 * p else 2 * (p - (n + 1) / 2) + 1, by have := p.2; split_ifs <;> omega⟩
  left_inv i := by have := i.2; ext; simp only; split_ifs <;> omega
  right_inv p := by have := p.2; ext; simp only; split_ifs <;> omega

theorem parity_iff {n : ℕ} (i j : Fin n) :
    ((parity n j : ℕ) = parity n i + 1 ∧ (parity n i : ℕ) + 1 ≠ (n + 1) / 2) ↔ (j : ℕ) = i + 2 := by
  have h1 := i.2
  have h2 := j.2
  simp only [parity, Equiv.coe_fn_mk]
  split_ifs <;> omega

/-- Matsuo's bijection. -/
theorem count_eq (n : ℕ) : count n = (good n ((n + 1) / 2)).card := by
  rw [← card_Good (by omega), count]
  refine Finset.card_equiv (parity n).permCongr fun π => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Good]
  constructor
  · intro h p q hpq hq hσ
    obtain ⟨i, rfl⟩ := (parity n).surjective p
    obtain ⟨j, rfl⟩ := (parity n).surjective q
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply] at hσ
    exact h i j ((parity_iff i j).1 ⟨hpq, hpq ▸ hq⟩) ((parity_iff _ _).1 hσ)
  · intro h i j hij hπ
    have h1 := (parity_iff i j).2 hij
    have h2 := (parity_iff (π i) (π j)).2 hπ
    refine h (parity n i) (parity n j) h1.1 (h1.1 ▸ h1.2) ?_
    simpa only [Equiv.permCongr_apply, Equiv.symm_apply_apply] using h2

end Perm22
