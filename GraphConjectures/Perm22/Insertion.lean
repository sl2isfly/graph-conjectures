import GraphConjectures.Perm22.Functional

/-!
# Counting arrangements by inserting the largest value

An arrangement of the values `0, …, n-1` is a pair of lists that together contain every value once.  For a predicate `G` on the values,
a *succession* is a value `v` with `G v` that is immediately followed by `v + 1` in one of the lists.  We compute the generating
polynomial of the arrangements without successions by inserting the values in increasing order.
-/

open MvPolynomial

namespace Perm22

variable {R : Type*} [CommRing R] (G : ℕ → Prop) [DecidablePred G]

section weights

variable {S : Type*} [CommRing S] [Algebra R S] (u : S)

/-- The weight of a list that is preceded by the value `v`: a factor `u - 1` for every succession and `u` for every other element. -/
def chi : ℕ → List ℕ → S
  | _, [] => 1
  | v, w :: l => (if w = v + 1 ∧ G v then u - 1 else u) * chi w l

/-- The weight of a list. -/
def theta : List ℕ → S
  | [] => 1
  | v :: l => u * chi G u v l

variable {G u}

theorem chi_insert (d : Derivation R S S) (hd : d u = 1) (N : ℕ) : ∀ (l : List ℕ) (v : ℕ), (∀ w ∈ v :: l, w < N + 1) → (v :: l).Nodup →
    ((List.permutations'Aux (N + 1) l).map (chi G u v)).sum =
      u ^ 2 * d (chi G u v l) + u * chi G u v l - if N ∈ v :: l ∧ G N then chi G u v l else 0 := by
  intro l
  induction l with
  | nil =>
    intro v hv _
    simp only [List.permutations'Aux, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, chi, Derivation.map_one_eq_zero,
      List.mem_singleton]
    by_cases h : N = v
    · subst h
      by_cases hG : G N <;> simp [hG]
    · simp [h]
  | cons w l ih =>
    intro v hv hn
    have hw : w < N + 1 := hv w (by simp)
    have h1 := ih w (fun x hx => hv x (List.mem_cons_of_mem _ hx)) (List.nodup_cons.1 hn).2
    have h2 : ¬ (w = N + 1 + 1) := by omega
    have h3 : ((List.permutations'Aux (N + 1) l).map (chi G u v ∘ List.cons w)).sum =
        (if w = v + 1 ∧ G v then u - 1 else u) * ((List.permutations'Aux (N + 1) l).map (chi G u w)).sum := by
      rw [← List.sum_map_mul_left]; rfl
    simp only [List.permutations'Aux, List.map_cons, List.map_map, List.sum_cons, h3, h1]
    simp only [chi, h2, false_and, ite_false, Derivation.leibniz, smul_eq_mul]
    have h4 : d (if w = v + 1 ∧ G v then u - 1 else u) = 1 := by split_ifs <;> simp [hd]
    rw [h4]
    by_cases h : N = v
    · subst h
      have h5 : ¬ (w = N + 1) := by omega
      have h6 : N ∉ w :: l := (List.nodup_cons.1 hn).1
      by_cases hG : G N
      · simp only [h5, ite_false, h6, hG, and_true, List.mem_cons_self, ite_true]; ring
      · simp only [h5, ite_false, hG, and_false]; ring
    · have h5 : ¬ (N + 1 = v + 1) := by omega
      have h6 : (N ∈ v :: w :: l) ↔ N ∈ w :: l := by simp [h]
      simp only [h5, false_and, ite_false, h6]
      by_cases hG : N ∈ w :: l ∧ G N
      · simp only [hG, and_self, ite_true]; ring
      · simp only [hG, ite_false]; ring

theorem theta_insert (d : Derivation R S S) (hd : d u = 1) (N : ℕ) (l : List ℕ) (hl : ∀ w ∈ l, w < N + 1) (hn : l.Nodup) :
    ((List.permutations'Aux (N + 1) l).map (theta G u)).sum =
      u * d (u * theta G u l) - if N ∈ l ∧ G N then theta G u l else 0 := by
  cases l with
  | nil => simp [theta, chi, hd]
  | cons v l =>
    have h1 := chi_insert (G := G) d hd N l v hl hn
    have hv : v < N + 1 := hl v (by simp)
    have h2 : ¬ (v = N + 1 + 1) := by omega
    have h3 : ((List.permutations'Aux (N + 1) l).map (theta G u ∘ List.cons v)).sum =
        u * ((List.permutations'Aux (N + 1) l).map (chi G u v)).sum := by
      rw [← List.sum_map_mul_left]; rfl
    simp only [List.permutations'Aux, List.map_cons, List.map_map, List.sum_cons, h3, h1]
    simp only [theta, chi, h2, false_and, ite_false, Derivation.leibniz, smul_eq_mul, hd]
    by_cases hG : N ∈ v :: l ∧ G N
    · simp only [hG, and_self, ite_true]; ring
    · simp only [hG, ite_false]; ring

end weights

/-- The arrangements of `0, …, n-1`. -/
def arr : ℕ → List (List ℕ × List ℕ)
  | 0 => [([], [])]
  | n + 1 => (arr n).flatMap fun q =>
      (List.permutations'Aux n q.1).map (fun x => (x, q.2)) ++ (List.permutations'Aux n q.2).map fun y => (q.1, y)

theorem mem_ins_iff {a : ℕ} {l x : List ℕ} :
    x ∈ List.permutations'Aux a l ↔ ∃ l₁ l₂, l = l₁ ++ l₂ ∧ x = l₁ ++ a :: l₂ := by
  induction l generalizing x with
  | nil =>
    simp only [List.permutations'Aux, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨[], [], rfl, rfl⟩
    · rintro ⟨l₁, l₂, h, rfl⟩
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 h.symm
      rfl
  | cons y l ih =>
    simp only [List.permutations'Aux, List.mem_cons, List.mem_map]
    constructor
    · rintro (rfl | ⟨z, hz, rfl⟩)
      · exact ⟨[], y :: l, rfl, rfl⟩
      · obtain ⟨l₁, l₂, rfl, rfl⟩ := ih.1 hz
        exact ⟨y :: l₁, l₂, rfl, rfl⟩
    · rintro ⟨l₁, l₂, h, rfl⟩
      cases l₁ with
      | nil => left; rw [List.nil_append] at h ⊢; rw [← h]
      | cons z l₁ =>
        rw [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .inr ⟨l₁ ++ a :: l₂, ih.2 ⟨l₁, l₂, rfl, rfl⟩, rfl⟩

theorem mem_ins {a : ℕ} {l x : List ℕ} (h : x ∈ List.permutations'Aux a l) : x.Perm (a :: l) := by
  obtain ⟨l₁, l₂, rfl, rfl⟩ := mem_ins_iff.1 h
  exact List.perm_middle

theorem perm_of_mem_arr {n : ℕ} : ∀ {q : List ℕ × List ℕ}, q ∈ arr n → (q.1 ++ q.2).Perm (List.range n) := by
  induction n with
  | zero => intro q hq; simp only [arr, List.mem_singleton] at hq; subst hq; simp
  | succ n ih =>
    intro q hq
    simp only [arr, List.mem_flatMap, List.mem_append, List.mem_map] at hq
    obtain ⟨r, hr, ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩⟩ := hq
    · rw [List.range_succ]
      have h1 := (mem_ins hx).append_right r.2
      refine h1.trans ?_
      rw [List.cons_append]
      exact ((ih hr).cons n).trans (List.perm_append_singleton n _).symm
    · rw [List.range_succ]
      have h1 := (mem_ins hy).append_left r.1
      refine h1.trans ?_
      exact List.perm_middle.trans (((ih hr).cons n).trans (List.perm_append_singleton n _).symm)

theorem nodup_of_mem_arr {n : ℕ} {q : List ℕ × List ℕ} (hq : q ∈ arr n) : (q.1 ++ q.2).Nodup :=
  (perm_of_mem_arr hq).nodup_iff.2 List.nodup_range

theorem lt_of_mem_arr {n : ℕ} {q : List ℕ × List ℕ} (hq : q ∈ arr n) {v : ℕ} (hv : v ∈ q.1 ++ q.2) : v < n :=
  List.mem_range.1 ((perm_of_mem_arr hq).mem_iff.1 hv)

variable (t₁ t₂ : R)

/-- The weight of an arrangement. -/
noncomputable def om (q : List ℕ × List ℕ) : MvPolynomial (Fin 2) R :=
  C (t₁ ^ q.1.length * t₂ ^ q.2.length) * (theta G (X 0) q.1 * theta G (X 1) q.2)

/-- The sum of the weights of all arrangements in which the largest value lies in the first list. -/
noncomputable def omL (n : ℕ) : MvPolynomial (Fin 2) R := ((arr (n + 1)).map fun q => if n ∈ q.1 then om G t₁ t₂ q else 0).sum

/-- The sum of the weights of all arrangements in which the largest value lies in the second list. -/
noncomputable def omR (n : ℕ) : MvPolynomial (Fin 2) R := ((arr (n + 1)).map fun q => if n ∈ q.2 then om G t₁ t₂ q else 0).sum

variable {G t₁ t₂}

theorem sum_om (n : ℕ) : ((arr (n + 1)).map (om G t₁ t₂)).sum = omL G t₁ t₂ n + omR G t₁ t₂ n := by
  rw [omL, omR, ← List.sum_map_add]
  refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
  have h1 : n ∈ q.1 ++ q.2 := (perm_of_mem_arr hq).mem_iff.2 (List.mem_range.2 (Nat.lt_succ_self n))
  have h2 := nodup_of_mem_arr hq
  rw [List.nodup_append] at h2
  rcases List.mem_append.1 h1 with h | h
  · have h3 : n ∉ q.2 := fun h' => h2.2.2 n h n h' rfl
    simp [h, h3]
  · have h3 : n ∉ q.1 := fun h' => h2.2.2 n h' n h rfl
    simp [h, h3]

theorem pderiv_one_theta (l : List ℕ) : pderiv 1 (theta G (X 0 : MvPolynomial (Fin 2) R) l) = 0 := by
  have h1 : pderiv 1 (X 0 : MvPolynomial (Fin 2) R) = 0 := pderiv_X_of_ne (by decide)
  have h2 : ∀ (l : List ℕ) (v : ℕ), pderiv 1 (chi G (X 0 : MvPolynomial (Fin 2) R) v l) = 0 := by
    intro l
    induction l with
    | nil => intro v; simp [chi]
    | cons w l ih =>
      intro v
      rw [chi, Derivation.leibniz, ih, smul_zero, zero_add]
      split_ifs <;> simp [h1]
  cases l with
  | nil => simp [theta]
  | cons v l => rw [theta, Derivation.leibniz, h2, h1, smul_zero, smul_zero, add_zero]

theorem pderiv_zero_theta (l : List ℕ) : pderiv 0 (theta G (X 1 : MvPolynomial (Fin 2) R) l) = 0 := by
  have h1 : pderiv 0 (X 1 : MvPolynomial (Fin 2) R) = 0 := pderiv_X_of_ne (by decide)
  have h2 : ∀ (l : List ℕ) (v : ℕ), pderiv 0 (chi G (X 1 : MvPolynomial (Fin 2) R) v l) = 0 := by
    intro l
    induction l with
    | nil => intro v; simp [chi]
    | cons w l ih =>
      intro v
      rw [chi, Derivation.leibniz, ih, smul_zero, zero_add]
      split_ifs <;> simp [h1]
  cases l with
  | nil => simp [theta]
  | cons v l => rw [theta, Derivation.leibniz, h2, h1, smul_zero, smul_zero, add_zero]

theorem sum_om_insert_left (n : ℕ) {q : List ℕ × List ℕ} (hq : q ∈ arr (n + 1)) :
    ((List.permutations'Aux (n + 1) q.1).map fun x => om G t₁ t₂ (x, q.2)).sum =
      C t₁ * (X 0 * pderiv 0 (X 0 * om G t₁ t₂ q)) - if G n then C t₁ * (if n ∈ q.1 then om G t₁ t₂ q else 0) else 0 := by
  have h1 := theta_insert (G := G) (pderiv 0 : Derivation R (MvPolynomial (Fin 2) R) _) (u := X 0) (pderiv_X_self 0) n q.1
    (fun w hw => lt_of_mem_arr hq (List.mem_append_left _ hw)) (List.nodup_append.1 (nodup_of_mem_arr hq)).1
  have h2 : ((List.permutations'Aux (n + 1) q.1).map fun x => om G t₁ t₂ (x, q.2)).sum =
      C (t₁ ^ (q.1.length + 1) * t₂ ^ q.2.length) * theta G (X 1) q.2 *
        ((List.permutations'Aux (n + 1) q.1).map (theta G (X 0))).sum := by
    rw [← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
    rw [om, (mem_ins hx).length_eq, List.length_cons]; ring
  have h3 : pderiv 0 (X 0 * om G t₁ t₂ q) =
      C (t₁ ^ q.1.length * t₂ ^ q.2.length) * theta G (X 1) q.2 * pderiv 0 (X 0 * theta G (X 0) q.1) := by
    have : X 0 * om G t₁ t₂ q =
        C (t₁ ^ q.1.length * t₂ ^ q.2.length) * (theta G (X 1) q.2 * (X 0 * theta G (X 0) q.1)) := by rw [om]; ring
    rw [this, pderiv_C_mul, Derivation.leibniz _ (theta G (X 1) q.2), pderiv_zero_theta, smul_zero, add_zero, smul_eq_mul]
    ring
  rw [h2, h1, h3, om, pow_succ']
  by_cases hG : G n <;> by_cases hn : n ∈ q.1 <;> simp only [hG, hn, and_self, and_true, and_false, ite_true, ite_false, map_mul] <;> ring

theorem sum_om_insert_right (n : ℕ) {q : List ℕ × List ℕ} (hq : q ∈ arr (n + 1)) :
    ((List.permutations'Aux (n + 1) q.2).map fun y => om G t₁ t₂ (q.1, y)).sum =
      C t₂ * (X 1 * pderiv 1 (X 1 * om G t₁ t₂ q)) - if G n then C t₂ * (if n ∈ q.2 then om G t₁ t₂ q else 0) else 0 := by
  have h1 := theta_insert (G := G) (pderiv 1 : Derivation R (MvPolynomial (Fin 2) R) _) (u := X 1) (pderiv_X_self 1) n q.2
    (fun w hw => lt_of_mem_arr hq (List.mem_append_right _ hw)) (List.nodup_append.1 (nodup_of_mem_arr hq)).2.1
  have h2 : ((List.permutations'Aux (n + 1) q.2).map fun y => om G t₁ t₂ (q.1, y)).sum =
      C (t₁ ^ q.1.length * t₂ ^ (q.2.length + 1)) * theta G (X 0) q.1 *
        ((List.permutations'Aux (n + 1) q.2).map (theta G (X 1))).sum := by
    rw [← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
    rw [om, (mem_ins hx).length_eq, List.length_cons]; ring
  have h3 : pderiv 1 (X 1 * om G t₁ t₂ q) =
      C (t₁ ^ q.1.length * t₂ ^ q.2.length) * theta G (X 0) q.1 * pderiv 1 (X 1 * theta G (X 1) q.2) := by
    have : X 1 * om G t₁ t₂ q =
        C (t₁ ^ q.1.length * t₂ ^ q.2.length) * (theta G (X 0) q.1 * (X 1 * theta G (X 1) q.2)) := by rw [om]; ring
    rw [this, pderiv_C_mul, Derivation.leibniz _ (theta G (X 0) q.1), pderiv_one_theta, smul_zero, add_zero, smul_eq_mul]
    ring
  rw [h2, h1, h3, om, pow_succ']
  by_cases hG : G n <;> by_cases hn : n ∈ q.2 <;> simp only [hG, hn, and_self, and_true, and_false, ite_true, ite_false, map_mul] <;> ring

theorem sum_map_flatMap {α β M : Type*} [AddCommMonoid M] (l : List α) (g : α → List β) (h : β → M) :
    ((l.flatMap g).map h).sum = (l.map fun a => ((g a).map h).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

theorem sum_map_sub' {α M : Type*} [AddCommGroup M] (l : List α) (g h : α → M) :
    (l.map fun a => g a - h a).sum = (l.map g).sum - (l.map h).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; abel

theorem omL_succ (n : ℕ) : omL G t₁ t₂ (n + 1) =
    C t₁ * (X 0 * pderiv 0 (X 0 * (omL G t₁ t₂ n + omR G t₁ t₂ n))) - if G n then C t₁ * omL G t₁ t₂ n else 0 := by
  have h1 : omL G t₁ t₂ (n + 1) = ((arr (n + 1)).map fun q => C t₁ * (X 0 * pderiv 0 (X 0 * om G t₁ t₂ q)) -
      if G n then C t₁ * (if n ∈ q.1 then om G t₁ t₂ q else 0) else 0).sum := by
    rw [omL, arr, sum_map_flatMap]
    refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
    have h2 : n + 1 ∉ q.1 := fun h => Nat.lt_irrefl _ (lt_of_mem_arr hq (List.mem_append_left _ h))
    rw [← sum_om_insert_left n hq, List.map_append, List.sum_append, List.map_map, List.map_map]
    have h3 : ((List.permutations'Aux (n + 1) q.2).map
        ((fun q => if n + 1 ∈ q.1 then om G t₁ t₂ q else 0) ∘ fun y => (q.1, y))).sum = 0 := by
      refine List.sum_eq_zero fun z hz => ?_
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 hz
      simp [h2]
    rw [h3, add_zero]
    refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
    have h4 : n + 1 ∈ x := (mem_ins hx).mem_iff.2 List.mem_cons_self
    simp [h4]
  rw [h1, sum_map_sub', ← sum_om]
  congr 1
  · rw [List.sum_map_mul_left, List.sum_map_mul_left, ← List.sum_map_mul_left (arr (n + 1)) (om G t₁ t₂), map_list_sum, List.map_map]; rfl
  · split_ifs
    · rw [List.sum_map_mul_left, omL]
    · simp

theorem omR_succ (n : ℕ) : omR G t₁ t₂ (n + 1) =
    C t₂ * (X 1 * pderiv 1 (X 1 * (omL G t₁ t₂ n + omR G t₁ t₂ n))) - if G n then C t₂ * omR G t₁ t₂ n else 0 := by
  have h1 : omR G t₁ t₂ (n + 1) = ((arr (n + 1)).map fun q => C t₂ * (X 1 * pderiv 1 (X 1 * om G t₁ t₂ q)) -
      if G n then C t₂ * (if n ∈ q.2 then om G t₁ t₂ q else 0) else 0).sum := by
    rw [omR, arr, sum_map_flatMap]
    refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
    have h2 : n + 1 ∉ q.2 := fun h => Nat.lt_irrefl _ (lt_of_mem_arr hq (List.mem_append_right _ h))
    rw [← sum_om_insert_right n hq, List.map_append, List.sum_append, List.map_map, List.map_map]
    have h3 : ((List.permutations'Aux (n + 1) q.1).map
        ((fun q => if n + 1 ∈ q.2 then om G t₁ t₂ q else 0) ∘ fun x => (x, q.2))).sum = 0 := by
      refine List.sum_eq_zero fun z hz => ?_
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 hz
      simp [h2]
    rw [h3, zero_add]
    refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
    have h4 : n + 1 ∈ x := (mem_ins hx).mem_iff.2 List.mem_cons_self
    simp [h4]
  rw [h1, sum_map_sub', ← sum_om]
  congr 1
  · rw [List.sum_map_mul_left, List.sum_map_mul_left, ← List.sum_map_mul_left (arr (n + 1)) (om G t₁ t₂), map_list_sum, List.map_map]; rfl
  · split_ifs
    · rw [List.sum_map_mul_left, omR]
    · simp

/-- The linear map `u₀^i u₁^j ↦ i! j! u₀^i u₁^j`. -/
noncomputable def bor : MvPolynomial (Fin 2) R →ₗ[R] MvPolynomial (Fin 2) R :=
  (basisMonomials (Fin 2) R).constr R fun s => ((s 0).factorial * (s 1).factorial : R) • monomial s 1

theorem bor_X_pow (i j : ℕ) : bor (X 0 ^ i * X 1 ^ j : MvPolynomial (Fin 2) R) =
    ((i.factorial * j.factorial : ℕ) : R) • (X 0 ^ i * X 1 ^ j) := by
  have h : (X 0 ^ i * X 1 ^ j : MvPolynomial (Fin 2) R) = monomial (Finsupp.single 0 i + Finsupp.single 1 j) 1 := by
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
  have h1 : bor (monomial (Finsupp.single 0 i + Finsupp.single 1 j) 1 : MvPolynomial (Fin 2) R) =
      ((i.factorial * j.factorial : ℕ) : R) • monomial (Finsupp.single 0 i + Finsupp.single 1 j) 1 := by
    have h2 : (monomial (Finsupp.single 0 i + Finsupp.single 1 j) 1 : MvPolynomial (Fin 2) R) =
        (basisMonomials (Fin 2) R) (Finsupp.single 0 i + Finsupp.single 1 j) := by simp only [coe_basisMonomials]
    conv_lhs => rw [h2, bor, Module.Basis.constr_basis]
    simp
  rw [h, h1]

theorem bor_mul_X0 (q : MvPolynomial (Fin 2) R) : bor (X 0 * q) = X 0 * pderiv 0 (X 0 * bor q) := by
  have h : bor ∘ₗ LinearMap.mulLeft R (X 0 : MvPolynomial (Fin 2) R) = LinearMap.mulLeft R (X 0) ∘ₗ
      (pderiv 0 : Derivation R (MvPolynomial (Fin 2) R) _).toLinearMap ∘ₗ LinearMap.mulLeft R (X 0) ∘ₗ bor := by
    refine ext_pow fun i j => ?_
    have h1 : pderiv 0 (X 1 : MvPolynomial (Fin 2) R) = 0 := pderiv_X_of_ne (by decide)
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, Derivation.coeFn_coe, bor_X_pow]
    rw [← mul_assoc, ← pow_succ', bor_X_pow, mul_smul_comm, Derivation.map_smul, mul_smul_comm, ← mul_assoc, ← pow_succ', Derivation.leibniz,
      Derivation.leibniz_pow, Derivation.leibniz_pow, h1, pderiv_X_self, Nat.factorial_succ, Nat.add_sub_cancel]
    simp only [smul_eq_C_mul, map_natCast, nsmul_eq_mul, smul_eq_mul]
    push_cast; ring
  exact LinearMap.congr_fun h q

theorem bor_mul_X1 (q : MvPolynomial (Fin 2) R) : bor (X 1 * q) = X 1 * pderiv 1 (X 1 * bor q) := by
  have h : bor ∘ₗ LinearMap.mulLeft R (X 1 : MvPolynomial (Fin 2) R) = LinearMap.mulLeft R (X 1) ∘ₗ
      (pderiv 1 : Derivation R (MvPolynomial (Fin 2) R) _).toLinearMap ∘ₗ LinearMap.mulLeft R (X 1) ∘ₗ bor := by
    refine ext_pow fun i j => ?_
    have h1 : pderiv 1 (X 0 : MvPolynomial (Fin 2) R) = 0 := pderiv_X_of_ne (by decide)
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, Derivation.coeFn_coe, bor_X_pow]
    rw [mul_left_comm, ← pow_succ', bor_X_pow, mul_smul_comm, Derivation.map_smul, mul_smul_comm, mul_left_comm, ← pow_succ', Derivation.leibniz,
      Derivation.leibniz_pow, Derivation.leibniz_pow, h1, pderiv_X_self, Nat.factorial_succ, Nat.add_sub_cancel]
    simp only [smul_eq_C_mul, map_natCast, nsmul_eq_mul, smul_eq_mul]
    push_cast; ring
  exact LinearMap.congr_fun h q

/-- The substitution `u₀ = u₁ = 1`. -/
noncomputable def ev : MvPolynomial (Fin 2) R →ₐ[R] R := aeval fun _ => 1

theorem ev_bor (q : MvPolynomial (Fin 2) R) : ev (bor q) = L q := by
  have h : (ev (R := R)).toLinearMap ∘ₗ bor = L := by
    refine ext_pow fun i j => ?_
    simp only [LinearMap.comp_apply, bor_X_pow, AlgHom.toLinearMap_apply, map_smul, map_mul, map_pow, L_X_pow]
    simp [ev]
  exact LinearMap.congr_fun h q

variable (G t₁ t₂)

/-- The polynomials with `omL n = bor (W n).1` and `omR n = bor (W n).2`. -/
noncomputable def W : ℕ → MvPolynomial (Fin 2) R × MvPolynomial (Fin 2) R
  | 0 => (C t₁ * X 0, C t₂ * X 1)
  | n + 1 => (C t₁ * (X 0 * ((W n).1 + (W n).2)) - (if G n then C t₁ * (W n).1 else 0),
      C t₂ * (X 1 * ((W n).1 + (W n).2)) - if G n then C t₂ * (W n).2 else 0)

theorem bor_C_mul (a : R) (q : MvPolynomial (Fin 2) R) : bor (C a * q) = C a * bor q := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul]

theorem om_eq_bor (n : ℕ) : omL G t₁ t₂ n = bor (W G t₁ t₂ n).1 ∧ omR G t₁ t₂ n = bor (W G t₁ t₂ n).2 := by
  induction n with
  | zero =>
    have h0 : bor (X 0 : MvPolynomial (Fin 2) R) = X 0 := by have := bor_X_pow (R := R) 1 0; simpa using this
    have h1 : bor (X 1 : MvPolynomial (Fin 2) R) = X 1 := by have := bor_X_pow (R := R) 0 1; simpa using this
    simp only [W, bor_C_mul, h0, h1]
    constructor <;> simp [omL, omR, arr, om, theta, chi, List.permutations'Aux]
  | succ n ih =>
    rw [omL_succ, omR_succ, ih.1, ih.2]
    simp only [W, map_sub, bor_C_mul, bor_mul_X0, bor_mul_X1, map_add]
    constructor <;> congr 1 <;> split_ifs <;> simp [bor_C_mul]

/-- The generating function of all arrangements, at `u₀ = u₁ = 1`. -/
theorem sum_ev_om (n : ℕ) : ((arr (n + 1)).map fun q => ev (om G t₁ t₂ q)).sum = L ((W G t₁ t₂ n).1 + (W G t₁ t₂ n).2) := by
  have h : ((arr (n + 1)).map fun q => ev (om G t₁ t₂ q)).sum = ev ((arr (n + 1)).map (om G t₁ t₂)).sum := by
    rw [map_list_sum, List.map_map]; rfl
  rw [h, sum_om, (om_eq_bor G t₁ t₂ n).1, (om_eq_bor G t₁ t₂ n).2, ← map_add, ev_bor]

/-- No `v` with `G v` is immediately followed by `v + 1`. -/
def Free (l : List ℕ) : Prop := l.IsChain fun v w => ¬ (w = v + 1 ∧ G v)

instance : DecidablePred (Free G) := fun _ => by unfold Free; infer_instance

variable {G}

theorem ev_theta (i : Fin 2) (l : List ℕ) : ev (theta G (X i : MvPolynomial (Fin 2) R) l) = if Free G l then 1 else 0 := by
  have hX : ev (X i : MvPolynomial (Fin 2) R) = 1 := by simp [ev]
  have h : ∀ (l : List ℕ) (v : ℕ), ev (chi G (X i : MvPolynomial (Fin 2) R) v l) = if Free G (v :: l) then 1 else 0 := by
    intro l
    induction l with
    | nil => intro v; simp [chi, Free]
    | cons w l ih =>
      intro v
      rw [chi, map_mul, ih]
      have h1 : Free G (v :: w :: l) ↔ ¬ (w = v + 1 ∧ G v) ∧ Free G (w :: l) := by simp [Free]
      by_cases h2 : w = v + 1 ∧ G v
      · have h3 : ¬ Free G (v :: w :: l) := fun h => (h1.1 h).1 h2
        rw [ite_eq_left h2, ite_eq_right h3, map_sub, hX, map_one, sub_self, zero_mul]
      · simp only [h1, h2, ite_false, hX, one_mul, not_false_eq_true, true_and]
  cases l with
  | nil => simp [theta, Free]
  | cons v l => rw [theta, map_mul, hX, one_mul, h]

theorem ev_om (q : List ℕ × List ℕ) : ev (om G t₁ t₂ q) =
    if Free G q.1 ∧ Free G q.2 then t₁ ^ q.1.length * t₂ ^ q.2.length else 0 := by
  have hC : ∀ r : R, ev (C r : MvPolynomial (Fin 2) R) = r := fun r => by simp [ev]
  rw [om, map_mul ev, map_mul ev, hC, ev_theta, ev_theta]
  by_cases h1 : Free G q.1 <;> by_cases h2 : Free G q.2 <;> simp [h1, h2]

end Perm22
