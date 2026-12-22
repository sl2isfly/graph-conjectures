import GraphConjectures.TreePath.Sets

/-! # The case in which all chosen vertices lie in one branch at the root -/

open Finset

namespace TreePath

/-- `∑_{i=1}^{S} min(i,a) (N - 2 i)` -/
def brA (N : ℤ) (S a : ℕ) : ℤ := ∑ i ∈ Finset.range S, min ((i : ℤ) + 1) a * (N - 2 * (i + 1))

theorem brA_zero (N : ℤ) (S : ℕ) : brA N S 0 = 0 := by
  unfold brA
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Nat.cast_zero, min_eq_right (by positivity), zero_mul]

theorem sum_linear (N : ℤ) (S : ℕ) :
    ∑ i ∈ Finset.range S, (N - 2 * ((i : ℤ) + 1)) = N * S - S ^ 2 - S := by
  induction S with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem brA_succ (N : ℤ) (S a : ℕ) :
    brA N (S + 1) (a + 1) = brA (N - 2) S a + (N * (S + 1 : ℕ) - ((S + 1 : ℕ) : ℤ) ^ 2 - (S + 1 : ℕ)) := by
  rw [← sum_linear]
  unfold brA
  have h1 : ∀ i ∈ Finset.range (S + 1), min ((i : ℤ) + 1) ((a + 1 : ℕ) : ℤ) * (N - 2 * ((i : ℤ) + 1)) =
      min (i : ℤ) a * (N - 2 * ((i : ℤ) + 1)) + (N - 2 * ((i : ℤ) + 1)) := by
    intro i _
    have : min ((i : ℤ) + 1) ((a + 1 : ℕ) : ℤ) = min (i : ℤ) a + 1 := by
      push_cast; exact min_add_add_right _ _ _
    rw [this]; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, Nat.cast_nonneg, min_eq_left, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast; ring

namespace Rooted

variable {V : Type*} [DecidableEq V] (R : Rooted V)

theorem s_mono {A B : Finset V} (h : A ⊆ B) (v : V) : R.s A v ≤ R.s B v := by
  unfold s
  exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ h)

theorem s_erase {B : Finset V} {l : V} (hl : l ∈ B) (v : V) :
    R.s B v = R.s (B.erase l) v + if v ∈ R.C l then 1 else 0 := by
  rw [s_eq_sum, s_eq_sum, ← Finset.add_sum_erase _ _ hl]; ring

theorem branch : ∀ (a : ℕ) (B X : Finset V) (N : ℤ), X.card = a → X ⊆ B →
    (∀ x ∈ X, ∀ v ∈ B, x ∈ R.C v → v ∈ X) → (X.Nonempty → ∃ b ∈ B, ∀ v ∈ B, b ∈ R.C v) →
    2 * (B.card : ℤ) ≤ N →
    ∑ x ∈ X, ∑ v ∈ R.C x ∩ B, (N - 2 * R.s B v) ≤ brA N B.card a := by
  intro a
  induction a with
  | zero =>
    intro B X N hX _ _ _ _
    rw [Finset.card_eq_zero] at hX
    rw [hX, brA_zero]; simp
  | succ a ih =>
    intro B X N hX hXB hcl htop hN
    have hne : X.Nonempty := by rw [← Finset.card_pos]; omega
    obtain ⟨b, hbB, hb⟩ := htop hne
    obtain ⟨l, hl, hmax⟩ := Finset.exists_max_image X (fun v => (R.C v).card) hne
    have hlB := hXB hl
    -- `l` is a leaf
    have hleaf : ∀ v ∈ B, l ∈ R.C v → v = l := by
      intro v hv hlv
      by_contra hvl
      have h1 := hcl l hl v hv hlv
      exact absurd (R.card_lt hlv (Ne.symm hvl)) (not_lt.2 (hmax v h1))
    set K : Finset V := R.C l ∩ B with hK
    set D : Finset V := B \ R.C l with hD
    set X' : Finset V := X.erase l with hX'
    set B' : Finset V := B.erase l with hB'
    have hBcard : B'.card + 1 = B.card := Finset.card_erase_add_one hlB
    have hKD : (K.card : ℤ) + D.card = B.card := by
      have h1 := Finset.card_sdiff_add_card_inter B (R.C l)
      rw [hK, hD, Finset.inter_comm]
      exact_mod_cast (by omega : (B ∩ R.C l).card + (B \ R.C l).card = B.card)
    -- the sum over the other vertices
    have h1 : ∀ x ∈ X', ∑ v ∈ R.C x ∩ B, (N - 2 * R.s B v) =
        ∑ v ∈ R.C x ∩ B', ((N - 2) - 2 * R.s B' v) + 2 * ((D ∩ R.C x).card : ℤ) := by
      intro x hx
      rw [hX', Finset.mem_erase] at hx
      have hlx : l ∉ R.C x := fun h => hx.1 (hleaf x (hXB hx.2) h)
      have e1 : R.C x ∩ B = R.C x ∩ B' := by
        ext v
        simp only [hB', Finset.mem_inter, Finset.mem_erase]
        constructor
        · rintro ⟨p, q⟩; exact ⟨p, fun h => hlx (h ▸ p), q⟩
        · rintro ⟨p, q⟩; exact ⟨p, q.2⟩
      have e2 : ((D ∩ R.C x).card : ℤ) = ∑ v ∈ R.C x ∩ B', if v ∈ R.C l then (0 : ℤ) else 1 := by
        have : D ∩ R.C x = (R.C x ∩ B').filter fun v => v ∉ R.C l := by
          rw [← e1]; ext v
          simp only [hD, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_filter]; tauto
        rw [this, Finset.card_filter]; push_cast
        exact Finset.sum_congr rfl fun v _ => by split_ifs <;> simp_all
      rw [e1, e2, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [R.s_erase hlB v]
      split_ifs <;> ring
    -- induction hypothesis
    have h2 : ∑ x ∈ X', ∑ v ∈ R.C x ∩ B', ((N - 2) - 2 * R.s B' v) ≤ brA (N - 2) B'.card a := by
      refine ih B' X' (N - 2) ?_ ?_ ?_ ?_ ?_
      · have h : X'.card + 1 = X.card := Finset.card_erase_add_one hl
        omega
      · exact Finset.erase_subset_erase _ hXB
      · intro x hx v hv hxv
        rw [hX', Finset.mem_erase] at hx ⊢
        rw [hB', Finset.mem_erase] at hv
        exact ⟨hv.1, hcl x hx.2 v hv.2 hxv⟩
      · rintro ⟨x, hx⟩
        rw [hX', Finset.mem_erase] at hx
        refine ⟨b, Finset.mem_erase.2 ⟨?_, hbB⟩, fun v hv => hb v (Finset.mem_of_mem_erase hv)⟩
        rintro rfl
        exact hx.1 (hleaf x (hXB hx.2) (hb x (hXB hx.2)))
      · have : (B'.card : ℤ) + 1 = B.card := by exact_mod_cast hBcard
        linarith
    -- the key inequality
    have h3 : (K.card : ℤ) ^ 2 - K.card + 2 * B.card ≤ 2 * ∑ v ∈ K, R.s B v := by
      have hbK : b ∈ K := Finset.mem_inter.2 ⟨hb l hlB, hbB⟩
      have hKB : K ⊆ B := Finset.inter_subset_right
      have hch : ∀ v ∈ K, ∀ w ∈ K, v ∈ R.C w ∨ w ∈ R.C v := fun v hv w hw =>
        R.chain (Finset.mem_inter.1 hv).1 (Finset.mem_inter.1 hw).1
      have e1 := R.rank_eq hch
      have e2 : R.s B b = B.card := by
        unfold s; rw [Finset.filter_true_of_mem fun w hw => hb w hw]
      have e3 : R.s K b = K.card := by
        unfold s; rw [Finset.filter_true_of_mem fun w hw => hb w (hKB hw)]
      rw [← Finset.add_sum_erase _ _ hbK] at e1 ⊢
      have e4 : ∑ v ∈ K.erase b, R.s K v ≤ ∑ v ∈ K.erase b, R.s B v :=
        Finset.sum_le_sum fun v _ => R.s_mono hKB v
      rw [e3] at e1; rw [e2]; linarith
    have h4 : 2 * ∑ x ∈ X', ((D ∩ R.C x).card : ℤ) ≤ (D.card : ℤ) ^ 2 + D.card := by
      refine le_trans ?_ (R.rank_le D)
      rw [← R.sum_inter D D]
      have : ∑ x ∈ X', ((D ∩ R.C x).card : ℤ) ≤ ∑ x ∈ D, ((D ∩ R.C x).card : ℤ) := by
        rw [← Finset.sum_filter_add_sum_filter_not X' (fun x => x ∈ D)]
        have z : ∑ x ∈ X'.filter (fun x => x ∉ D), ((D ∩ R.C x).card : ℤ) = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          rw [Finset.mem_filter] at hx
          have hxB : x ∈ B := hXB (Finset.mem_of_mem_erase hx.1)
          have hxl : x ∈ R.C l := by
            by_contra h; exact hx.2 (Finset.mem_sdiff.2 ⟨hxB, h⟩)
          have : D ∩ R.C x = ∅ := by
            rw [← Finset.disjoint_iff_inter_eq_empty, Finset.disjoint_left]
            intro v hv hvx
            exact (Finset.mem_sdiff.1 hv).2 (R.trans hxl hvx)
          rw [this]; simp
        rw [z, add_zero]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun x hx => (Finset.mem_filter.1 hx).2) fun _ _ _ => by positivity
      linarith
    -- put everything together
    rw [← Finset.add_sum_erase _ _ hl, Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← hBcard, brA_succ, hBcard]
    have h5 : ∑ v ∈ R.C l ∩ B, (N - 2 * R.s B v) = N * K.card - 2 * ∑ v ∈ K, R.s B v := by
      rw [← hK, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]; ring
    rw [h5]
    have hD0 : (0 : ℤ) ≤ D.card := by positivity
    nlinarith [mul_nonneg hD0 (sub_nonneg.2 hN)]

end Rooted
end TreePath
