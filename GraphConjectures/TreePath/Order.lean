import GraphConjectures.TreePath.Rooted

/-! # Counting in rooted trees -/

open Finset

namespace TreePath
namespace Rooted

variable {V : Type*} [DecidableEq V] (R : Rooted V)

/-- number of vertices of `U` below `v` (including `v`) -/
def s (U : Finset V) (v : V) : ℤ := ((U.filter fun w => v ∈ R.C w).card : ℤ)

theorem C_root : R.C R.c = {R.c} := by
  ext v
  rw [Finset.mem_singleton]
  constructor
  · intro h; exact (R.antisymm h (R.root_mem v)).symm
  · rintro rfl; exact R.self_mem _

theorem s_eq_sum (U : Finset V) (v : V) : R.s U v = ∑ w ∈ U, if v ∈ R.C w then (1 : ℤ) else 0 := by
  unfold s; rw [Finset.card_filter]; push_cast; rfl

/-- The rank inequality: `2 ∑_{v ∈ F} #{w ∈ F below v} ≤ |F|² + |F|`. -/
theorem rank_le (F : Finset V) : 2 * ∑ v ∈ F, R.s F v ≤ (F.card : ℤ) ^ 2 + F.card := by
  have h1 : ∑ v ∈ F, R.s F v = ∑ v ∈ F, ∑ w ∈ F, if v ∈ R.C w then (1 : ℤ) else 0 :=
    Finset.sum_congr rfl fun v _ => R.s_eq_sum F v
  have h2 : ∑ v ∈ F, R.s F v = ∑ v ∈ F, ∑ w ∈ F, if w ∈ R.C v then (1 : ℤ) else 0 := by
    rw [h1, Finset.sum_comm]
  have h3 : 2 * ∑ v ∈ F, R.s F v =
      ∑ v ∈ F, ∑ w ∈ F, ((if v ∈ R.C w then (1 : ℤ) else 0) + if w ∈ R.C v then (1 : ℤ) else 0) := by
    rw [two_mul]; nth_rewrite 1 [h1]; rw [h2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by rw [Finset.sum_add_distrib]
  have h4 : ∑ v ∈ F, ∑ w ∈ F, ((1 : ℤ) + if v = w then 1 else 0) = (F.card : ℤ) ^ 2 + F.card := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_ite_eq]
    rw [Finset.sum_congr rfl fun v hv => ite_eq_left hv]
    simp; ring
  rw [h3, ← h4]
  refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun w _ => ?_
  by_cases ha : v ∈ R.C w
  · by_cases hb : w ∈ R.C v
    · have : v = w := R.antisymm hb ha
      simp [this, R.self_mem]
    · rw [ite_eq_left ha, ite_eq_right hb]; split_ifs <;> simp
  · rw [ite_eq_right ha]; split_ifs <;> simp

/-- Equality in the rank inequality for chains. -/
theorem rank_eq {F : Finset V} (hF : ∀ v ∈ F, ∀ w ∈ F, v ∈ R.C w ∨ w ∈ R.C v) :
    2 * ∑ v ∈ F, R.s F v = (F.card : ℤ) ^ 2 + F.card := by
  apply le_antisymm (R.rank_le F)
  have h1 : ∑ v ∈ F, R.s F v = ∑ v ∈ F, ∑ w ∈ F, if v ∈ R.C w then (1 : ℤ) else 0 :=
    Finset.sum_congr rfl fun v _ => R.s_eq_sum F v
  have h2 : ∑ v ∈ F, R.s F v = ∑ v ∈ F, ∑ w ∈ F, if w ∈ R.C v then (1 : ℤ) else 0 := by
    rw [h1, Finset.sum_comm]
  have h3 : 2 * ∑ v ∈ F, R.s F v =
      ∑ v ∈ F, ∑ w ∈ F, ((if v ∈ R.C w then (1 : ℤ) else 0) + if w ∈ R.C v then (1 : ℤ) else 0) := by
    rw [two_mul]; nth_rewrite 1 [h1]; rw [h2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by rw [Finset.sum_add_distrib]
  have h4 : ∑ v ∈ F, ∑ w ∈ F, ((1 : ℤ) + if v = w then 1 else 0) = (F.card : ℤ) ^ 2 + F.card := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_ite_eq]
    rw [Finset.sum_congr rfl fun v hv => ite_eq_left hv]
    simp; ring
  rw [h3, ← h4]
  refine Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun w hw => ?_
  by_cases hvw : v = w
  · subst hvw; simp [R.self_mem]
  · rw [ite_eq_right hvw]
    rcases hF v hv w hw with h | h
    · rw [ite_eq_left h]; split_ifs <;> simp
    · rw [ite_eq_left h]; split_ifs <;> simp

theorem d_cast (u w : V) :
    (R.d u w : ℤ) = (R.C u).card + (R.C w).card - 2 * (R.C u ∩ R.C w).card := by
  unfold d
  have h1 := Finset.card_sdiff_add_card_inter (R.C u) (R.C w)
  have h2 := Finset.card_sdiff_add_card_inter (R.C w) (R.C u)
  rw [Finset.inter_comm] at h2
  push_cast; omega

theorem sum_inter (U : Finset V) (F : Finset V) :
    ∑ w ∈ U, ((F ∩ R.C w).card : ℤ) = ∑ v ∈ F, R.s U v := by
  have h1 : ∀ w ∈ U, ((F ∩ R.C w).card : ℤ) = ∑ v ∈ F, if v ∈ R.C w then (1 : ℤ) else 0 := by
    intro w _
    rw [← Finset.filter_mem_eq_inter, Finset.card_filter]; push_cast; rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => (R.s_eq_sum U v).symm

theorem s_root (U : Finset V) : R.s U R.c = U.card := by
  unfold s
  rw [Finset.filter_true_of_mem fun w _ => R.root_mem w]

/-- The transmission of `u` relative to the root. -/
theorem transmission (U : Finset V) (u : V) :
    ∑ w ∈ U, (R.d u w : ℤ) - ∑ w ∈ U, (R.d R.c w : ℤ) =
      ∑ v ∈ (R.C u).erase R.c, ((U.card : ℤ) - 2 * R.s U v) := by
  have h1 : ∑ w ∈ U, (R.d u w : ℤ) =
      U.card * (R.C u).card + ∑ w ∈ U, ((R.C w).card : ℤ) - 2 * ∑ v ∈ R.C u, R.s U v := by
    rw [← sum_inter, Finset.sum_congr rfl fun w _ => R.d_cast u w, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  have h2 : ∑ w ∈ U, (R.d R.c w : ℤ) =
      U.card * (R.C R.c).card + ∑ w ∈ U, ((R.C w).card : ℤ) - 2 * ∑ v ∈ R.C R.c, R.s U v := by
    rw [← sum_inter, Finset.sum_congr rfl fun w _ => R.d_cast R.c w, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  have h3 : ∑ v ∈ R.C u, R.s U v = R.s U R.c + ∑ v ∈ (R.C u).erase R.c, R.s U v :=
    (Finset.add_sum_erase _ _ (R.root_mem u)).symm
  have h4 : (((R.C u).erase R.c).card : ℤ) = (R.C u).card - 1 := by
    have := Finset.card_erase_add_one (R.root_mem u); omega
  rw [h1, h2, h3, R.C_root, Finset.sum_singleton, Finset.card_singleton, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, h4, ← Finset.mul_sum, s_root]
  push_cast; ring

/-- Two vertices `l`, `l'` in different branches. -/
theorem two_leaves {l l' : V} (h : R.C l ∩ R.C l' = {R.c}) (u : V) :
    (R.d u l : ℤ) + R.d u l' =
      (R.C l).card + (R.C l').card - 2 + 2 * (R.C u \ (R.C l ∪ R.C l')).card := by
  rw [d_cast, d_cast]
  have h1 := Finset.card_sdiff_add_card_inter (R.C u) (R.C l ∪ R.C l')
  have h2 : (R.C u ∩ (R.C l ∪ R.C l')).card + 1 = (R.C u ∩ R.C l).card + (R.C u ∩ R.C l').card := by
    rw [Finset.inter_union_distrib_left, ← Finset.card_union_add_card_inter]
    congr 1
    have : (R.C u ∩ R.C l) ∩ (R.C u ∩ R.C l') = {R.c} := by
      rw [← Finset.inter_inter_distrib_left, h]
      ext v; simp only [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨_, h⟩; exact h
      · rintro rfl; exact ⟨R.root_mem u, rfl⟩
    rw [this, Finset.card_singleton]
  omega

/-- the relative transmission `f u = ∑_{v ∈ C u, v ≠ c} (|U| - 2 s v)` -/
def f (U : Finset V) (u : V) : ℤ := ∑ v ∈ (R.C u).erase R.c, ((U.card : ℤ) - 2 * R.s U v)

theorem f_root (U : Finset V) : R.f U R.c = 0 := by
  unfold f; rw [C_root]; simp

/-- difference of `f` along a chain -/
theorem f_sub {U : Finset V} {u v : V} (h : v ∈ R.C u) :
    R.f U u - R.f U v = ∑ w ∈ R.C u \ R.C v, ((U.card : ℤ) - 2 * R.s U w) := by
  unfold f
  have hsub : (R.C v).erase R.c ⊆ (R.C u).erase R.c := Finset.erase_subset_erase _ (R.trans h)
  have e : (R.C u).erase R.c \ (R.C v).erase R.c = R.C u \ R.C v := by
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_erase, not_and]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h2, h3 h1⟩
    · rintro ⟨h1, h2⟩
      have : w ≠ R.c := by rintro rfl; exact h2 (R.root_mem v)
      exact ⟨⟨this, h1⟩, fun _ => h2⟩
  rw [← e, ← Finset.sum_sdiff hsub]; ring

end Rooted
end TreePath
