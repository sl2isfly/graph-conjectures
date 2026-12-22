import GraphConjectures.TreePath.Values

/-! # The induction step: `X` meets two branches at the root -/

open Finset

namespace TreePath
namespace Rooted

variable {V : Type*} [DecidableEq V] (R : Rooted V)

theorem inter_eq_root {u v : V} (h : ∀ w ∈ R.C u, w ∈ R.C v → w = R.c) : R.C u ∩ R.C v = {R.c} := by
  ext w
  rw [Finset.mem_inter, Finset.mem_singleton]
  constructor
  · rintro ⟨a, b⟩; exact h w a b
  · rintro rfl; exact ⟨R.root_mem u, R.root_mem v⟩

/-- If `l` and `l'` are in different branches, every `x` is in a different branch than one of them. -/
theorem other_branch {l l' : V} (h : R.C l ∩ R.C l' = {R.c}) (x : V) :
    R.C x ∩ R.C l' = {R.c} ∨ R.C x ∩ R.C l = {R.c} := by
  by_cases h1 : R.C x ∩ R.C l' = {R.c}
  · exact Or.inl h1
  · right
    have : ∃ w ∈ R.C x, w ∈ R.C l' ∧ w ≠ R.c := by
      by_contra hcon
      push Not at hcon
      exact h1 (R.inter_eq_root fun w a b => hcon w a b)
    obtain ⟨w, hwx, hwl', hwc⟩ := this
    refine R.inter_eq_root fun w' hw'x hw'l => ?_
    by_contra hw'c
    have key : ∀ v, v ∈ R.C l → v ∈ R.C l' → v = R.c := by
      intro v a b
      have : v ∈ R.C l ∩ R.C l' := Finset.mem_inter.2 ⟨a, b⟩
      rw [h, Finset.mem_singleton] at this; exact this
    rcases R.chain hwx hw'x with h2 | h2
    · exact hwc (key w (R.trans hw'l h2) hwl')
    · exact hw'c (key w' hw'l (R.trans hwl' h2))

/-- A vertex below `l` is in a different branch than `l'`, too. -/
theorem below_branch {l l' v : V} (h : R.C l ∩ R.C l' = {R.c}) (hl : l ≠ R.c) (hv : l ∈ R.C v) :
    R.C v ∩ R.C l' = {R.c} := by
  have key : ∀ v, v ∈ R.C l → v ∈ R.C l' → v = R.c := by
    intro v a b
    have : v ∈ R.C l ∩ R.C l' := Finset.mem_inter.2 ⟨a, b⟩
    rw [h, Finset.mem_singleton] at this; exact this
  refine R.inter_eq_root fun w a b => ?_
  rcases R.chain a hv with h1 | h1
  · exact key w h1 b
  · exact absurd (key l (R.self_mem l) (R.trans b h1)) hl

/-- distance of `v` from the set `P` (a set that is closed upwards) -/
def δ (P : Finset V) (v : V) : ℤ := ((R.C v \ P).card : ℤ)

theorem δ_nonneg (P : Finset V) (v : V) : 0 ≤ R.δ P v := by unfold δ; positivity

theorem δ_eq_zero {P : Finset V} {v : V} (h : R.C v ⊆ P) : R.δ P v = 0 := by
  unfold δ; rw [Finset.sdiff_eq_empty_iff_subset.2 h]; simp

/-- The sums of the distances from `Π`: the only place where the structure of `X` and `Y` is used. -/
theorem sums {U X Y P : Finset V} {k : ℕ} (hU : ∀ u ∈ U, R.C u ⊆ U)
    (hXU : X ⊆ U) (hXne : X.Nonempty) (hXk : X.card = k)
    (hPcl : ∀ v ∈ P, R.C v ⊆ P)
    (hmax : ∀ x ∈ X, (X ∩ R.C x).card + 1 ≤ (X ∩ P).card) :
    ∃ κ η : ℤ, 0 ≤ κ ∧ 0 ≤ η ∧ κ + 1 + (X \ P).card ≤ k ∧
      (((X \ P).card : ℤ) = 0 → κ = 0 ∧ η = 0) ∧ ((1 : ℤ) ≤ (X \ P).card → 1 ≤ κ) ∧
      2 * ∑ x ∈ X, R.δ P x ≤ 2 * (X \ P).card * η + 2 * (X \ P).card * (U \ (P ∪ X ∪ Y)).card +
        2 * (X \ P).card * κ - κ ^ 2 + κ ∧
      η ^ 2 + η + 2 * ((Y \ P).card - η) ≤ 2 * ∑ y ∈ Y, R.δ P y ∧ η ≤ (Y \ P).card := by
  classical
  set Q : Finset V := X \ P with hQ
  set Yo : Finset V := Y \ P with hYo
  set Z : Finset V := U \ (P ∪ X ∪ Y) with hZ
  have hkQ : (X ∩ P).card + Q.card = k := by
    rw [← hXk, hQ, add_comm]; exact Finset.card_sdiff_add_card_inter X P
  -- the sums only see the vertices outside `P`
  have hXsum : ∑ x ∈ X, R.δ P x = ∑ x ∈ Q, R.δ P x := by
    rw [hQ]
    refine (Finset.sum_subset Finset.sdiff_subset fun x hx hx' => ?_).symm
    have : x ∈ P := by
      by_contra h; exact hx' (Finset.mem_sdiff.2 ⟨hx, h⟩)
    exact R.δ_eq_zero (hPcl x this)
  have hYsum : ∑ y ∈ Y, R.δ P y = ∑ y ∈ Yo, R.δ P y := by
    rw [hYo]
    refine (Finset.sum_subset Finset.sdiff_subset fun x hx hx' => ?_).symm
    have : x ∈ P := by
      by_contra h; exact hx' (Finset.mem_sdiff.2 ⟨hx, h⟩)
    exact R.δ_eq_zero (hPcl x this)
  have hYo1 : ∀ y ∈ Yo, 1 ≤ R.δ P y := by
    intro y hy
    unfold δ
    have : 0 < (R.C y \ P).card :=
      Finset.card_pos.2 ⟨y, Finset.mem_sdiff.2 ⟨R.self_mem y, (Finset.mem_sdiff.1 hy).2⟩⟩
    exact_mod_cast this
  rcases Q.eq_empty_or_nonempty with hQe | hQne
  · refine ⟨0, 0, le_rfl, le_rfl, ?_, fun _ => ⟨rfl, rfl⟩, ?_, ?_, ?_, by positivity⟩
    · obtain ⟨x, hx⟩ := hXne
      have := hmax x hx
      rw [hQe] at hkQ ⊢
      simp only [Finset.card_empty, Nat.cast_zero, add_zero, zero_add] at hkQ ⊢
      omega
    · rw [hQe]; simp
    · rw [hXsum, hQe]; simp
    · rw [hYsum]
      have : (Yo.card : ℤ) ≤ ∑ y ∈ Yo, R.δ P y := by
        calc (Yo.card : ℤ) = ∑ _y ∈ Yo, (1 : ℤ) := by simp
          _ ≤ _ := Finset.sum_le_sum hYo1
      linarith
  · obtain ⟨x1, hx1, hmax1⟩ := Finset.exists_max_image Q (fun x => (R.C x ∩ Q).card) hQne
    obtain ⟨x2, hx2, hmax2⟩ := Finset.exists_max_image Q (fun x => (R.C x ∩ Yo).card) hQne
    have hQX : Q ⊆ X := Finset.sdiff_subset
    have hQpos : 0 < Q.card := Finset.card_pos.2 hQne
    set K1 : Finset V := R.C x1 ∩ Q with hK1
    set K2 : Finset V := R.C x2 ∩ Yo with hK2
    have hK1Q : K1 ⊆ Q := Finset.inter_subset_right
    have hK2Y : K2 ⊆ Yo := Finset.inter_subset_right
    refine ⟨K1.card, K2.card, by positivity, by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h1 := hmax x1 (hQX hx1)
      have h2 : K1.card ≤ (X ∩ R.C x1).card := by
        refine Finset.card_le_card fun w hw => ?_
        rw [hK1, Finset.mem_inter] at hw
        exact Finset.mem_inter.2 ⟨hQX hw.2, hw.1⟩
      exact_mod_cast (by omega : K1.card + 1 + Q.card ≤ k)
    · intro h; exfalso; omega
    · intro _
      have : 0 < K1.card := Finset.card_pos.2 ⟨x1, Finset.mem_inter.2 ⟨R.self_mem x1, hx1⟩⟩
      exact_mod_cast this
    · rw [hXsum]
      -- split the chain of `x` into its parts in `Y`, in `X` and in neither set
      have h1 : ∀ x ∈ Q, R.δ P x ≤ K2.card + (R.C x ∩ Q).card + Z.card := by
        intro x hx
        have hsub : R.C x \ P ⊆ (R.C x ∩ Yo) ∪ (R.C x ∩ Q) ∪ Z := by
          intro w hw
          rw [Finset.mem_sdiff] at hw
          have hwU : w ∈ U := hU x (hXU (hQX hx)) hw.1
          simp only [hYo, hQ, hZ, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
          tauto
        have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have h3 := Finset.card_union_le (R.C x ∩ Yo) (R.C x ∩ Q)
        have h4 := hmax2 x hx
        unfold δ
        exact_mod_cast (by omega : (R.C x \ P).card ≤ K2.card + (R.C x ∩ Q).card + Z.card)
      have h2 : ∑ x ∈ Q, R.δ P x ≤ Q.card * K2.card + ∑ x ∈ Q, ((R.C x ∩ Q).card : ℤ) + Q.card * Z.card := by
        refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
          nsmul_eq_mul, nsmul_eq_mul]
      have h3 : 2 * ∑ x ∈ Q, ((R.C x ∩ Q).card : ℤ) ≤
          2 * Q.card * K1.card - (K1.card : ℤ) ^ 2 + K1.card := by
        rw [← Finset.sum_sdiff hK1Q]
        have a1 : ∑ x ∈ Q \ K1, ((R.C x ∩ Q).card : ℤ) ≤ (Q.card - K1.card) * K1.card := by
          calc ∑ x ∈ Q \ K1, ((R.C x ∩ Q).card : ℤ) ≤ ∑ _x ∈ Q \ K1, (K1.card : ℤ) :=
                Finset.sum_le_sum fun x hx => by exact_mod_cast hmax1 x (Finset.mem_sdiff.1 hx).1
            _ = _ := by
                rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset hK1Q,
                  Nat.cast_sub (Finset.card_le_card hK1Q)]
        have a2 : 2 * ∑ x ∈ K1, ((R.C x ∩ Q).card : ℤ) ≤ (K1.card : ℤ) ^ 2 + K1.card := by
          refine le_trans ?_ (R.rank_le K1)
          rw [← R.sum_inter K1 K1]
          have : ∑ x ∈ K1, ((R.C x ∩ Q).card : ℤ) ≤ ∑ x ∈ K1, ((K1 ∩ R.C x).card : ℤ) := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hsub : R.C x ∩ Q ⊆ K1 ∩ R.C x := by
              intro w hw
              rw [Finset.mem_inter] at hw
              exact Finset.mem_inter.2 ⟨Finset.mem_inter.2 ⟨R.trans (Finset.mem_inter.1 hx).1 hw.1, hw.2⟩, hw.1⟩
            exact_mod_cast Finset.card_le_card hsub
          linarith
        nlinarith
      nlinarith
    · rw [hYsum, ← Finset.sum_sdiff hK2Y]
      have a1 : ((Yo.card : ℤ) - K2.card) ≤ ∑ y ∈ Yo \ K2, R.δ P y := by
        calc ((Yo.card : ℤ) - K2.card) = ∑ _y ∈ Yo \ K2, (1 : ℤ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_sdiff_of_subset hK2Y,
                Nat.cast_sub (Finset.card_le_card hK2Y)]
          _ ≤ _ := Finset.sum_le_sum fun y hy => hYo1 y (Finset.mem_sdiff.1 hy).1
      have a2 : (K2.card : ℤ) ^ 2 + K2.card ≤ 2 * ∑ y ∈ K2, R.δ P y := by
        have hch : ∀ v ∈ K2, ∀ w ∈ K2, v ∈ R.C w ∨ w ∈ R.C v := fun v hv w hw =>
          R.chain (Finset.mem_inter.1 hv).1 (Finset.mem_inter.1 hw).1
        rw [← R.rank_eq hch, ← R.sum_inter K2 K2]
        have : ∑ x ∈ K2, ((K2 ∩ R.C x).card : ℤ) ≤ ∑ x ∈ K2, R.δ P x := by
          refine Finset.sum_le_sum fun x _ => ?_
          have hsub : K2 ∩ R.C x ⊆ R.C x \ P := by
            intro w hw
            rw [Finset.mem_inter] at hw
            exact Finset.mem_sdiff.2 ⟨hw.2, (Finset.mem_sdiff.1 (hK2Y hw.1)).2⟩
          unfold δ
          exact_mod_cast Finset.card_le_card hsub
        linarith
      linarith
    · exact_mod_cast Finset.card_le_card hK2Y

end Rooted
end TreePath
