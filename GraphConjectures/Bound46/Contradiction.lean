import GraphConjectures.Bound46.Cases

namespace Bound46

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Range `7/2 < q ≤ 8`. -/
theorem case_mid {q : ℝ} (h1 : 7 / 2 < q) (h2 : q ≤ 8) {Δ : ℤ} (hΔ : ∀ v, dZ G v ≤ Δ)
    (hΔq : (Δ : ℝ) + 1 ≤ q) (hE : EdgeCond G q)
    (hloc : ∀ C : ℤ, 0 ≤ C → C < 100 → LocalData G q C) : False := by
  obtain ⟨⟨p1, p2, C⟩, hmem, hp1, hp2⟩ := exists_box (q := q) (by linarith) (by linarith)
  simp only at hp1 hp2
  have hall := boxes_ok
  rw [List.all_eq_true] at hall
  have hbox := hall _ hmem
  simp only at hbox
  have hC : 0 ≤ C ∧ C < 100 := by
    have : ∀ t ∈ boxes, 0 ≤ t.2.2 ∧ t.2.2 < 100 := by decide
    exact this _ hmem
  obtain ⟨u, z, hu, hz1, hz2, hsum⟩ := hloc C hC.1 hC.2
  refine box_false hC.1 hC.2 hp1 hp2 (by linarith) hΔ hΔq hE hu ?_ hz1 hz2 hsum
  unfold chkBox at hbox
  simp only [List.all_eq_true, List.mem_range] at hbox
  have hx : dZ G u ≤ (p2 - 1024) / 1024 := by
    rw [Int.le_ediv_iff_mul_le (by norm_num)]
    have h3 : ((dZ G u : ℤ) : ℝ) ≤ Δ := by exact_mod_cast hΔ u
    have h4 : q * 1024 ≤ p2 := by
      have := mul_le_mul_of_nonneg_right hp2 (by norm_num : (0 : ℝ) ≤ 1024)
      rwa [div_mul_cancel₀ _ (by norm_num : (1024 : ℝ) ≠ 0)] at this
    have : ((dZ G u * 1024 : ℤ) : ℝ) ≤ ((p2 - 1024 : ℤ) : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  have := hbox (dZ G u - 1).toNat (by omega)
  rwa [show (((dZ G u - 1).toNat : ℤ) + 1) = dZ G u by omega] at this

/-- Range `2 ≤ q ≤ 7/2`: all degrees are at most two. -/
theorem case_small {q : ℝ} (hq2 : 2 ≤ q) (h2 : q ≤ 7 / 2) {Δ : ℤ} (hΔ : ∀ v, dZ G v ≤ Δ)
    (hΔq : (Δ : ℝ) + 1 ≤ q) (hE : EdgeCond G q)
    (hloc : ∀ C : ℤ, 0 ≤ C → C < 100 → LocalData G q C) : False := by
  have hΔ2 : Δ ≤ 2 := by
    have : (Δ : ℝ) < 3 := by linarith
    have : Δ < 3 := by exact_mod_cast this
    omega
  have hd : ∀ v, dZ G v ≤ 2 := fun v => (hΔ v).trans hΔ2
  -- no edge between degrees 1 and 2
  have hA : ∀ i j, G.Adj i j → dZ G i = 1 → dZ G j = 2 → False := by
    intro i j hij hi hj
    have h := hE i j hij
    have hsi := sZ_ge hij.symm
    have hsj := sZ_ge hij
    rw [hi, hj] at h hsi hsj
    have hsi' : (2 : ℝ) ≤ sZ G i := by exact_mod_cast (by linarith : (2 : ℤ) ≤ sZ G i)
    have hsj' : (2 : ℝ) ≤ sZ G j := by exact_mod_cast (by linarith : (2 : ℤ) ≤ sZ G j)
    push_cast at h
    have hH : (47 : ℝ) / 4 ≤ 2 * 1 ^ 2 + 2 * 2 ^ 2 - q ^ 2 + 4 * q := by nlinarith
    have h3 : (3 : ℝ) ≤ (sZ G i : ℝ) / 1 + sZ G j / 2 := by linarith
    nlinarith
  -- all neighbours of a vertex of degree 2 have degree 2
  have hB : ∀ i j, G.Adj i j → dZ G i = 2 → dZ G j = 2 := by
    intro i j hij hi
    have h1 := dZ_pos hij.symm
    have h2' := hd j
    rcases (by omega : dZ G j = 1 ∨ dZ G j = 2) with h | h
    · exact (hA j i hij.symm h hi).elim
    · exact h
  have hS : ∀ i, dZ G i = 2 → sZ G i = 4 := by
    intro i hi
    unfold sZ
    rw [Finset.sum_congr rfl fun w hw => hB i w ((G.mem_neighborFinset i w).1 hw) hi]
    rw [Finset.sum_const, nsmul_eq_mul, card_eq, hi]; norm_num
  have hC : ∀ i j, G.Adj i j → dZ G i = 2 → False := by
    intro i j hij hi
    have hj := hB i j hij hi
    have h := hE i j hij
    rw [hi, hj, hS i hi, hS j hj] at h
    push_cast at h
    nlinarith
  obtain ⟨u, z, hu, hz1, -, hsum⟩ := hloc 0 le_rfl (by norm_num)
  have hu1 : dZ G u = 1 := by
    have := hd u
    rcases (by omega : dZ G u = 1 ∨ dZ G u = 2) with h | h
    · exact h
    · exfalso
      have hc := card_eq (G := G) u
      have : (G.neighborFinset u).Nonempty := by
        rw [← Finset.card_pos]; omega
      obtain ⟨w, hw⟩ := this
      exact hC u w ((G.mem_neighborFinset u w).1 hw) h
  have hw1 : ∀ w ∈ G.neighborFinset u, dZ G w = 1 := by
    intro w hw
    have ha := (G.mem_neighborFinset u w).1 hw
    have h1 := dZ_pos ha.symm
    have := hd w
    rcases (by omega : dZ G w = 1 ∨ dZ G w = 2) with h | h
    · exact h
    · exact (hC w u ha.symm h).elim
  have hsum1 : ∑ w ∈ G.neighborFinset u, z w ≤ 1 := by
    calc ∑ w ∈ G.neighborFinset u, z w ≤ ∑ _w ∈ G.neighborFinset u, (1 : ℝ) := by
          refine Finset.sum_le_sum fun w hw => ?_
          have := hz1 w hw
          rw [hw1 w hw] at this
          push_cast at this; linarith
      _ = ((dZ G u : ℤ) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← card_eq (G := G) u]; push_cast; rfl
      _ = 1 := by rw [hu1]; norm_num
  have hq : q = 2 := by
    rw [hu1] at hsum
    push_cast at hsum
    linarith
  have hc := card_eq (G := G) u
  have hne : (G.neighborFinset u).Nonempty := by
    rw [← Finset.card_pos]; omega
  obtain ⟨w, hw⟩ := hne
  have ha := (G.mem_neighborFinset u w).1 hw
  have h := hE u w ha
  have hs1 := sZ_ge ha
  have hs2 := sZ_ge ha.symm
  rw [hu1, hw1 w hw] at h hs1 hs2
  have hs1' : (1 : ℝ) ≤ sZ G w := by exact_mod_cast (by linarith : (1 : ℤ) ≤ sZ G w)
  have hs2' : (1 : ℝ) ≤ sZ G u := by exact_mod_cast (by linarith : (1 : ℤ) ≤ sZ G u)
  rw [hq] at h
  push_cast at h
  nlinarith

end Bound46
