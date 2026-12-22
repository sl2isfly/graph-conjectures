import GraphConjectures.Bound46.Arith

namespace Bound46

set_option maxRecDepth 100000 in
/-- The finite check, evaluated by the Lean kernel (no `native_decide`). -/
theorem boxes_ok : (boxes.all fun t => chkBox t.1 t.2.1 t.2.2) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem boxesX_ok : (boxesX.all fun t => chkX t.2.1 t.2.2 0 t.1) = true := by decide +kernel

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- degree as an integer -/
def dZ (v : V) : ℤ := G.degree v

/-- sum of the degrees of the neighbours, as an integer -/
def sZ (v : V) : ℤ := ∑ w ∈ G.neighborFinset v, dZ G w

variable {G}

theorem dZ_pos {i j : V} (h : G.Adj i j) : 1 ≤ dZ G i := by
  have : 0 < G.degree i := (G.degree_pos_iff_exists_adj i).2 ⟨j, h⟩
  unfold dZ; exact_mod_cast this

theorem card_eq (v : V) : ((G.neighborFinset v).card : ℤ) = dZ G v := by
  unfold dZ; rw [G.card_neighborFinset_eq_degree]

theorem sZ_split {u w : V} (h : G.Adj u w) :
    sZ G w = dZ G u + ∑ v ∈ (G.neighborFinset w).erase u, dZ G v := by
  unfold sZ
  rw [Finset.add_sum_erase _ _ ((G.mem_neighborFinset w u).2 h.symm)]

theorem sZ_ge {u w : V} (h : G.Adj u w) : dZ G u + dZ G w - 1 ≤ sZ G w := by
  rw [sZ_split h]
  have h1 : ∑ v ∈ (G.neighborFinset w).erase u, (1 : ℤ) ≤ ∑ v ∈ (G.neighborFinset w).erase u, dZ G v := by
    refine Finset.sum_le_sum fun v hv => ?_
    exact dZ_pos ((G.mem_neighborFinset w v).1 (Finset.mem_of_mem_erase hv)).symm
  have hu : u ∈ G.neighborFinset w := (G.mem_neighborFinset w u).2 h.symm
  have h2 : (((G.neighborFinset w).erase u).card : ℤ) = dZ G w - 1 := by
    have := Finset.card_erase_add_one hu
    have h3 := card_eq (G := G) w
    omega
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
  linarith

theorem sZ_le {u w : V} {Δ : ℤ} (hΔ : ∀ v, dZ G v ≤ Δ) (h : G.Adj u w) :
    sZ G w ≤ dZ G u + (dZ G w - 1) * Δ := by
  rw [sZ_split h]
  have h1 : ∑ v ∈ (G.neighborFinset w).erase u, dZ G v ≤ ∑ v ∈ (G.neighborFinset w).erase u, Δ :=
    Finset.sum_le_sum fun v _ => hΔ v
  have hu : u ∈ G.neighborFinset w := (G.mem_neighborFinset w u).2 h.symm
  have h2 : (((G.neighborFinset w).erase u).card : ℤ) = dZ G w - 1 := by
    have := Finset.card_erase_add_one hu
    have h3 := card_eq (G := G) w
    omega
  simp only [Finset.sum_const, nsmul_eq_mul] at h1
  rw [h2] at h1
  linarith

/-- The condition "`W i j < (q-2)^2`", cleared of denominators, for every edge. -/
def EdgeCond (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℝ) : Prop :=
  ∀ i j, G.Adj i j → ((sZ G i : ℝ) / dZ G i + sZ G j / dZ G j) *
    (2 * (dZ G i : ℝ) ^ 2 + 2 * (dZ G j : ℝ) ^ 2 - q ^ 2 + 4 * q) < 16 * dZ G i * dZ G j

/-- Data at a vertex `u` that maximises `y v / (d v + c)`, `c = -C/100`. -/
def LocalData (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℝ) (C : ℤ) : Prop :=
  ∃ u : V, ∃ z : V → ℝ, 1 ≤ dZ G u ∧
    (∀ w ∈ G.neighborFinset u, z w ≤ dZ G w - C / 100) ∧
    (∀ w ∈ G.neighborFinset u, (q - dZ G w) * z w ≤ sZ G w - C / 100 * dZ G w) ∧
    (q - dZ G u) * (dZ G u - C / 100) ≤ ∑ w ∈ G.neighborFinset u, z w

/-- A successful check for the degree `x` of `u` contradicts the local data. -/
theorem box_false {p1 p2 C : ℤ} {q : ℝ} (hC0 : 0 ≤ C) (hC : C < 100)
    (h1 : (p1 : ℝ) / 1024 < q) (h2 : q ≤ (p2 : ℝ) / 1024) (hq2 : 2 ≤ q)
    {Δ : ℤ} (hΔ : ∀ v, dZ G v ≤ Δ) (hΔq : (Δ : ℝ) + 1 ≤ q) (hE : EdgeCond G q)
    {u : V} {z : V → ℝ} (hu : 1 ≤ dZ G u) (h : chkX p1 p2 C (dZ G u) = true)
    (hz1 : ∀ w ∈ G.neighborFinset u, z w ≤ dZ G w - C / 100)
    (hz2 : ∀ w ∈ G.neighborFinset u, (q - dZ G w) * z w ≤ sZ G w - C / 100 * dZ G w)
    (hsum : (q - dZ G u) * (dZ G u - C / 100) ≤ ∑ w ∈ G.neighborFinset u, z w) : False := by
  refine chkX_sound h hu hC0 hC h1 h2 hq2 (G.neighborFinset u) (dZ G) (sZ G) z Δ hΔq (card_eq u)
    ?_ ?_ ?_ hz1 hz2 hsum
  · intro w hw
    exact ⟨dZ_pos ((G.mem_neighborFinset u w).1 hw).symm, hΔ w⟩
  · intro w hw
    have ha := (G.mem_neighborFinset u w).1 hw
    exact ⟨sZ_ge ha, sZ_le hΔ ha⟩
  · intro w hw
    have ha := (G.mem_neighborFinset u w).1 hw
    have := hE u w ha
    unfold sZ at this ⊢
    exact this

end Bound46
