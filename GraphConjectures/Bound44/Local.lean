import GraphConjectures.Bound44.Large
import GraphConjectures.Bound46.Core

/-! From a graph with a non-negative sub-solution `(q - d_v) y_v ≤ ∑_{w ~ v} y_w` to the data at a
central vertex, and the contradiction for `q ≥ 6`. -/

namespace Bound44

open Finset SimpleGraph Bound46

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A non-negative vector with `(D + A) y ≥ q y`. -/
structure SubSol (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℝ) (y : V → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ y v
  sub : ∀ v, (q - dZ G v) * y v ≤ ∑ w ∈ G.neighborFinset v, y w

/-- "Every edge fails": `m_i m_j < Φ(d_i, d_j)`, cleared of denominators. -/
def EC (G : SimpleGraph V) [DecidableRel G.Adj] (h : ℝ) : Prop :=
  ∀ i j, G.Adj i j → (sZ G i : ℝ) * sZ G j < dZ G i * dZ G j * Phi h (dZ G i) (dZ G j)

/-- Normalise at a vertex that maximises `y / ω`. -/
theorem exists_max {q : ℝ} {y : V → ℝ} (hy : SubSol G q y) {P : V → Prop} {ω : V → ℝ}
    (hω : ∀ v, P v → 0 < ω v) (hne : ∃ v, P v ∧ 0 < y v) :
    ∃ u : V, ∃ z : V → ℝ, P u ∧ z u = ω u ∧ SubSol G q z ∧ ∀ v, P v → z v ≤ ω v := by
  classical
  obtain ⟨v0, hv0⟩ := hne
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun v => P v ∧ 0 < y v)
    (fun v => y v / ω v) ⟨v0, by simp [hv0]⟩
  have hu' : P u ∧ 0 < y u := by simpa using hu
  obtain ⟨hPu, hyu⟩ := hu'
  have hωu := hω u hPu
  have hr : 0 < ω u / y u := by positivity
  refine ⟨u, fun v => y v * (ω u / y u), hPu, by field_simp, ⟨?_, ?_⟩, ?_⟩
  · intro v; exact mul_nonneg (hy.nonneg v) hr.le
  · intro v
    have h1 := mul_le_mul_of_nonneg_right (hy.sub v) hr.le
    rw [Finset.sum_mul] at h1
    linarith
  · intro v hv
    have hωv := hω v hv
    rcases (hy.nonneg v).eq_or_lt with h0 | h0
    · simp only [← h0, zero_mul]; exact hωv.le
    · have h1 := hmax v (by simp [hv, h0])
      rw [div_le_div_iff₀ hωv hωu] at h1
      have h2 : y v * (ω u / y u) = y v * ω u / y u := by ring
      simp only
      rw [h2, div_le_iff₀ hyu]
      linarith

/-! ### Leaves -/

theorem leaf_nbr {v w : V} (hv : dZ G v = 1) (hvw : G.Adj v w) : G.neighborFinset v = {w} := by
  have h1 : (G.neighborFinset v).card = 1 := by
    have := card_eq (G := G) v
    omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1
  have : w ∈ G.neighborFinset v := (G.mem_neighborFinset v w).2 hvw
  rw [ha, Finset.mem_singleton] at this
  rw [ha, this]

theorem leaf_sZ {v w : V} (hv : dZ G v = 1) (hvw : G.Adj v w) : sZ G v = dZ G w := by
  unfold sZ; rw [leaf_nbr hv hvw, Finset.sum_singleton]

theorem leaf_sub {q : ℝ} {z : V → ℝ} (hz : SubSol G q z) {v w : V} (hv : dZ G v = 1)
    (hvw : G.Adj v w) : (q - 1) * z v ≤ z w := by
  have h := hz.sub v
  rw [leaf_nbr hv hvw, Finset.sum_singleton, hv] at h
  push_cast at h
  exact h

/-- a vertex with a leaf -/
theorem leaf_edge {h : ℝ} (hE : EC G h) {v w : V} (hv : dZ G v = 1) (hvw : G.Adj v w) :
    (sZ G w : ℝ) < Phi h 1 (dZ G w) := by
  have h1 := hE v w hvw
  rw [leaf_sZ hv hvw, hv] at h1
  have hw : (1 : ℝ) ≤ dZ G w := by exact_mod_cast dZ_pos hvw.symm
  push_cast at h1
  have h2 : (dZ G w : ℝ) * sZ G w < dZ G w * Phi h 1 (dZ G w) := by linarith
  exact lt_of_mul_lt_mul_left h2 (by linarith)

/-- the leaves adjacent to `w` -/
def leaves (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) : Finset V :=
  (G.neighborFinset w).filter fun v => dZ G v = 1

/-- the other neighbours of `w` -/
def inner (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) : Finset V :=
  (G.neighborFinset w).filter fun v => ¬ dZ G v = 1

theorem mem_leaves {w v : V} : v ∈ leaves G w ↔ G.Adj w v ∧ dZ G v = 1 := by
  simp [leaves]

theorem mem_inner {w v : V} : v ∈ inner G w ↔ G.Adj w v ∧ 2 ≤ dZ G v := by
  simp only [inner, mem_filter, mem_neighborFinset]
  constructor
  · rintro ⟨h1, h2⟩
    have := dZ_pos h1.symm
    exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by omega⟩

theorem sum_split {M : Type*} [AddCommMonoid M] (w : V) (f : V → M) :
    ∑ v ∈ G.neighborFinset w, f v = ∑ v ∈ leaves G w, f v + ∑ v ∈ inner G w, f v :=
  (Finset.sum_filter_add_sum_filter_not _ _ _).symm

theorem card_split (w : V) : ((leaves G w).card : ℤ) + (inner G w).card = dZ G w := by
  rw [← card_eq (G := G) w]
  have := Finset.card_filter_add_card_filter_not (s := G.neighborFinset w) (fun v => dZ G v = 1)
  unfold leaves inner
  exact_mod_cast this

theorem sum_inner_dZ (w : V) : ∑ v ∈ inner G w, dZ G v = sZ G w - (leaves G w).card := by
  have h1 := sum_split (G := G) w (dZ G)
  have h2 : ∑ v ∈ leaves G w, dZ G v = (leaves G w).card := by
    rw [Finset.sum_congr rfl fun v hv => (mem_leaves.1 hv).2]
    simp
  have h3 : ∑ v ∈ G.neighborFinset w, dZ G v = sZ G w := rfl
  rw [h3, h2] at h1
  linarith

theorem om_le1 (h x : ℝ) : om h x ≤ x - 1 := min_le_left _ _

theorem om_le2 {h x : ℝ} (hh : 0 < h) : 4 * h * om h x ≤ (2 * h - 1) * (2 * x - 1) := by
  have h1 : om h x ≤ (2 * h - 1) / (2 * h) * (x - 1 / 2) := min_le_right _ _
  have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 4 * h)
  have h3 : 4 * h * ((2 * h - 1) / (2 * h) * (x - 1 / 2)) = (2 * h - 1) * (2 * x - 1) := by
    field_simp; ring
  linarith

/-- The data at a neighbour `w` of the central vertex `u`. -/
theorem nbr_data {h : ℝ} (h3 : 3 ≤ h) (hE : EC G h) (hdq : ∀ v, (dZ G v : ℝ) + 1 ≤ 2 * h)
    {z : V → ℝ} (hz : SubSol G (2 * h) z) (hzω : ∀ v, 2 ≤ dZ G v → z v ≤ om h (dZ G v))
    {u w : V} (huw : G.Adj u w) (hu : 2 ≤ dZ G u) (hw : 2 ≤ dZ G w) :
    Nbr h (dZ G u) (dZ G w) ((sZ G u : ℝ) / dZ G u) (sZ G w) (z w) := by
  have hh0 : 0 < h := by linarith
  have hc : 0 < 2 * h - 1 := by linarith
  have huR : (2 : ℝ) ≤ dZ G u := by exact_mod_cast hu
  have hwR : (2 : ℝ) ≤ dZ G w := by exact_mod_cast hw
  have hS1 : (dZ G u : ℝ) + dZ G w - 1 ≤ sZ G w := by exact_mod_cast sZ_ge huw
  obtain ⟨l, hl⟩ : ∃ l : ℤ, l = ((leaves G w).card : ℤ) := ⟨_, rfl⟩
  have hl0 : (0 : ℝ) ≤ l := by rw [hl]; positivity
  have hsplit := card_split (G := G) w
  rw [← hl] at hsplit
  have hu_in : u ∈ inner G w := mem_inner.2 ⟨huw.symm, hu⟩
  have hin1 : 1 ≤ ((inner G w).card : ℤ) := by
    have : 0 < (inner G w).card := Finset.card_pos.2 ⟨u, hu_in⟩
    exact_mod_cast this
  have hlb : l + 1 ≤ dZ G w := by omega
  have hlbR : (l : ℝ) + 1 ≤ dZ G w := by exact_mod_cast hlb
  have hcardin : ((inner G w).card : ℝ) = dZ G w - l := by
    have : ((inner G w).card : ℤ) = dZ G w - l := by omega
    exact_mod_cast this
  have hsumin : ∑ v ∈ inner G w, (dZ G v : ℝ) = sZ G w - l := by
    have := sum_inner_dZ (G := G) w
    rw [← hl] at this
    exact_mod_cast this
  -- the leaves
  have hlv : (2 * h - 1) * ∑ v ∈ leaves G w, z v ≤ l * z w := by
    rw [Finset.mul_sum]
    calc ∑ v ∈ leaves G w, (2 * h - 1) * z v ≤ ∑ _v ∈ leaves G w, z w :=
          Finset.sum_le_sum fun v hv => leaf_sub hz (mem_leaves.1 hv).2 (mem_leaves.1 hv).1.symm
      _ = l * z w := by rw [Finset.sum_const, nsmul_eq_mul, hl]; push_cast; ring
  have hsub := hz.sub w
  rw [sum_split] at hsub
  -- the two bounds for the other neighbours
  have hb1 : ∑ v ∈ inner G w, z v ≤ sZ G w - dZ G w := by
    have h1 : ∑ v ∈ inner G w, z v ≤ ∑ v ∈ inner G w, ((dZ G v : ℝ) - 1) :=
      Finset.sum_le_sum fun v hv => (hzω v (mem_inner.1 hv).2).trans (om_le1 _ _)
    rw [Finset.sum_sub_distrib, hsumin, Finset.sum_const, nsmul_eq_mul, hcardin] at h1
    linarith
  have hb2 : 4 * h * ∑ v ∈ inner G w, z v ≤ (2 * h - 1) * (2 * sZ G w - dZ G w - l) := by
    have h1 : ∑ v ∈ inner G w, 4 * h * z v ≤
        ∑ v ∈ inner G w, (2 * h - 1) * (2 * (dZ G v : ℝ) - 1) := by
      refine Finset.sum_le_sum fun v hv => ?_
      have := mul_le_mul_of_nonneg_left (hzω v (mem_inner.1 hv).2) (by linarith : 0 ≤ 4 * h)
      exact this.trans (om_le2 hh0)
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hsumin,
      Finset.sum_const, nsmul_eq_mul, hcardin] at h1
    linarith
  have D1 : ((2 * h - 1) * (2 * h - dZ G w) - l) * z w ≤ (2 * h - 1) * (sZ G w - dZ G w) := by
    have h1 := mul_le_mul_of_nonneg_left hsub hc.le
    have h2 := mul_le_mul_of_nonneg_left hb1 hc.le
    linarith
  have D2 : 4 * h * (((2 * h - 1) * (2 * h - dZ G w) - l) * z w) ≤
      (2 * h - 1) ^ 2 * (2 * sZ G w - dZ G w - l) := by
    have h1 := mul_le_mul_of_nonneg_left hsub (by positivity : 0 ≤ 4 * h * (2 * h - 1))
    have h2 := mul_le_mul_of_nonneg_left hb2 hc.le
    have h4 := mul_le_mul_of_nonneg_left hlv (by positivity : 0 ≤ 4 * h)
    linarith
  refine ⟨hwR, hdq w, hS1, ?_, (hzω w hw).trans (om_le1 _ _), ?_⟩
  · have h1 := hE u w huw
    have hu0 : (0 : ℝ) < dZ G u := by linarith
    have e : (sZ G w : ℝ) * ((sZ G u : ℝ) / dZ G u) = (sZ G u : ℝ) * sZ G w / dZ G u := by ring
    rw [e, div_lt_iff₀ hu0]
    linarith
  · rcases (by omega : l = 0 ∨ 1 ≤ l) with h0 | h1
    · left
      rw [h0] at D1
      have : (2 * h - 1) * ((2 * h - dZ G w) * z w) ≤ (2 * h - 1) * (sZ G w - dZ G w) := by
        push_cast at D1; linarith
      exact le_of_mul_le_mul_left this hc
    · right
      have h1R : (1 : ℝ) ≤ l := by exact_mod_cast h1
      obtain ⟨v, hv⟩ : (leaves G w).Nonempty := by
        rw [← Finset.card_pos]; omega
      have hv' := mem_leaves.1 hv
      have hS2 := leaf_edge hE hv'.2 hv'.1.symm
      -- `z_w ≤ h - 1`
      have hzw : z w ≤ h - 1 := by
        rcases le_total (dZ G w : ℝ) h with hb | hb
        · have := (hzω w hw).trans (om_le1 _ _)
          linarith
        · have f := leafy_z (h := h) (b := dZ G w) (by linarith) (by linarith)
          have hD : 0 < (2 * h - 1) * (2 * h - dZ G w) - l := by
            have : (2 * h - 1) * 1 ≤ (2 * h - 1) * (2 * h - dZ G w) :=
              mul_le_mul_of_nonneg_left (by linarith [hdq w]) hc.le
            linarith [hdq w]
          have h5 : (2 * h - 1) * (sZ G w - dZ G w) ≤
              (2 * h - 1) * (2 * (h - 1) ^ 2 - (dZ G w - 1) ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ hc.le
            unfold Phi at hS2; linarith
          have h6 : 0 ≤ (h - 1) * ((dZ G w : ℝ) - l) := mul_nonneg (by linarith) (by linarith)
          have h7 : ((2 * h - 1) * (2 * h - dZ G w) - l) * z w ≤
              ((2 * h - 1) * (2 * h - dZ G w) - l) * (h - 1) := by linarith
          exact le_of_mul_le_mul_left h7 hD
      have hzw' : 4 * h * z w ≤ (2 * h - 1) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hzw (by linarith : 0 ≤ 4 * h)
        linarith
      refine ⟨hS2, ?_, ?_⟩
      · have h5 := mul_le_mul_of_nonneg_left hzw' hl0
        have h6 : (2 * h - 1) * (4 * h * ((2 * h - dZ G w) * z w)) ≤
            (2 * h - 1) * ((2 * h - 1) * (2 * sZ G w - dZ G w)) := by linarith
        exact le_of_mul_le_mul_left h6 hc
      · rcases (by omega : l = 1 ∨ 2 ≤ l) with h2 | h2
        · left
          rw [h2] at D1 D2
          push_cast at D1 D2
          refine ⟨D1, D2, fun hb => ?_⟩
          -- the neighbours of `w` are `u` and a leaf
          have hb' : dZ G w = 2 := by exact_mod_cast hb
          have hin : inner G w = {u} := by
            have hc1 : (inner G w).card = 1 := by omega
            obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hc1
            rw [ha, Finset.mem_singleton] at hu_in
            rw [ha, hu_in]
          rw [hin, Finset.sum_singleton, h2] at hsumin
          push_cast at hsumin
          linarith
        · right
          have h2R : (2 : ℝ) ≤ l := by exact_mod_cast h2
          refine ⟨?_, ?_⟩
          · have h5 := mul_le_mul_of_nonneg_left hzw' (by linarith : 0 ≤ (l : ℝ) - 2)
            linarith
          · have : 3 ≤ dZ G w := by omega
            exact_mod_cast this

/-- some vertex of degree at least two has a positive entry -/
theorem exists_inner {q : ℝ} (hq : 2 < q) {y : V → ℝ} (hy : SubSol G q y) (hy0 : ∃ v, 0 < y v) :
    ∃ v, 2 ≤ dZ G v ∧ 0 < y v := by
  obtain ⟨v, hv⟩ := hy0
  by_contra hcon
  push Not at hcon
  have hd : ∀ v, 0 < y v → ∃ w, G.Adj v w := by
    intro v hv
    by_contra hno
    push Not at hno
    have h0 : G.neighborFinset v = ∅ := by
      ext w; simp [hno w]
    have h1 : dZ G v = 0 := by rw [← card_eq (G := G) v, h0]; simp
    have h2 := hy.sub v
    rw [h0, Finset.sum_empty, h1] at h2
    push_cast at h2
    nlinarith
  have h1 : ∀ v, 0 < y v → dZ G v = 1 := by
    intro v hv
    obtain ⟨w, hw⟩ := hd v hv
    have h1 := dZ_pos hw
    by_contra hne
    have := hcon v (by omega)
    linarith
  obtain ⟨w, hw⟩ := hd v hv
  have k1 := leaf_sub hy (h1 v hv) hw
  have hwpos : 0 < y w := by nlinarith
  have k2 := leaf_sub hy (h1 w hwpos) hw.symm
  nlinarith

/-- **The case `q ≥ 6`.** -/
theorem no_subSol_large {h : ℝ} (h3 : 3 ≤ h) (hE : EC G h) (hdq : ∀ v, (dZ G v : ℝ) + 1 ≤ 2 * h)
    {y : V → ℝ} (hy : SubSol G (2 * h) y) (hy0 : ∃ v, 0 < y v) : False := by
  have hh0 : 0 < h := by linarith
  have hc : 0 < 2 * h - 1 := by linarith
  obtain ⟨u, z, hu, hzu, hz, hzω⟩ := exists_max hy (P := fun v => 2 ≤ dZ G v)
    (ω := fun v => om h (dZ G v))
    (fun v hv => om_pos (by linarith) (by
      have : (2 : ℝ) ≤ dZ G v := by exact_mod_cast hv
      linarith)) (exists_inner (by linarith) hy hy0)
  have hsplit := card_split (G := G) u
  refine large_false (T := inner G u) (b := dZ G) (S := sZ G) (z := z) (h := h) (x := dZ G u)
    (c := ((leaves G u).card : ℤ)) (N := sZ G u) h3 hu (hdq u) (by positivity) (by omega)
    (sum_inner_dZ u) ?_ ?_ ?_
  · intro h1
    obtain ⟨v, hv⟩ : (leaves G u).Nonempty := by
      rw [← Finset.card_pos]; omega
    have hv' := mem_leaves.1 hv
    exact leaf_edge hE hv'.2 hv'.1.symm
  · intro w hw
    have hw' := mem_inner.1 hw
    exact nbr_data h3 hE hdq hz hzω hw'.1 hu hw'.2
  · have hlv : (2 * h - 1) * ∑ v ∈ leaves G u, z v ≤ (leaves G u).card * z u := by
      rw [Finset.mul_sum]
      calc ∑ v ∈ leaves G u, (2 * h - 1) * z v ≤ ∑ _v ∈ leaves G u, z u :=
            Finset.sum_le_sum fun v hv => leaf_sub hz (mem_leaves.1 hv).2 (mem_leaves.1 hv).1.symm
        _ = (leaves G u).card * z u := by rw [Finset.sum_const, nsmul_eq_mul]
    have hsub := hz.sub u
    rw [sum_split, hzu] at hsub
    rw [hzu] at hlv
    have h1 := mul_le_mul_of_nonneg_left hsub hc.le
    push_cast
    linarith

end Bound44
