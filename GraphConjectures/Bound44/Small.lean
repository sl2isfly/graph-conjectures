import GraphConjectures.Bound44.Local

/-! The case `2 ≤ q ≤ 6`: a finite check with integers.  For `q` in a box `(p₁/1024, p₂/1024]` the
central vertex maximises `y_v / W(d_v)` with integer weights `W(1), …, W(4)`. -/

namespace Bound44

open Finset SimpleGraph Bound46

/-- the weights -/
def wt (w : ℤ × ℤ × ℤ × ℤ) (d : ℤ) : ℤ :=
  if d ≤ 1 then w.1 else if d = 2 then w.2.1 else if d = 3 then w.2.2.1 else w.2.2.2

/-- `2 · 1024² · Φ` for `q = p₂/1024` -/
def phi2 (p2 a b : ℤ) : ℤ :=
  (p2 - 2048) ^ 2 + 2097152 * (a * b - (a - 1) ^ 2 - (b - 1) ^ 2)

/-- slopes for the sum over the neighbours of a neighbour -/
def slopesB (W : ℤ → ℤ) : List ℤ :=
  [W 2 - W 1, W 3 - W 2, W 4 - W 3, (W 3 - W 1) / 2, (W 4 - W 2) / 2, (W 4 - W 1) / 3]

/-- slopes for the sum over the neighbours of the central vertex -/
def slopesA : List ℤ := [0, 396, 502, 578, 691, 750, 1008, 5000]

/-- the check for a neighbour of degree `b` with neighbour degree sum `S`; `R` is the allowed value -/
def chkS (p1 p2 : ℤ) (W : ℤ → ℤ) (dm x b S R : ℤ) : Bool :=
  decide (x * W b * 1024 ≤ R) ||
    (slopesB W).any fun B => (List.range dm.toNat).all fun k =>
      decide (b * (k + 1) * phi2 p2 b (k + 1) ≤ S * (b + (k + 1) - 1) * 2097152) ||
      decide (x * (W x + (b - 1) * (W (k + 1) - B * (k + 1)) + B * (S - x)) * 1048576 ≤
        R * max (p1 - 1024 * b) 1024)

def chkB (p1 p2 : ℤ) (W : ℤ → ℤ) (dm x N β b : ℤ) : Bool :=
  decide (N < x + b - 1) ||
  (List.range ((b - 1) * (dm - 1) + 1).toNat).all fun k =>
    decide (x * b * phi2 p2 x b ≤ (x + b - 1 + k) * N * 2097152) ||
      chkS p1 p2 W dm x b (x + b - 1 + k) ((p1 - 1024 * x) * W x + β * 1024 * (x * b - N))

def chkN (p1 p2 : ℤ) (W : ℤ → ℤ) (dm x N : ℤ) : Bool :=
  slopesA.any fun β => (List.range dm.toNat).all fun k => chkB p1 p2 W dm x N β (k + 1)

def chkBox (p1 p2 : ℤ) (W : ℤ → ℤ) : Bool :=
  let dm := (p2 - 1024) / 1024
  decide (0 < W 1 ∧ 0 < W 2 ∧ 0 < W 3 ∧ 0 < W 4) &&
  (List.range dm.toNat).all fun i =>
    (List.range ((i + 1) * dm - (i + 1) + 1).toNat).all fun j =>
      chkN p1 p2 W dm (i + 1) (i + 1 + j)

def boxes : List (ℤ × ℤ × (ℤ × ℤ × ℤ × ℤ)) :=
  [(2047, 2048, (60, 600, 1704, 486)), (2048, 3072, (60, 600, 1704, 486)),
   (3072, 4096, (42, 600, 492, 4146)), (4096, 4556, (912, 600, 2124, 1884)),
   (4556, 4944, (156, 600, 1140, 3576)), (4944, 5120, (330, 600, 1536, 2286)),
   (5120, 5231, (384, 600, 1650, 2904)), (5231, 5357, (324, 600, 1128, 5274)),
   (5357, 5595, (102, 600, 1254, 708)), (5595, 5879, (186, 600, 1284, 84)),
   (5879, 6063, (162, 600, 1230, 1770)), (6063, 6144, (168, 600, 1218, 1920))]

set_option maxRecDepth 100000 in
/-- The finite check, evaluated by the Lean kernel (no `native_decide`). -/
theorem boxes_ok : (boxes.all fun t => chkBox t.1 t.2.1 (wt t.2.2)) = true := by decide +kernel

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- the integer form of the edge condition -/
theorem edge_int {q : ℝ} {p2 : ℤ} (hE : EC G (q / 2)) (hq2 : 2 ≤ q) (h2 : q ≤ (p2 : ℝ) / 1024)
    {i j : V} (hij : G.Adj i j) :
    sZ G i * sZ G j * 2097152 < dZ G i * dZ G j * phi2 p2 (dZ G i) (dZ G j) := by
  have h1 := hE i j hij
  have hi : (1 : ℝ) ≤ dZ G i := by exact_mod_cast dZ_pos hij
  have hj : (1 : ℝ) ≤ dZ G j := by exact_mod_cast dZ_pos hij.symm
  have hp : 2097152 * Phi (q / 2) (dZ G i) (dZ G j) ≤ (phi2 p2 (dZ G i) (dZ G j) : ℝ) := by
    unfold Phi phi2
    push_cast
    have h3 : 1024 * q ≤ p2 := by linarith
    have h4 : (1024 * q - 2048) ^ 2 ≤ ((p2 : ℝ) - 2048) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith
  have h5 := mul_le_mul_of_nonneg_left hp (by positivity : (0 : ℝ) ≤ dZ G i * dZ G j)
  have h6 : (sZ G i : ℝ) * sZ G j * 2097152 <
      dZ G i * dZ G j * (phi2 p2 (dZ G i) (dZ G j) : ℝ) := by linarith
  exact_mod_cast h6

theorem chkS_sound {p1 p2 dm R : ℤ} {W : ℤ → ℤ} {q : ℝ} (hE : EC G (q / 2)) (hq2 : 2 ≤ q)
    (h1 : (p1 : ℝ) / 1024 < q) (h2 : q ≤ (p2 : ℝ) / 1024) (hdm : ∀ v, dZ G v ≤ dm)
    (hdq : ∀ v, (dZ G v : ℝ) + 1 ≤ q) {z : V → ℝ} (hz : SubSol G q z)
    (hzW : ∀ v, 1 ≤ dZ G v → z v ≤ W (dZ G v)) {u w : V} (huw : G.Adj u w)
    (hc : chkS p1 p2 W dm (dZ G u) (dZ G w) (sZ G w) R = true) :
    (dZ G u : ℝ) * z w * 1024 ≤ R := by
  have hu1 := dZ_pos huw
  have hw1 := dZ_pos huw.symm
  have hu1R : (1 : ℝ) ≤ dZ G u := by exact_mod_cast hu1
  have hzw := hz.nonneg w
  unfold chkS at hc
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.all_eq_true,
    List.mem_range] at hc
  rcases hc with hc | ⟨B, -, hB⟩
  · have h3 : (dZ G u : ℝ) * W (dZ G w) * 1024 ≤ R := by exact_mod_cast hc
    have h4 := mul_le_mul_of_nonneg_left (hzW w hw1) (by linarith : (0 : ℝ) ≤ dZ G u)
    linarith
  · set b := dZ G w with hb
    set S := sZ G w with hS
    set x := dZ G u with hx
    set m : ℤ := max (p1 - 1024 * b) 1024 with hm
    have hS0 : 0 ≤ S := by have := sZ_ge huw; omega
    -- the inequality for every neighbour of `w`
    have hv : ∀ v ∈ G.neighborFinset w,
        x * (W x + (b - 1) * (W (dZ G v) - B * dZ G v) + B * (S - x)) * 1048576 ≤ R * m := by
      intro v hv
      have hwv := (G.mem_neighborFinset w v).1 hv
      have hv1 := dZ_pos hwv.symm
      have hv2 := hdm v
      have h5 := hB (dZ G v - 1).toNat (by omega)
      rw [show (((dZ G v - 1).toNat : ℤ) + 1) = dZ G v by omega] at h5
      rcases h5 with h5 | h5
      · exfalso
        have h6 := edge_int hE hq2 h2 hwv
        have h7 := sZ_ge hwv
        rw [← hb, ← hS] at h6
        have h8 : S * (b + dZ G v - 1) ≤ S * sZ G v := mul_le_mul_of_nonneg_left (by omega) hS0
        linarith
      · exact h5
    have hu_in : u ∈ G.neighborFinset w := (G.mem_neighborFinset w u).2 huw.symm
    -- the sum of the weights of the neighbours of `w`
    have hG : x * (∑ v ∈ G.neighborFinset w, W (dZ G v)) * 1048576 ≤ R * m := by
      rcases (by omega : b = 1 ∨ 2 ≤ b) with hb1 | hb2
      · have hSx : S = x := by rw [hS, leaf_sZ hb1 huw.symm]
        have h5 := hv u hu_in
        rw [leaf_nbr hb1 huw.symm, Finset.sum_singleton]
        rw [← hx, hb1, hSx] at h5
        linarith
      · have h5 : ∑ v ∈ (G.neighborFinset w).erase u,
            x * (W x + (b - 1) * (W (dZ G v) - B * dZ G v) + B * (S - x)) * 1048576 ≤
            ∑ _v ∈ (G.neighborFinset w).erase u, R * m :=
          Finset.sum_le_sum fun v hv' => hv v (Finset.mem_of_mem_erase hv')
        have hcard : (((G.neighborFinset w).erase u).card : ℤ) = b - 1 := by
          have := Finset.card_erase_add_one hu_in
          have h3 := card_eq (G := G) w
          omega
        have hsum : ∑ v ∈ (G.neighborFinset w).erase u, dZ G v = S - x := by
          have := sZ_split huw
          rw [← hS, ← hx] at this
          linarith
        have hGs : ∑ v ∈ G.neighborFinset w, W (dZ G v) =
            W x + ∑ v ∈ (G.neighborFinset w).erase u, W (dZ G v) := by
          rw [Finset.add_sum_erase _ (fun v => W (dZ G v)) hu_in]
        have e : ∑ v ∈ (G.neighborFinset w).erase u,
            x * (W x + (b - 1) * (W (dZ G v) - B * dZ G v) + B * (S - x)) * 1048576 =
            (b - 1) * (x * (∑ v ∈ G.neighborFinset w, W (dZ G v)) * 1048576) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_const, Finset.sum_const, ← Finset.mul_sum, Finset.sum_sub_distrib,
            ← Finset.mul_sum, hsum, hGs, nsmul_eq_mul, nsmul_eq_mul, hcard]
          ring
        rw [e, Finset.sum_const, nsmul_eq_mul, hcard] at h5
        exact le_of_mul_le_mul_left h5 (by omega)
    have hGR : (x : ℝ) * (∑ v ∈ G.neighborFinset w, (W (dZ G v) : ℝ)) * 1048576 ≤ R * m := by
      exact_mod_cast hG
    have hsub := hz.sub w
    have h6 : ∑ v ∈ G.neighborFinset w, z v ≤ ∑ v ∈ G.neighborFinset w, (W (dZ G v) : ℝ) :=
      Finset.sum_le_sum fun v hv' => hzW v (dZ_pos ((G.mem_neighborFinset w v).1 hv').symm)
    have hmR : (m : ℝ) ≤ 1024 * (q - b) := by
      rw [hm]; push_cast
      exact max_le (by linarith) (by linarith [hdq w])
    have hm0 : (0 : ℝ) < m := by
      have : 1024 ≤ m := le_max_right _ _
      have : (1024 : ℝ) ≤ m := by exact_mod_cast this
      linarith
    have h7 := mul_le_mul_of_nonneg_right hmR hzw
    have h8 := mul_le_mul_of_nonneg_left (h7.trans (by linarith :
      1024 * (q - b) * z w ≤ 1024 * ∑ v ∈ G.neighborFinset w, (W (dZ G v) : ℝ)))
      (by linarith : (0 : ℝ) ≤ 1024 * x)
    have h9 : (m : ℝ) * ((x : ℝ) * z w * 1024) ≤ m * R := by linarith
    exact le_of_mul_le_mul_left h9 hm0

theorem wt_pos {w : ℤ × ℤ × ℤ × ℤ} (h : 0 < wt w 1 ∧ 0 < wt w 2 ∧ 0 < wt w 3 ∧ 0 < wt w 4) (d : ℤ) :
    0 < wt w d := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [wt] at h1 h2 h3 h4 ⊢
  norm_num at h1 h2 h3 h4
  split_ifs <;> assumption

theorem box_false {p1 p2 : ℤ} {w : ℤ × ℤ × ℤ × ℤ} (hc : chkBox p1 p2 (wt w) = true) {q : ℝ}
    (h1 : (p1 : ℝ) / 1024 < q) (h2 : q ≤ (p2 : ℝ) / 1024) (hq2 : 2 ≤ q) (hE : EC G (q / 2))
    (hdq : ∀ v, (dZ G v : ℝ) + 1 ≤ q) {y : V → ℝ} (hy : SubSol G q y) (hy0 : ∃ v, 0 < y v) :
    False := by
  unfold chkBox at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc
  obtain ⟨hpos, hc⟩ := hc
  have hW := wt_pos hpos
  set W := wt w
  have hne : ∃ v, 1 ≤ dZ G v ∧ 0 < y v := by
    obtain ⟨v, hv⟩ := hy0
    refine ⟨v, ?_, hv⟩
    by_contra hcon
    have h0 : dZ G v = 0 := by
      have : 0 ≤ dZ G v := by unfold dZ; positivity
      omega
    have h3 : G.neighborFinset v = ∅ := by
      rw [← Finset.card_eq_zero]
      have := card_eq (G := G) v
      omega
    have h4 := hy.sub v
    rw [h3, Finset.sum_empty, h0] at h4
    push_cast at h4
    nlinarith
  obtain ⟨u, z, hu, hzu, hz, hzW⟩ := exists_max hy (P := fun v => 1 ≤ dZ G v)
    (ω := fun v => (W (dZ G v) : ℝ)) (fun v _ => by exact_mod_cast hW _) hne
  set dm : ℤ := (p2 - 1024) / 1024 with hdm
  have hdmv : ∀ v, dZ G v ≤ dm := by
    intro v
    rw [hdm, Int.le_ediv_iff_mul_le (by norm_num)]
    have h3 := hdq v
    have h4 : ((dZ G v * 1024 : ℤ) : ℝ) ≤ ((p2 - 1024 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast h4
  set x := dZ G u with hx
  set N := sZ G u with hN
  have huR : (1 : ℝ) ≤ x := by exact_mod_cast hu
  have hnb : ∀ v ∈ G.neighborFinset u, G.Adj u v := fun v hv => (G.mem_neighborFinset u v).1 hv
  have hN1 : x ≤ N := by
    rw [hN, hx, ← card_eq (G := G) u]
    calc ((G.neighborFinset u).card : ℤ) = ∑ _v ∈ G.neighborFinset u, (1 : ℤ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun v hv => dZ_pos (hnb v hv).symm
  have hN2 : N ≤ x * dm := by
    rw [hN, hx, ← card_eq (G := G) u]
    calc sZ G u ≤ ∑ _v ∈ G.neighborFinset u, dm := Finset.sum_le_sum fun v _ => hdmv v
      _ = _ := by simp
  have hxdm : x ≤ dm := hdmv u
  -- the check for this vertex
  have hk := hc (x - 1).toNat (by omega) (N - x).toNat (by
    rw [show (((x - 1).toNat : ℤ) + 1) = x by omega]; omega)
  rw [show (((x - 1).toNat : ℤ) + 1) = x by omega, show x + ((N - x).toNat : ℤ) = N by omega] at hk
  unfold chkN at hk
  simp only [List.any_eq_true, List.all_eq_true, List.mem_range] at hk
  obtain ⟨β, -, hβ⟩ := hk
  have hall : ∀ v ∈ G.neighborFinset u, (x : ℝ) * z v * 1024 ≤
      ((p1 : ℝ) - 1024 * x) * W x + β * 1024 * (x * dZ G v - N) := by
    intro v hv
    have huv := hnb v hv
    have hv1 := dZ_pos huv.symm
    have h5 := hβ (dZ G v - 1).toNat (by have := hdmv v; omega)
    rw [show (((dZ G v - 1).toNat : ℤ) + 1) = dZ G v by omega] at h5
    unfold chkB at h5
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h5
    have h6 := sZ_ge huv.symm
    have h7 := sZ_ge huv
    have h8 := sZ_le hdmv huv
    rw [← hx] at h7 h8 h6
    rw [← hN] at h6
    rcases h5 with h5 | h5
    · exfalso; omega
    · have h9 := h5 (sZ G v - (x + dZ G v - 1)).toNat (by
        have : x + (dZ G v - 1) * dm - (x + dZ G v - 1) + 1 = (dZ G v - 1) * (dm - 1) + 1 := by ring
        omega)
      rw [show x + dZ G v - 1 + ((sZ G v - (x + dZ G v - 1)).toNat : ℤ) = sZ G v by omega] at h9
      rcases h9 with h9 | h9
      · exfalso
        have h10 := edge_int hE hq2 h2 huv
        rw [← hx, ← hN] at h10
        linarith
      · have h10 := chkS_sound hE hq2 h1 h2 hdmv hdq hz hzW huv h9
        push_cast at h10
        exact h10
  have hs := Finset.sum_le_sum hall
  have hcardR : ((G.neighborFinset u).card : ℝ) = x := by
    have := card_eq (G := G) u
    exact_mod_cast this
  have hNR : ∑ v ∈ G.neighborFinset u, (dZ G v : ℝ) = N := by rw [hN]; unfold sZ; push_cast; rfl
  rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hNR, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul, hcardR] at hs
  have hs2 : (x : ℝ) * ((∑ v ∈ G.neighborFinset u, z v) * 1024) ≤
      x * (((p1 : ℝ) - 1024 * x) * W x) := by linarith
  have hs3 := le_of_mul_le_mul_left hs2 (by linarith)
  have hsub := hz.sub u
  rw [hzu, ← hx] at hsub
  have hWx : (0 : ℝ) < W x := by exact_mod_cast hW x
  have h11 : ((p1 : ℝ) - 1024 * x) * W x < (1024 * q - 1024 * x) * W x :=
    mul_lt_mul_of_pos_right (by linarith) hWx
  linarith

/-- **The case `2 ≤ q ≤ 6`.** -/
theorem no_subSol_small {q : ℝ} (hq2 : 2 ≤ q) (hq6 : q ≤ 6) (hE : EC G (q / 2))
    (hdq : ∀ v, (dZ G v : ℝ) + 1 ≤ q) {y : V → ℝ} (hy : SubSol G q y) (hy0 : ∃ v, 0 < y v) :
    False := by
  have h := boxes_ok
  simp only [boxes, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ := h
  rcases le_or_gt q (2048 / 1024) with g1 | g1
  · exact box_false c1 (by push_cast; linarith) (by push_cast; linarith) hq2 hE hdq hy hy0
  rcases le_or_gt q (3072 / 1024) with g2 | g2
  · exact box_false c2 (by push_cast; linarith) (by push_cast; linarith) hq2 hE hdq hy hy0
  rcases le_or_gt q (4096 / 1024) with g3 | g3
  · exact box_false c3 (by push_cast; linarith) (by push_cast; linarith) hq2 hE hdq hy hy0
  rcases le_or_gt q (4556 / 1024) with g4 | g4
  · exact box_false c4 (by push_cast; linarith) (by push_cast; linarith) hq2 hE hdq hy hy0
  rcases le_or_gt q (4944 / 1024) with g5 | g5
  · exact box_false c5 (by push_cast; linarith) (by push_cast; linarith) hq2 hE hdq hy hy0
  rcases le_or_gt q (5120 / 1024) with g6 | g6
  · exact box_false c6 (by push_cast; linarith) (by push_cast; linarith) hq2 hE hdq hy hy0
  rcases le_or_gt q (5231 / 1024) with g7 | g7
  · exact box_false c7 (by push_cast; linarith) (by push_cast; linarith) hq2 hE hdq hy hy0
  rcases le_or_gt q (5357 / 1024) with g8 | g8
  · exact box_false c8 (by push_cast; linarith) (by push_cast; linarith) hq2 hE hdq hy hy0
  rcases le_or_gt q (5595 / 1024) with g9 | g9
  · exact box_false c9 (by push_cast; linarith) (by push_cast; linarith) hq2 hE hdq hy hy0
  rcases le_or_gt q (5879 / 1024) with g10 | g10
  · exact box_false c10 (by push_cast; linarith) (by push_cast; linarith) hq2 hE hdq hy hy0
  rcases le_or_gt q (6063 / 1024) with g11 | g11
  · exact box_false c11 (by push_cast; linarith) (by push_cast; linarith) hq2 hE hdq hy hy0
  · exact box_false c12 (by push_cast; linarith) (by push_cast; linarith) hq2 hE hdq hy hy0

end Bound44
