import GraphConjectures.Basic

/-!
# A counterexample to row 36 of Table 1 in Cazenave's list of machine-made conjectures

The conjecture: for every connected graph `rad(G) ≤ max_v (R(G) + ((τ_v)^{1/2})^{1/4})`, where `R` is the
Randić index and `τ_v = d_v/(n - d_v)`.  It fails for the path with `681 837 570` vertices (and for every
longer path with an even number of vertices).
-/

open Finset SimpleGraph

namespace Row36

theorem walk_bound {n : ℕ} {u v : Fin n} (w : (pathGraph n).Walk u v) :
    (v : ℕ) ≤ u + w.length ∧ (u : ℕ) ≤ v + w.length := by
  induction w with
  | nil => simp
  | cons h p ih =>
    rw [pathGraph_adj] at h
    simp only [Walk.length_cons]
    omega

theorem edist_ge {n : ℕ} (u v : Fin n) {k : ℕ} (h : k ≤ (v : ℕ) - u ∨ k ≤ (u : ℕ) - v) :
    (k : ℕ∞) ≤ (pathGraph n).edist u v := by
  unfold SimpleGraph.edist
  refine le_iInf fun w => ?_
  have := walk_bound w
  exact_mod_cast (by omega : k ≤ w.length)

theorem radius_ge (m : ℕ) (hm : 1 ≤ m) : (m : ℕ∞) ≤ (pathGraph (2 * m)).radius := by
  unfold SimpleGraph.radius
  refine le_iInf fun u => ?_
  by_cases hu : (u : ℕ) < m
  · refine le_trans (edist_ge u ⟨2 * m - 1, by omega⟩ (Or.inl ?_)) edist_le_eccent
    simp only; omega
  · refine le_trans (edist_ge u ⟨0, by omega⟩ (Or.inr ?_)) edist_le_eccent
    simp only; omega

theorem degree_le_two {n : ℕ} (v : Fin n) : (pathGraph n).degree v ≤ 2 := by
  rw [← card_neighborFinset_eq_degree, ← Finset.card_image_of_injective _ Fin.val_injective]
  refine le_trans (Finset.card_le_card (t := {(v : ℕ) - 1, (v : ℕ) + 1}) ?_) Finset.card_le_two
  intro k hk
  simp only [Finset.mem_image, mem_neighborFinset, pathGraph_adj] at hk
  obtain ⟨w, hw, rfl⟩ := hk
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

theorem two_le_degree {n : ℕ} (v : Fin n) (h0 : 0 < (v : ℕ)) (h1 : (v : ℕ) + 1 < n) :
    2 ≤ (pathGraph n).degree v := by
  rw [← card_neighborFinset_eq_degree]
  have : ({⟨(v : ℕ) - 1, by omega⟩, ⟨(v : ℕ) + 1, h1⟩} : Finset (Fin n)) ⊆ (pathGraph n).neighborFinset v := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [mem_neighborFinset, pathGraph_adj]
    rcases hw with rfl | rfl
    · exact Or.inr (Nat.sub_add_cancel h0)
    · exact Or.inl rfl
  refine le_trans (le_of_eq ?_) (Finset.card_le_card this)
  rw [Finset.card_pair]
  simp only [ne_eq, Fin.mk.injEq]; omega

theorem one_le_degree {n : ℕ} (hn : 2 ≤ n) (v : Fin n) : 1 ≤ (pathGraph n).degree v := by
  have : 0 < (pathGraph n).degree v := by
    rw [degree_pos_iff_exists_adj]
    have hv := v.2
    by_cases h : (v : ℕ) + 1 < n
    · exact ⟨⟨v + 1, h⟩, by rw [pathGraph_adj]; simp⟩
    · exact ⟨⟨v - 1, by omega⟩, by rw [pathGraph_adj]; simp only; omega⟩
  exact this

/-- `R(P_n) ≤ (n-3)/2 + √2` (in fact equality holds). -/
theorem randic_path_le {n : ℕ} (hn : 4 ≤ n) : randic (pathGraph n) ≤ ((n : ℝ) - 3) / 2 + √2 := by
  classical
  -- the edges are `{i, i+1}`
  let f : Fin (n - 1) → Sym2 (Fin n) := fun i => s(⟨i, by omega⟩, ⟨i + 1, by omega⟩)
  have hsub : (pathGraph n).edgeFinset ⊆ Finset.univ.image f := by
    intro e he
    induction e with
    | _ u v =>
      rw [mem_edgeFinset, mem_edgeSet, pathGraph_adj] at he
      rw [Finset.mem_image]
      rcases he with h | h
      · have e : (⟨(u : ℕ) + 1, by omega⟩ : Fin n) = v := Fin.ext h
        exact ⟨⟨u, by omega⟩, Finset.mem_univ _, by simp only [f, e]⟩
      · have e : (⟨(v : ℕ) + 1, by omega⟩ : Fin n) = u := Fin.ext h
        exact ⟨⟨v, by omega⟩, Finset.mem_univ _, by simp only [f, e, Sym2.eq_swap]⟩
  have h1 : randic (pathGraph n) ≤ ∑ i : Fin (n - 1), randicWeight (pathGraph n) (f i) := by
    unfold randic
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => randicWeight_nonneg _ e) ?_
    exact Finset.sum_image_le_of_nonneg fun e _ => randicWeight_nonneg _ e
  have hs2 : (0 : ℝ) < √2 := by positivity
  have hs2' : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  -- the weight of a single edge
  have h2 : ∀ i : Fin (n - 1), randicWeight (pathGraph n) (f i) ≤
      1 / 2 + ((if (i : ℕ) = 0 then √2 / 2 - 1 / 2 else 0) + (if (i : ℕ) = n - 2 then √2 / 2 - 1 / 2 else 0)) := by
    intro i
    simp only [f, randicWeight_mk]
    have hi := i.2
    set a : ℝ := ((pathGraph n).degree ⟨i, by omega⟩ : ℝ) with ha
    set b : ℝ := ((pathGraph n).degree ⟨i + 1, by omega⟩ : ℝ) with hb
    have ha1 : 1 ≤ a := by rw [ha]; exact_mod_cast one_le_degree (by omega) _
    have hb1 : 1 ≤ b := by rw [hb]; exact_mod_cast one_le_degree (by omega) _
    have hhalf : (1 : ℝ) / √4 = 1 / 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hinv : (1 : ℝ) / √2 = √2 / 2 := by rw [div_eq_div_iff hs2.ne' (by norm_num)]; linarith
    by_cases h0 : (i : ℕ) = 0
    · have hb2 : 2 ≤ b := by
        rw [hb]; exact_mod_cast two_le_degree _ (by simp) (by simp only; omega)
      have : 1 / √(a * b) ≤ 1 / √2 :=
        one_div_le_one_div_of_le hs2 (Real.sqrt_le_sqrt (by nlinarith))
      rw [ite_eq_left h0, ite_eq_right (by omega)]
      linarith
    · have ha2 : 2 ≤ a := by
        rw [ha]; exact_mod_cast two_le_degree _ (by simp only; omega) (by simp only; omega)
      by_cases h3 : (i : ℕ) = n - 2
      · have : 1 / √(a * b) ≤ 1 / √2 :=
          one_div_le_one_div_of_le hs2 (Real.sqrt_le_sqrt (by nlinarith))
        rw [ite_eq_right h0, ite_eq_left h3]
        linarith
      · have hb2 : 2 ≤ b := by
          rw [hb]; exact_mod_cast two_le_degree _ (by simp) (by simp only; omega)
        have : 1 / √(a * b) ≤ 1 / √4 :=
          one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt (by nlinarith))
        rw [ite_eq_right h0, ite_eq_right h3]
        linarith
  refine h1.trans ((Finset.sum_le_sum fun i _ => h2 i).trans (le_of_eq ?_))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have e1 : ∑ i : Fin (n - 1), (if (i : ℕ) = 0 then √2 / 2 - 1 / 2 else (0 : ℝ)) = √2 / 2 - 1 / 2 := by
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (n - 1))]
    · simp
    · intro j _ hj
      rw [ite_eq_right]; intro h; exact hj (Fin.ext h)
    · simp
  have e2 : ∑ i : Fin (n - 1), (if (i : ℕ) = n - 2 then √2 / 2 - 1 / 2 else (0 : ℝ)) = √2 / 2 - 1 / 2 := by
    rw [Finset.sum_eq_single (⟨n - 2, by omega⟩ : Fin (n - 1))]
    · simp
    · intro j _ hj
      rw [ite_eq_right]; intro h; exact hj (Fin.ext h)
    · simp
  rw [e1, e2]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Nat.cast_sub (by omega)]
  push_cast; ring

/-- The numerical heart: `(2/(2m-2))^{1/8} < 3/2 - √2` as soon as `m ≥ 340 918 785`. -/
theorem numeric {m : ℕ} (hm : 340918785 ≤ m) {t : ℝ} (ht : t ≤ 1 / ((m : ℝ) - 1)) :
    (√t) ^ ((1 : ℝ) / 4) < 3 / 2 - √2 := by
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 ≤ √2 := Real.sqrt_nonneg _
  have hs1 : √2 < 3 / 2 := by nlinarith
  have ha : 0 < 3 / 2 - √2 := by linarith
  have hmR : (340918785 : ℝ) ≤ m := by exact_mod_cast hm
  -- `(3/2 - √2)^8 = (665857 - 470832 √2)/256`
  have h8 : (3 / 2 - √2) ^ 8 = (665857 - 470832 * √2) / 256 := by
    have h2 : (3 / 2 - √2) ^ 2 = 17 / 4 - 3 * √2 := by nlinarith
    have h4 : (3 / 2 - √2) ^ 4 = 577 / 16 - 51 / 2 * √2 := by
      calc (3 / 2 - √2) ^ 4 = ((3 / 2 - √2) ^ 2) ^ 2 := by ring
        _ = _ := by rw [h2]; nlinarith
    calc (3 / 2 - √2) ^ 8 = ((3 / 2 - √2) ^ 4) ^ 2 := by ring
      _ = _ := by rw [h4]; nlinarith
  have hlt : √2 < (665857 - 256 / 340918784) / 470832 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h9 : t < (3 / 2 - √2) ^ 8 := by
    refine lt_of_le_of_lt ht ?_
    rw [h8]
    have h1 : 1 / ((m : ℝ) - 1) ≤ 1 / 340918784 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h2 : (1 : ℝ) / 340918784 < (665857 - 470832 * √2) / 256 := by
      have := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 470832)).1 hlt
      linarith
    linarith
  have h10 : √t < (3 / 2 - √2) ^ 4 := by
    rw [Real.sqrt_lt' (by positivity)]
    calc t < (3 / 2 - √2) ^ 8 := h9
      _ = ((3 / 2 - √2) ^ 4) ^ 2 := by ring
  calc (√t) ^ ((1 : ℝ) / 4) < ((3 / 2 - √2) ^ 4) ^ ((1 : ℝ) / 4) :=
        Real.rpow_lt_rpow (Real.sqrt_nonneg _) h10 (by norm_num)
    _ = 3 / 2 - √2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]
        norm_num

/-- **Counterexample to row 36.**  For `m ≥ 340 918 785` the path with `2 m` vertices is connected and
`R + (√τ_v)^{1/4} < rad` for every vertex `v`. -/
theorem counterexample {m : ℕ} (hm : 340918785 ≤ m) :
    (pathGraph (2 * m)).Connected ∧ ∀ v : Fin (2 * m),
      randic (pathGraph (2 * m)) + (√(temperature (pathGraph (2 * m)) v)) ^ ((1 : ℝ) / 4) <
        ((pathGraph (2 * m)).radius.toNat : ℝ) := by
  have hconn : (pathGraph (2 * m)).Connected := connected_pathGraph.2 (by omega)
  refine ⟨hconn, fun v => ?_⟩
  have : Nonempty (Fin (2 * m)) := ⟨⟨0, by omega⟩⟩
  have hmR : (340918785 : ℝ) ≤ m := by exact_mod_cast hm
  have hrad : (m : ℝ) ≤ ((pathGraph (2 * m)).radius.toNat : ℝ) := by
    have h1 := radius_ge m (by omega)
    have h2 : (pathGraph (2 * m)).radius ≠ ⊤ := radius_ne_top_iff.2 hconn
    have h3 := ENat.toNat_le_toNat h1 h2
    rw [ENat.toNat_natCast] at h3
    exact_mod_cast h3
  have hR := randic_path_le (n := 2 * m) (by omega)
  have hd : ((pathGraph (2 * m)).degree v : ℝ) ≤ 2 := by exact_mod_cast degree_le_two v
  have hd0 : (0 : ℝ) ≤ (pathGraph (2 * m)).degree v := Nat.cast_nonneg _
  have hτ : temperature (pathGraph (2 * m)) v ≤ 1 / ((m : ℝ) - 1) := by
    unfold temperature
    rw [Fintype.card_fin, div_le_div_iff₀ (by push_cast; linarith) (by linarith)]
    push_cast; nlinarith
  have h := numeric hm hτ
  push_cast at hR
  linarith

/-- The conjecture itself is false. -/
theorem row36_false :
    ¬ ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], 2 ≤ n → G.Connected →
      ∃ v, (G.radius.toNat : ℝ) ≤ randic G + (√(temperature G v)) ^ ((1 : ℝ) / 4) := by
  intro h
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 340918785 ≤ m := ⟨_, le_rfl⟩
  obtain ⟨hc, hlt⟩ := counterexample hm
  obtain ⟨v, hv⟩ := h (2 * m) (pathGraph (2 * m)) (by omega) hc
  exact absurd hv (not_le.2 (hlt v))

#print axioms row36_false

end Row36
