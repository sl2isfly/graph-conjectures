import GraphConjectures.LambdaTwo.TwoCliques

/-!
# Graphs `H` that are unions of at most two cliques
-/

open Finset

namespace LambdaTwo

variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → ℝ}

theorem det_real {a c l : ℝ} (ha : 1 ≤ a) (hc : 1 ≤ c) (_hl : 0 < l)
    (hF : ∀ s r : ℝ, 0 ≤ (l + 1) * (a * (a - l)) * s ^ 2 + 2 * (a * c) * (s * r) + (l + 1) * (c * (c - l)) * r ^ 2) :
    l ≤ a ∧ l ≤ c ∧ a * c ≤ (l + 1) ^ 2 * ((a - l) * (c - l)) := by
  have ha0 : 0 < a := by linarith
  have hc0 : 0 < c := by linarith
  have hac : 0 < a * c := by positivity
  have h1 : 0 ≤ (l + 1) * (a * (a - l)) := by have := hF 1 0; linarith
  have h2 : 0 ≤ (l + 1) * (c * (c - l)) := by have := hF 0 1; linarith
  have h3 : 0 ≤ a - l := by
    by_contra h; push Not at h
    have : (l + 1) * (a * (a - l)) < 0 := mul_neg_of_pos_of_neg (by linarith) (mul_neg_of_pos_of_neg ha0 h)
    linarith
  have h4 : 0 ≤ c - l := by
    by_contra h; push Not at h
    have : (l + 1) * (c * (c - l)) < 0 := mul_neg_of_pos_of_neg (by linarith) (mul_neg_of_pos_of_neg hc0 h)
    linarith
  refine ⟨by linarith, by linarith, ?_⟩
  set p := (l + 1) * (a * (a - l)) with hp
  set q := (l + 1) * (c * (c - l)) with hq
  have h5 : (a * c) ^ 2 ≤ p * q := by
    rcases h1.lt_or_eq with h6 | h6
    · have := hF (a * c) (-p)
      have h7 : 0 ≤ p * (p * q - (a * c) ^ 2) := by linarith
      have := (mul_nonneg_iff_of_pos_left h6).1 h7
      linarith
    · exfalso
      have := hF (-(q + 1) / (a * c)) 1
      rw [← h6] at this
      have h7 : 2 * (a * c) * (-(q + 1) / (a * c) * 1) = -2 * (q + 1) := by field_simp
      rw [h7] at this
      linarith
  have h6 : p * q = a * c * ((l + 1) ^ 2 * ((a - l) * (c - l))) := by rw [hp, hq]; ring
  rw [h6, pow_two] at h5
  exact le_of_mul_le_mul_left h5 hac

theorem two_cliques (h : IsAdj A) (ht : Trans A) (hn : ¬ HasTriple A) [Nonempty V] {l : ℝ} (hl : 0 < l) (h2 : TwoDim A l) :
    l + √2 ≤ RH A := by
  obtain ⟨p⟩ := ‹Nonempty V›
  -- the indicator function of the first clique
  obtain ⟨χ, hχ⟩ : ∃ χ : V → ℝ, ∀ v, χ v = if v = p ∨ A p v = 1 then 1 else 0 := ⟨_, fun _ => rfl⟩
  have h01 : ∀ v, χ v = 0 ∨ χ v = 1 := fun v => by rw [hχ]; split_ifs <;> simp
  have hχp : χ p = 1 := by rw [hχ]; simp
  have hp1 : ∀ v, A p v + dl p v = χ v := fun v => by
    rw [hχ, dl]
    by_cases h1 : v = p
    · simp [h1, h.diag]
    · rcases h.zero_or_one p v with h3 | h3 <;> simp [h1, h3]
  have c1 : ∀ v, χ v = 1 → ∀ w, A v w + dl v w = χ w := fun v hv w => by
    rw [hχ] at hv
    split_ifs at hv with h1
    · rcases h1 with h1 | h1
      · rw [h1]; exact hp1 w
      · rw [← hp1 w, h.closed_eq ht h1 w]
    · norm_num at hv
  have c2 : ∀ v, χ v = 0 → ∀ w, A v w + dl v w = 1 - χ w := fun v hv w => by
    have h1 : v ≠ p ∧ A p v = 0 := by
      rw [hχ] at hv
      split_ifs at hv with h1
      · norm_num at hv
      · push Not at h1
        exact ⟨h1.1, (h.zero_or_one p v).resolve_right h1.2⟩
    by_cases hvw : w = v
    · subst hvw; rw [hv, h.diag, dl]; simp
    have e1 : dl v w = 0 := by simp [dl, hvw]
    rw [e1, add_zero]
    rcases h01 w with hw | hw
    · rw [hw, sub_zero]
      have h3 : w ≠ p ∧ A p w = 0 := by
        rw [hχ] at hw
        split_ifs at hw with h1
        · norm_num at hw
        · push Not at h1
          exact ⟨h1.1, (h.zero_or_one p w).resolve_right h1.2⟩
      refine (h.zero_or_one v w).resolve_left fun h4 => hn ⟨p, v, w, h1.1.symm, Ne.symm hvw, h3.1.symm, h1.2, h4, h3.2⟩
    · rw [hw, sub_self]
      refine (h.zero_or_one v w).resolve_right fun h4 => ?_
      have h5 : A w v + dl w v = χ v := c1 w hw v
      rw [hv, h.symm w v, h4, dl, ite_eq_right (Ne.symm hvw)] at h5
      norm_num at h5
  have cA : ∀ v w, A v w = χ v * χ w + (1 - χ v) * (1 - χ w) - dl v w := fun v w => by
    rcases h01 v with hv | hv
    · have := c2 v hv w; rw [hv]; linarith
    · have := c1 v hv w; rw [hv]; linarith
  set a := ∑ v, χ v with ha
  set c := ∑ v, (1 - χ v) with hc
  have hN : (Fintype.card V : ℝ) = a + c := by
    rw [ha, hc, ← Finset.sum_add_distrib]; simp
  have hdg : ∀ v, dg A v = χ v * a + (1 - χ v) * c := fun v => by
    have h3 : dg A v = ∑ u, (A v u + dl v u) := by
      rw [Finset.sum_add_distrib, dg]; simp [dl, add_comm]
    rw [h3, ha, hc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => by rw [cA]; ring
  have hform : ∀ x : V → ℝ, form A x = (∑ v, χ v * x v) ^ 2 + (∑ v, (1 - χ v) * x v) ^ 2 - ∑ v, x v ^ 2 := fun x => by
    have h3 : ∀ v, ∑ w, x v * A v w * x w = χ v * x v * ∑ w, χ w * x w + (1 - χ v) * x v * ∑ w, (1 - χ w) * x w - x v ^ 2 := by
      intro v
      have h4 : x v ^ 2 = ∑ w, dl v w * (x v * x w) := by rw [sum_dl v fun w => x v * x w]; ring
      rw [h4, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun w _ => by rw [cA]; ring
    rw [form, Finset.sum_congr rfl fun v _ => h3 v, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.sum_mul]
    ring
  have ha1 : 1 ≤ a := by
    rw [ha, ← hχp]
    exact Finset.single_le_sum (fun v _ => by rcases h01 v with h3 | h3 <;> rw [h3]; norm_num) (mem_univ p)
  obtain ⟨X, hX, hXi⟩ := h2
  -- the sums over the two cliques can be prescribed
  have hsurj : ∀ s r : ℝ, ∃ x : V → ℝ, ∑ v, χ v * x v = s ∧ ∑ v, (1 - χ v) * x v = r ∧
      l * ∑ v, x v ^ 2 ≤ form (fun v w => A v w + 1 / l) x := by
    let T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun b => ![∑ v, χ v * ∑ j, b j * X j v, ∑ v, (1 - χ v) * ∑ j, b j * X j v]
        map_add' := fun b b' => by
          ext i
          fin_cases i <;> simp [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
        map_smul' := fun t b => by
          have e : ∀ f : V → ℝ, ∑ v, f v * ∑ j, (t • b) j * X j v = t * ∑ v, f v * ∑ j, b j * X j v := fun f => by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
          ext i
          fin_cases i
          · exact e χ
          · exact e fun v => 1 - χ v }
    have hT : Function.Injective T := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro b hb
      have hb' := LinearMap.mem_ker.1 hb
      have e0 : ∑ v, χ v * ∑ j, b j * X j v = 0 := congrFun hb' 0
      have e1 : ∑ v, (1 - χ v) * ∑ j, b j * X j v = 0 := congrFun hb' 1
      refine hXi b ?_
      have h3 := hX b
      rw [form_add, hform, e0, e1] at h3
      have h4 : ∑ v, ∑ j, b j * X j v = 0 := by
        have : ∀ v, ∑ j, b j * X j v = χ v * ∑ j, b j * X j v + (1 - χ v) * ∑ j, b j * X j v := fun v => by ring
        rw [Finset.sum_congr rfl fun v _ => this v, Finset.sum_add_distrib, e0, e1, add_zero]
      rw [h4] at h3
      have h5 : ∑ v, (∑ j, b j * X j v) ^ 2 = 0 := by
        have h6 : 0 ≤ ∑ v, (∑ j, b j * X j v) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
        nlinarith
      intro v
      exact pow_eq_zero_iff two_ne_zero |>.1 ((Finset.sum_eq_zero_iff_of_nonneg fun v _ => sq_nonneg _).1 h5 v (mem_univ v))
    intro s r
    obtain ⟨b, hb⟩ := (LinearMap.injective_iff_surjective.1 hT) ![s, r]
    exact ⟨_, congrFun hb 0, congrFun hb 1, hX b⟩
  have hc1 : 1 ≤ c := by
    obtain ⟨x, _, hx, _⟩ := hsurj 0 1
    have : ∃ v, χ v = 0 := by
      by_contra h3
      push Not at h3
      have : ∑ v, (1 - χ v) * x v = 0 := Finset.sum_eq_zero fun v _ => by
        rw [(h01 v).resolve_left (h3 v)]; ring
      rw [this] at hx; norm_num at hx
    obtain ⟨v, hv⟩ := this
    have h3 : 1 - χ v = 1 := by rw [hv]; ring
    have h4 := Finset.single_le_sum (f := fun v => 1 - χ v)
      (fun v _ => by rcases h01 v with h3 | h3 <;> rw [h3] <;> norm_num) (mem_univ v)
    rw [hc]
    exact h3.symm.le.trans h4
  have ha0 : 0 < a := by linarith
  have hc0 : 0 < c := by linarith
  have hF : ∀ s r : ℝ, 0 ≤ (l + 1) * (a * (a - l)) * s ^ 2 + 2 * (a * c) * (s * r) + (l + 1) * (c * (c - l)) * r ^ 2 := by
    intro s r
    obtain ⟨x, hx1, hx2, hx⟩ := hsurj (a * s) (c * r)
    have hx3 : ∑ v, x v = a * s + c * r := by
      rw [← hx1, ← hx2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [form_add, hform, hx1, hx2, hx3] at hx
    have h3 : a * s ^ 2 ≤ ∑ v, χ v * x v ^ 2 := by
      have h4 := Finset.sum_mul_sq_le_sq_mul_sq univ χ fun v => χ v * x v
      have h5 : ∑ v, χ v * (χ v * x v) = a * s := by
        rw [← hx1]; exact Finset.sum_congr rfl fun v _ => by rcases h01 v with h | h <;> rw [h]; ring; ring
      have h6 : ∑ v, χ v ^ 2 = a := Finset.sum_congr rfl fun v _ => by rcases h01 v with h | h <;> rw [h]; ring; ring
      have h7 : ∑ v, (χ v * x v) ^ 2 = ∑ v, χ v * x v ^ 2 :=
        Finset.sum_congr rfl fun v _ => by rcases h01 v with h | h <;> rw [h]; ring; ring
      rw [h5, h6, h7] at h4
      have h8 : a * (a * s ^ 2) ≤ a * ∑ v, χ v * x v ^ 2 := by linarith
      exact le_of_mul_le_mul_left h8 ha0
    have h3' : c * r ^ 2 ≤ ∑ v, (1 - χ v) * x v ^ 2 := by
      have h4 := Finset.sum_mul_sq_le_sq_mul_sq univ (fun v => 1 - χ v) fun v => (1 - χ v) * x v
      have h5 : ∑ v, (1 - χ v) * ((1 - χ v) * x v) = c * r := by
        rw [← hx2]; exact Finset.sum_congr rfl fun v _ => by rcases h01 v with h | h <;> rw [h]; ring; ring
      have h6 : ∑ v, (1 - χ v) ^ 2 = c := Finset.sum_congr rfl fun v _ => by rcases h01 v with h | h <;> rw [h]; ring; ring
      have h7 : ∑ v, ((1 - χ v) * x v) ^ 2 = ∑ v, (1 - χ v) * x v ^ 2 :=
        Finset.sum_congr rfl fun v _ => by rcases h01 v with h | h <;> rw [h]; ring; ring
      rw [h5, h6, h7] at h4
      have h8 : c * (c * r ^ 2) ≤ c * ∑ v, (1 - χ v) * x v ^ 2 := by linarith
      exact le_of_mul_le_mul_left h8 hc0
    have h4 : ∑ v, x v ^ 2 = ∑ v, χ v * x v ^ 2 + ∑ v, (1 - χ v) * x v ^ 2 := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => by ring
    have h5 : (l + 1) * (a * s ^ 2 + c * r ^ 2) ≤ (a * s) ^ 2 + (c * r) ^ 2 + 1 / l * (a * s + c * r) ^ 2 := by
      have := mul_le_mul_of_nonneg_left (add_le_add h3 h3') (show 0 ≤ l + 1 by linarith)
      rw [← h4] at this
      linarith
    have h6 := mul_le_mul_of_nonneg_left h5 hl.le
    have h7 : l * ((a * s) ^ 2 + (c * r) ^ 2 + 1 / l * (a * s + c * r) ^ 2) =
        l * ((a * s) ^ 2 + (c * r) ^ 2) + (a * s + c * r) ^ 2 := by field_simp
    rw [h7] at h6
    linarith
  obtain ⟨hla, hlc, hdet⟩ := det_real ha1 hc1 hl hF
  refine (two_cliques_real ha1 hc1 hl hla hlc hdet).trans (le_of_eq ?_)
  -- the Randić index
  have hac : 0 < a + c := by linarith
  have e1 : ∑ v, 1 / √((Fintype.card V : ℝ) * dg A v) = √(a / (a + c)) + √(c / (a + c)) := by
    have e2 : ∀ v, 1 / √((Fintype.card V : ℝ) * dg A v) = χ v * (1 / √((a + c) * a)) + (1 - χ v) * (1 / √((a + c) * c)) := by
      intro v
      rw [hN, hdg]
      rcases h01 v with h3 | h3 <;> rw [h3] <;> simp
    have e3 : ∀ t : ℝ, 0 < t → t * (1 / √((a + c) * t)) = √(t / (a + c)) := fun t ht0 => by
      rw [Real.sqrt_mul hac.le, Real.sqrt_div ht0.le]
      have h3 : 0 < √t := Real.sqrt_pos.2 ht0
      have h4 : 0 < √(a + c) := Real.sqrt_pos.2 hac
      have h5 := Real.mul_self_sqrt ht0.le
      field_simp; linarith
    rw [Finset.sum_congr rfl fun v _ => e2 v, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← ha, ← hc,
      e3 a ha0, e3 c hc0]
  have e4 : ∑ v, ∑ w, A v w / √(dg A v * dg A w) = (a - 1) + (c - 1) := by
    have e5 : ∀ v, ∑ w, A v w / √(dg A v * dg A w) = χ v * ((a - 1) / a) + (1 - χ v) * ((c - 1) / c) := fun v => by
      have h3 : ∑ w, A v w / √(dg A v * dg A w) = (dg A v - 1) / dg A v := by
        have hd1 : dg A v - 1 = ∑ w, A v w := by rw [dg]; ring
        rw [hd1, Finset.sum_div]
        refine Finset.sum_congr rfl fun w _ => ?_
        rcases h.zero_or_one v w with h4 | h4
        · rw [h4]; simp
        · rw [← h.dg_eq ht h4, Real.sqrt_mul_self (by linarith [h.one_le_dg v])]
      rw [h3, hdg]
      rcases h01 v with h4 | h4 <;> rw [h4] <;> simp
    rw [Finset.sum_congr rfl fun v _ => e5 v, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← ha, ← hc]
    field_simp
  rw [RH, e1, e4]
  ring

end LambdaTwo
