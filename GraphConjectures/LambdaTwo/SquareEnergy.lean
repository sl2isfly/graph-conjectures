import Mathlib

/-!
# An inequality of Liu, Tang and Zhang

For a connected graph `G` with `n` vertices and `m` edges and a matrix `M` that is positive semidefinite and has nonnegative
entries, `4 (∑_{uv ∈ E} √M_uv)² ≤ (2m - n + 1) ∑_{u,v} M_uv`. This is Theorem 2.1 of Y. Liu, Q. Tang, S. Zhang, *The positive and
negative square-energy conjecture*, arXiv:2607.18031, and the proof below follows their proof (the authors have a Lean proof of their
main theorem as well). Vertex sets are finsets of a fixed type, and a vertex set is called connected if there is an edge across every
partition of it into two nonempty parts.
-/

open Finset

namespace SquareEnergy

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The entries of the adjacency matrix. -/
def ad (u v : V) : ℝ := if G.Adj u v then 1 else 0

/-- There is an edge across every partition into two nonempty parts. -/
def Conn (S : Finset V) : Prop :=
  S.Nonempty ∧ ∀ U W : Finset V, U ∪ W = S → Disjoint U W → U.Nonempty → W.Nonempty → ∃ u ∈ U, ∃ w ∈ W, G.Adj u w

/-- Twice the sum of `√M_uv` over the edges in `S`. -/
noncomputable def sg (M : V → V → ℝ) (S : Finset V) : ℝ := ∑ u ∈ S, ∑ v ∈ S, ad G u v * √(M u v)

/-- The sum of all entries. -/
def tt (M : V → V → ℝ) (S : Finset V) : ℝ := ∑ u ∈ S, ∑ v ∈ S, M u v

/-- Twice the number of edges in `S`. -/
def ee (S : Finset V) : ℝ := ∑ u ∈ S, ∑ v ∈ S, ad G u v

/-- `2m - n + 1`. -/
def qq (S : Finset V) : ℝ := ee G S - #S + 1

/-- Positive semidefinite with nonnegative entries. -/
structure Dnn (M : V → V → ℝ) (S : Finset V) : Prop where
  symm : ∀ u ∈ S, ∀ v ∈ S, M u v = M v u
  nonneg : ∀ u ∈ S, ∀ v ∈ S, 0 ≤ M u v
  psd : ∀ x : V → ℝ, 0 ≤ ∑ u ∈ S, ∑ v ∈ S, x u * M u v * x v

variable {G}

theorem ad_symm (u v : V) : ad G u v = ad G v u := by simp only [ad, G.adj_comm]
theorem ad_self (v : V) : ad G v v = 0 := by simp [ad]
theorem ad_nonneg (u v : V) : 0 ≤ ad G u v := by unfold ad; split_ifs <;> norm_num
theorem ad_le_one (u v : V) : ad G u v ≤ 1 := by unfold ad; split_ifs <;> norm_num
theorem ad_sq (u v : V) : ad G u v ^ 2 = ad G u v := by unfold ad; split_ifs <;> norm_num

theorem Dnn.tt_nonneg {M : V → V → ℝ} {S : Finset V} (h : Dnn M S) : 0 ≤ tt M S := by
  simpa [tt] using h.psd fun _ => 1

theorem Dnn.mono {M : V → V → ℝ} {S S' : Finset V} (h : Dnn M S) (hS : S' ⊆ S) : Dnn M S' where
  symm u hu v hv := h.symm u (hS hu) v (hS hv)
  nonneg u hu v hv := h.nonneg u (hS hu) v (hS hv)
  psd x := by
    have h1 := h.psd fun v => if v ∈ S' then x v else 0
    have h2 : ∑ u ∈ S, ∑ v ∈ S, (if u ∈ S' then x u else 0) * M u v * (if v ∈ S' then x v else 0) =
        ∑ u ∈ S', ∑ v ∈ S', x u * M u v * x v := by
      rw [← Finset.sum_subset hS fun u _ hu => by simp [hu]]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [← Finset.sum_subset hS fun v _ hv => by simp [hv]]
      exact Finset.sum_congr rfl fun v hv => by simp [hu, hv]
    rwa [h2] at h1

theorem sg_nonneg (M : V → V → ℝ) (S : Finset V) : 0 ≤ sg G M S :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (ad_nonneg _ _) (Real.sqrt_nonneg _)

/-! ### Double sums -/

theorem sum_insert2 {v : V} {U : Finset V} (hv : v ∉ U) (f : V → V → ℝ) :
    ∑ a ∈ insert v U, ∑ b ∈ insert v U, f a b = f v v + ∑ b ∈ U, f v b + ∑ a ∈ U, f a v + ∑ a ∈ U, ∑ b ∈ U, f a b := by
  rw [Finset.sum_insert hv, Finset.sum_insert hv]
  have : ∀ a ∈ U, ∑ b ∈ insert v U, f a b = f a v + ∑ b ∈ U, f a b := fun a _ => Finset.sum_insert hv
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]
  ring

theorem sum_union2 {U W : Finset V} (h : Disjoint U W) (f : V → V → ℝ) :
    ∑ a ∈ U ∪ W, ∑ b ∈ U ∪ W, f a b = ∑ a ∈ U, ∑ b ∈ U, f a b + ∑ a ∈ W, ∑ b ∈ W, f a b +
      ∑ a ∈ U, ∑ b ∈ W, f a b + ∑ a ∈ W, ∑ b ∈ U, f a b := by
  rw [Finset.sum_union h]
  simp only [Finset.sum_union h, Finset.sum_add_distrib]
  ring

theorem sum_erase2 {v : V} {S : Finset V} (hv : v ∈ S) (f : V → V → ℝ) :
    ∑ a ∈ S.erase v, ∑ b ∈ S.erase v, f a b = ∑ a ∈ S, ∑ b ∈ S, f a b - ∑ b ∈ S, f v b - ∑ a ∈ S, f a v + f v v := by
  have h := sum_insert2 (Finset.notMem_erase v S) f
  rw [Finset.insert_erase hv] at h
  have h1 := Finset.add_sum_erase S (fun b => f v b) hv
  have h2 := Finset.add_sum_erase S (fun a => f a v) hv
  linarith

theorem sum_diag (S : Finset V) (M : V → V → ℝ) (d x : V → ℝ) :
    ∑ a ∈ S, ∑ b ∈ S, x a * (M a b + if a = b then d a else 0) * x b =
      ∑ a ∈ S, ∑ b ∈ S, x a * M a b * x b + ∑ a ∈ S, x a ^ 2 * d a := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a ha => ?_
  have h1 : ∀ b, x a * (M a b + if a = b then d a else 0) * x b = x a * M a b * x b + if a = b then x a ^ 2 * d a else 0 := by
    intro b
    split_ifs with h
    · rw [h]; ring
    · ring
  simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq, ha, ite_true]

/-! ### Connected sets -/

/-- If `S \ v` splits into `U` and `W` without edges between them, then `U ∪ v` is connected. -/
theorem Conn.insert_left {S U W : Finset V} {v : V} (h : Conn G S) (hv : v ∈ S) (hU : U ∪ W = S.erase v)
    (hUW : ∀ u ∈ U, ∀ w ∈ W, ¬ G.Adj u w) : Conn G (insert v U) := by
  refine ⟨Finset.insert_nonempty _ _, fun P Q hPQ hdPQ hP hQ => ?_⟩
  have key : ∀ P Q : Finset V, P ∪ Q = insert v U → Disjoint P Q → v ∈ P → Q.Nonempty → ∃ u ∈ P, ∃ w ∈ Q, G.Adj u w := by
    intro P Q hPQ hdPQ hvP hQ
    have hvU : v ∉ U := fun hvU => by
      have : v ∈ S.erase v := by rw [← hU]; exact Finset.mem_union_left _ hvU
      exact Finset.notMem_erase v S this
    have hQU : Q ⊆ U := fun q hq => by
      have h1 : q ∈ insert v U := by rw [← hPQ]; exact Finset.mem_union_right _ hq
      rcases Finset.mem_insert.1 h1 with h2 | h2
      · exact absurd hq (Finset.disjoint_left.1 hdPQ (h2 ▸ hvP))
      · exact h2
    have hUS : U ⊆ S := fun u hu => Finset.mem_of_mem_erase (by rw [← hU]; exact Finset.mem_union_left _ hu)
    obtain ⟨u, hu, w, hw, huw⟩ := h.2 (S \ Q) Q (Finset.sdiff_union_of_subset (hQU.trans hUS)) Finset.sdiff_disjoint
      ⟨v, Finset.mem_sdiff.2 ⟨hv, fun hvQ => hvU (hQU hvQ)⟩⟩ hQ
    refine ⟨u, ?_, w, hw, huw⟩
    obtain ⟨huS, huQ⟩ := Finset.mem_sdiff.1 hu
    by_cases huv : u = v
    · rw [huv]; exact hvP
    have h1 : u ∈ U ∪ W := by rw [hU]; exact Finset.mem_erase.2 ⟨huv, huS⟩
    rcases Finset.mem_union.1 h1 with h2 | h2
    · have h3 : u ∈ P ∪ Q := by rw [hPQ]; exact Finset.mem_insert_of_mem h2
      exact (Finset.mem_union.1 h3).resolve_right huQ
    · exact absurd huw.symm (hUW w (hQU hw) u h2)
  have hvPQ : v ∈ P ∪ Q := by rw [hPQ]; exact Finset.mem_insert_self _ _
  rcases Finset.mem_union.1 hvPQ with h1 | h1
  · exact key P Q hPQ hdPQ h1 hQ
  · obtain ⟨u, hu, w, hw, huw⟩ := key Q P (by rw [Finset.union_comm]; exact hPQ) hdPQ.symm h1 hP
    exact ⟨w, hw, u, hu, huw.symm⟩

/-- `∀ x y, f x + g y ≤ c` can be separated. -/
theorem exists_split {α β : Type*} [Nonempty α] [Nonempty β] {f : α → ℝ} {g : β → ℝ} {c : ℝ} (h : ∀ x y, f x + g y ≤ c) :
    ∃ s, (∀ x, f x ≤ s) ∧ ∀ y, g y ≤ c - s := by
  obtain ⟨y0⟩ := ‹Nonempty β›
  have hb : BddAbove (Set.range f) := ⟨c - g y0, by rintro _ ⟨x, rfl⟩; linarith [h x y0]⟩
  exact ⟨⨆ x, f x, fun x => le_ciSup hb x, fun y => by
    have : ⨆ x, f x ≤ c - g y := ciSup_le fun x => by linarith [h x y]
    linarith⟩

theorem add_sq_le {a b q1 q2 t1 t2 : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : a ^ 2 ≤ q1 * t1) (h2 : b ^ 2 ≤ q2 * t2) (hq1 : 0 ≤ q1)
    (hq2 : 0 ≤ q2) (ht1 : 0 ≤ t1) (ht2 : 0 ≤ t2) : (a + b) ^ 2 ≤ (q1 + q2) * (t1 + t2) := by
  have h3 : (2 * (a * b)) ^ 2 ≤ (q1 * t2 + q2 * t1) ^ 2 := by
    have h4 : a ^ 2 * b ^ 2 ≤ q1 * t1 * (q2 * t2) := mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
    nlinarith [sq_nonneg (q1 * t2 - q2 * t1)]
  have h5 : 2 * (a * b) ≤ q1 * t2 + q2 * t1 := (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h3
  nlinarith

/-- The induction step at a cut vertex `v`. -/
theorem cut_step {U W : Finset V} {v : V} (hvU : v ∉ U) (hvW : v ∉ W) (hd : Disjoint U W)
    (hUW : ∀ u ∈ U, ∀ w ∈ W, ¬ G.Adj u w) {M : V → V → ℝ} (hM : Dnn M (insert v (U ∪ W)))
    (h1 : ∀ M, Dnn M (insert v U) → sg G M (insert v U) ^ 2 ≤ qq G (insert v U) * tt M (insert v U))
    (h2 : ∀ M, Dnn M (insert v W) → sg G M (insert v W) ^ 2 ≤ qq G (insert v W) * tt M (insert v W))
    (hq1 : 0 ≤ qq G (insert v U)) (hq2 : 0 ≤ qq G (insert v W)) :
    sg G M (insert v (U ∪ W)) ^ 2 ≤ qq G (insert v (U ∪ W)) * tt M (insert v (U ∪ W)) := by
  have hvUW : v ∉ U ∪ W := by simp [hvU, hvW]
  have hUS : insert v U ⊆ insert v (U ∪ W) := Finset.insert_subset_insert _ Finset.subset_union_left
  have hWS : insert v W ⊆ insert v (U ∪ W) := Finset.insert_subset_insert _ Finset.subset_union_right
  have mU : ∀ u ∈ U, u ∈ insert v (U ∪ W) := fun u hu => hUS (Finset.mem_insert_of_mem hu)
  have mW : ∀ w ∈ W, w ∈ insert v (U ∪ W) := fun w hw => hWS (Finset.mem_insert_of_mem hw)
  have mv : v ∈ insert v (U ∪ W) := Finset.mem_insert_self _ _
  have neU : ∀ u ∈ U, u ≠ v := fun u hu h => by rw [h] at hu; exact hvU hu
  have neW : ∀ w ∈ W, w ≠ v := fun w hw h => by rw [h] at hw; exact hvW hw
  obtain ⟨r, hr⟩ : ∃ r : V → ℝ, ∀ a, r a = ∑ w ∈ W, M a w := ⟨_, fun _ => rfl⟩
  obtain ⟨r', hr'⟩ : ∃ r' : V → ℝ, ∀ a, r' a = ∑ u ∈ U, M u a := ⟨_, fun _ => rfl⟩
  have hr0 : ∀ u ∈ U, 0 ≤ r u := fun u hu => by
    rw [hr]; exact Finset.sum_nonneg fun w hw => hM.nonneg u (mU u hu) w (mW w hw)
  have hr0' : ∀ w ∈ W, 0 ≤ r' w := fun w hw => by
    rw [hr']; exact Finset.sum_nonneg fun u hu => hM.nonneg u (mU u hu) w (mW w hw)
  -- the two parts of the quadratic form
  obtain ⟨bU, hbU⟩ : ∃ bU : (V → ℝ) → ℝ, ∀ x, bU x = ∑ u ∈ U, x u * M u v := ⟨_, fun _ => rfl⟩
  obtain ⟨bW, hbW⟩ : ∃ bW : (V → ℝ) → ℝ, ∀ x, bW x = ∑ w ∈ W, x w * M w v := ⟨_, fun _ => rfl⟩
  obtain ⟨FU, hFU⟩ : ∃ FU : (V → ℝ) → ℝ, ∀ x, FU x = ∑ a ∈ U, ∑ b ∈ U, x a * M a b * x b + ∑ a ∈ U, x a ^ 2 * r a :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨FW, hFW⟩ : ∃ FW : (V → ℝ) → ℝ, ∀ x, FW x = ∑ a ∈ W, ∑ b ∈ W, x a * M a b * x b + ∑ a ∈ W, x a ^ 2 * r' a :=
    ⟨_, fun _ => rfl⟩
  have hsep : ∀ x y : V → ℝ, (-2 * bU x - FU x) + (-2 * bW y - FW y) ≤ M v v := by
    intro x y
    obtain ⟨z, hz⟩ : ∃ z : V → ℝ, ∀ t, z t = if t = v then 1 else if t ∈ U then x t else y t := ⟨_, fun _ => rfl⟩
    have zv : z v = 1 := by rw [hz, ite_eq_left rfl]
    have zU : ∀ u ∈ U, z u = x u := fun u hu => by
      rw [hz, ite_eq_right (neU u hu), ite_eq_left hu]
    have zW : ∀ w ∈ W, z w = y w := fun w hw => by
      rw [hz, ite_eq_right (neW w hw), ite_eq_right (Finset.disjoint_right.1 hd hw)]
    have h3 := hM.psd z
    rw [sum_insert2 hvUW, sum_union2 hd, Finset.sum_union hd, Finset.sum_union hd, zv] at h3
    have e1 : ∑ u ∈ U, 1 * M v u * z u = bU x := by
      rw [hbU]; exact Finset.sum_congr rfl fun u hu => by rw [zU u hu, hM.symm v mv u (mU u hu)]; ring
    have e2 : ∑ w ∈ W, 1 * M v w * z w = bW y := by
      rw [hbW]; exact Finset.sum_congr rfl fun w hw => by rw [zW w hw, hM.symm v mv w (mW w hw)]; ring
    have e3 : ∑ u ∈ U, z u * M u v * 1 = bU x := by
      rw [hbU]; exact Finset.sum_congr rfl fun u hu => by rw [zU u hu]; ring
    have e4 : ∑ w ∈ W, z w * M w v * 1 = bW y := by
      rw [hbW]; exact Finset.sum_congr rfl fun w hw => by rw [zW w hw]; ring
    have e5 : ∑ a ∈ U, ∑ b ∈ U, z a * M a b * z b = ∑ a ∈ U, ∑ b ∈ U, x a * M a b * x b :=
      Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => by rw [zU a ha, zU b hb]
    have e6 : ∑ a ∈ W, ∑ b ∈ W, z a * M a b * z b = ∑ a ∈ W, ∑ b ∈ W, y a * M a b * y b :=
      Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => by rw [zW a ha, zW b hb]
    have e7 : ∑ a ∈ U, ∑ b ∈ W, z a * M a b * z b = ∑ a ∈ U, ∑ b ∈ W, x a * M a b * y b :=
      Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => by rw [zU a ha, zW b hb]
    have e8 : ∑ a ∈ W, ∑ b ∈ U, z a * M a b * z b = ∑ a ∈ U, ∑ b ∈ W, x a * M a b * y b := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => by
        rw [zU a ha, zW b hb, hM.symm b (mW b hb) a (mU a ha)]; ring
    rw [e1, e2, e3, e4, e5, e6, e7, e8] at h3
    have h4 : 0 ≤ ∑ a ∈ U, ∑ b ∈ W, M a b * (x a - y b) ^ 2 :=
      Finset.sum_nonneg fun a ha => Finset.sum_nonneg fun b hb => mul_nonneg (hM.nonneg a (mU a ha) b (mW b hb)) (sq_nonneg _)
    have h5 : ∑ a ∈ U, ∑ b ∈ W, M a b * (x a - y b) ^ 2 =
        ∑ a ∈ U, x a ^ 2 * r a + ∑ b ∈ W, y b ^ 2 * r' b - 2 * ∑ a ∈ U, ∑ b ∈ W, x a * M a b * y b := by
      have h6 : ∑ b ∈ W, y b ^ 2 * r' b = ∑ a ∈ U, ∑ b ∈ W, y b ^ 2 * M a b := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ => by rw [hr', Finset.mul_sum]
      have h7 : ∑ a ∈ U, x a ^ 2 * r a = ∑ a ∈ U, ∑ b ∈ W, x a ^ 2 * M a b :=
        Finset.sum_congr rfl fun a _ => by rw [hr, Finset.mul_sum]
      rw [h6, h7, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [h5] at h4
    rw [hFU, hFW]
    linarith
  obtain ⟨α, hα1, hα2⟩ := exists_split hsep
  have bU0 : bU (fun _ => 0) = 0 := by rw [hbU]; simp
  have bW0 : bW (fun _ => 0) = 0 := by rw [hbW]; simp
  have FU0 : FU (fun _ => 0) = 0 := by rw [hFU]; simp
  have FW0 : FW (fun _ => 0) = 0 := by rw [hFW]; simp
  have hα0 : 0 ≤ α := by have := hα1 fun _ => 0; rw [bU0, FU0] at this; linarith
  have hα0' : 0 ≤ M v v - α := by have := hα2 fun _ => 0; rw [bW0, FW0] at this; linarith
  -- a general lemma for the two halves
  have half : ∀ (T : Finset V) (ρ : V → ℝ) (γ : ℝ), v ∉ T → insert v T ⊆ insert v (U ∪ W) → (∀ a ∈ T, 0 ≤ ρ a) → 0 ≤ γ →
      (∀ x : V → ℝ, -2 * (∑ u ∈ T, x u * M u v) - (∑ a ∈ T, ∑ b ∈ T, x a * M a b * x b + ∑ a ∈ T, x a ^ 2 * ρ a) ≤ γ) →
      Dnn (fun a b => M a b + if a = b then (if a = v then γ - M v v else ρ a) else 0) (insert v T) := by
    intro T ρ γ hvT hTS hρ hγ hγ1
    have hMT := hM.mono hTS
    have neT : ∀ a ∈ T, a ≠ v := fun a ha h => by rw [h] at ha; exact hvT ha
    refine ⟨fun a ha b hb => ?_, fun a ha b hb => ?_, fun x => ?_⟩
    · by_cases hab : a = b
      · rw [hab]
      · simp only [hab, Ne.symm hab, ite_false, add_zero]; exact hMT.symm a ha b hb
    · by_cases hab : a = b
      · subst hab
        simp only [ite_true]
        by_cases hav : a = v
        · rw [hav, ite_eq_left rfl]; linarith
        · rw [ite_eq_right hav]
          have := hρ a (Finset.mem_of_mem_insert_of_ne ha hav)
          have := hMT.nonneg a ha a ha
          linarith
      · simp only [hab, ite_false, add_zero]; exact hMT.nonneg a ha b hb
    · rw [sum_diag, sum_insert2 hvT, Finset.sum_insert hvT, ite_eq_left rfl]
      have e1 : ∑ b ∈ T, x v * M v b * x b = x v * ∑ u ∈ T, x u * M u v := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u hu => by
          rw [hMT.symm v (Finset.mem_insert_self _ _) u (Finset.mem_insert_of_mem hu)]; ring
      have e2 : ∑ a ∈ T, x a * M a v * x v = x v * ∑ u ∈ T, x u * M u v := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
      have e3 : ∑ a ∈ T, x a ^ 2 * (if a = v then γ - M v v else ρ a) = ∑ a ∈ T, x a ^ 2 * ρ a :=
        Finset.sum_congr rfl fun a ha => by rw [ite_eq_right (neT a ha)]
      rw [e1, e2, e3]
      by_cases hs : x v = 0
      · rw [hs]
        have h3 := (hMT.mono (Finset.subset_insert v T)).psd x
        have h4 : 0 ≤ ∑ a ∈ T, x a ^ 2 * ρ a := Finset.sum_nonneg fun a ha => mul_nonneg (sq_nonneg _) (hρ a ha)
        linarith
      · have h3 := hγ1 fun a => x a / x v
        have e4 : ∑ u ∈ T, x u / x v * M u v = (∑ u ∈ T, x u * M u v) / x v := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun u _ => by ring
        have e5 : ∑ a ∈ T, ∑ b ∈ T, x a / x v * M a b * (x b / x v) = (∑ a ∈ T, ∑ b ∈ T, x a * M a b * x b) / x v ^ 2 := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun b _ => by field_simp
        have e6 : ∑ a ∈ T, (x a / x v) ^ 2 * ρ a = (∑ a ∈ T, x a ^ 2 * ρ a) / x v ^ 2 := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun a _ => by field_simp
        rw [e4, e5, e6] at h3
        have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (x v))
        have e7 : x v ^ 2 * (-2 * ((∑ u ∈ T, x u * M u v) / x v) -
            ((∑ a ∈ T, ∑ b ∈ T, x a * M a b * x b) / x v ^ 2 + (∑ a ∈ T, x a ^ 2 * ρ a) / x v ^ 2)) =
            -2 * x v * (∑ u ∈ T, x u * M u v) - (∑ a ∈ T, ∑ b ∈ T, x a * M a b * x b + ∑ a ∈ T, x a ^ 2 * ρ a) := by
          field_simp
        rw [e7] at h4
        linarith
  have hM1 := half U r α hvU hUS hr0 hα0 fun x => by rw [← hbU, ← hFU]; exact hα1 x
  have hM2 := half W r' (M v v - α) hvW hWS hr0' hα0' fun x => by rw [← hbW, ← hFW]; exact hα2 x
  have k1 := h1 _ hM1
  have k2 := h2 _ hM2
  -- the sums are additive
  have sgd : ∀ (T : Finset V) (d : V → ℝ), sg G (fun a b => M a b + if a = b then d a else 0) T = sg G M T := fun T d =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      by_cases hab : a = b
      · rw [hab, ad_self]; ring
      · simp [hab]
  have ttd : ∀ (T : Finset V) (d : V → ℝ), tt (fun a b => M a b + if a = b then d a else 0) T = tt M T + ∑ a ∈ T, d a := fun T d => by
    have := sum_diag T M d fun _ => 1
    simpa [tt] using this
  rw [sgd] at k1 k2
  rw [ttd] at k1 k2
  have hcross : ∀ f : V → V → ℝ, (∀ a b, f a b = 0 ∨ G.Adj a b) → ∑ a ∈ U, ∑ b ∈ W, f a b = 0 ∧ ∑ a ∈ W, ∑ b ∈ U, f a b = 0 := by
    intro f hf
    exact ⟨Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => (hf a b).resolve_right (hUW a ha b hb),
      Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => (hf a b).resolve_right fun h => hUW b hb a ha h.symm⟩
  have hadd : ∀ f : V → V → ℝ, (∀ a b, f a b = 0 ∨ G.Adj a b) → ∑ a ∈ insert v (U ∪ W), ∑ b ∈ insert v (U ∪ W), f a b =
      ∑ a ∈ insert v U, ∑ b ∈ insert v U, f a b + ∑ a ∈ insert v W, ∑ b ∈ insert v W, f a b := by
    intro f hf
    have h3 : f v v = 0 := (hf v v).resolve_right (G.loopless.irrefl v)
    rw [sum_insert2 hvUW, sum_union2 hd, Finset.sum_union hd, Finset.sum_union hd, sum_insert2 hvU, sum_insert2 hvW,
      (hcross f hf).1, (hcross f hf).2, h3]
    ring
  have hf0 : ∀ a b, ad G a b = 0 ∨ G.Adj a b := fun a b => by
    unfold ad; split_ifs with h <;> simp [h]
  have a1 : sg G M (insert v (U ∪ W)) = sg G M (insert v U) + sg G M (insert v W) :=
    hadd _ fun a b => (hf0 a b).imp (fun h => by rw [h, zero_mul]) id
  have a2 : ee G (insert v (U ∪ W)) = ee G (insert v U) + ee G (insert v W) := hadd _ hf0
  have a3 : qq G (insert v (U ∪ W)) = qq G (insert v U) + qq G (insert v W) := by
    unfold qq
    rw [a2, Finset.card_insert_of_notMem hvUW, Finset.card_union_of_disjoint hd, Finset.card_insert_of_notMem hvU,
      Finset.card_insert_of_notMem hvW]
    push_cast; ring
  have a4 : tt M (insert v (U ∪ W)) = (tt M (insert v U) + ∑ a ∈ insert v U, if a = v then α - M v v else r a) +
      (tt M (insert v W) + ∑ a ∈ insert v W, if a = v then M v v - α - M v v else r' a) := by
    have h3 : ∑ a ∈ U, (if a = v then α - M v v else r a) = ∑ a ∈ U, ∑ b ∈ W, M a b :=
      Finset.sum_congr rfl fun a ha => by rw [ite_eq_right (neU a ha), hr]
    have h4 : ∑ a ∈ W, (if a = v then M v v - α - M v v else r' a) = ∑ a ∈ W, ∑ b ∈ U, M a b :=
      Finset.sum_congr rfl fun a ha => by
        rw [ite_eq_right (neW a ha), hr']
        exact Finset.sum_congr rfl fun b hb => hM.symm b (mU b hb) a (mW a ha)
    rw [Finset.sum_insert hvU, Finset.sum_insert hvW, ite_eq_left rfl, ite_eq_left rfl, h3, h4]
    unfold tt
    rw [sum_insert2 hvUW, sum_union2 hd, Finset.sum_union hd, Finset.sum_union hd, sum_insert2 hvU, sum_insert2 hvW]
    ring
  rw [a1, a3, a4]
  refine add_sq_le (sg_nonneg _ _) (sg_nonneg _ _) k1 k2 hq1 hq2 ?_ ?_
  · rw [← ttd]; exact hM1.tt_nonneg
  · rw [← ttd]; exact hM2.tt_nonneg

/-- The arithmetic of the averaging step. -/
theorem avg_real {n σ e T d w : ℝ} (hn : 3 ≤ n) (h6 : ((n - 2) * σ) ^ 2 ≤ (n - 2) * (e - n) * ((n - 2) * T + d))
    (h7 : σ ^ 2 ≤ e * w) (hT : d + w ≤ T) (hd : 0 ≤ d) (hw : 0 ≤ w) (he : e ≤ n * (n - 1)) (hq : 0 ≤ e - n + 1) :
    σ ^ 2 ≤ (e - n + 1) * T := by
  have hn2 : 0 < n - 2 := by linarith
  have h1 := mul_le_mul_of_nonneg_left hT hq
  rcases le_total ((n - 1) * w) ((e - n + 1) * d) with h | h
  · linarith
  · have h2 : (n - 2) * σ ^ 2 ≤ (e - n) * ((n - 2) * T + d) := by
      have h3 : (n - 2) * ((n - 2) * σ ^ 2) ≤ (n - 2) * ((e - n) * ((n - 2) * T + d)) := by linarith
      exact le_of_mul_le_mul_left h3 hn2
    have h3 : (e - 2 * n + 2) * d ≤ (n - 2) * w := by
      rcases le_total (e - 2 * n + 2) 0 with h4 | h4
      · exact (mul_nonpos_of_nonpos_of_nonneg h4 hd).trans (mul_nonneg hn2.le hw)
      · have hq0 : 0 < e - n + 1 := by linarith
        have h5 := mul_le_mul_of_nonneg_left h h4
        have h6 : (e - 2 * n + 2) * (n - 1) ≤ (e - n + 1) * (n - 2) := by linarith
        have h7 := mul_le_mul_of_nonneg_right h6 hw
        have h8 : (e - n + 1) * ((e - 2 * n + 2) * d) ≤ (e - n + 1) * ((n - 2) * w) := by linarith
        exact le_of_mul_le_mul_left h8 hq0
    have h4 := mul_le_mul_of_nonneg_left hT hn2.le
    have h5 : (n - 2) * σ ^ 2 ≤ (n - 2) * ((e - n + 1) * T) := by linarith
    exact le_of_mul_le_mul_left h5 hn2

/-- The induction step for a vertex set that stays connected when any vertex is removed. -/
theorem avg_step {S : Finset V} (h3 : 3 ≤ #S) {M : V → V → ℝ} (hM : Dnn M S)
    (h : ∀ v ∈ S, sg G M (S.erase v) ^ 2 ≤ qq G (S.erase v) * tt M (S.erase v)) (hq : ∀ v ∈ S, 0 ≤ qq G (S.erase v))
    (hqS : 0 ≤ qq G S) : sg G M S ^ 2 ≤ qq G S * tt M S := by
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = #S := ⟨_, rfl⟩
  have hn3 : (3 : ℝ) ≤ n := by rw [hn]; exact_mod_cast h3
  have c1 : ∀ f : V → V → ℝ, ∑ v ∈ S, ∑ a ∈ S.erase v, ∑ b ∈ S.erase v, f a b =
      (n - 2) * ∑ a ∈ S, ∑ b ∈ S, f a b + ∑ v ∈ S, f v v := by
    intro f
    rw [Finset.sum_congr rfl fun v hv => sum_erase2 hv f]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← hn]
    rw [Finset.sum_comm (s := S) (t := S) (f := fun v a => f a v)]
    ring
  -- Cauchy-Schwarz for the inequalities without the vertex `v`
  have c2 : (∑ v ∈ S, sg G M (S.erase v)) ^ 2 ≤ (∑ v ∈ S, qq G (S.erase v)) * ∑ v ∈ S, tt M (S.erase v) := by
    have ht : ∀ v ∈ S, 0 ≤ tt M (S.erase v) := fun v _ => (hM.mono (Finset.erase_subset v S)).tt_nonneg
    have h4 : ∑ v ∈ S, sg G M (S.erase v) ≤ ∑ v ∈ S, √(qq G (S.erase v)) * √(tt M (S.erase v)) :=
      Finset.sum_le_sum fun v hv => by
        rw [← Real.sqrt_mul (hq v hv)]; exact Real.le_sqrt_of_sq_le (h v hv)
    have h5 := Finset.sum_mul_sq_le_sq_mul_sq S (fun v => √(qq G (S.erase v))) fun v => √(tt M (S.erase v))
    have h6 : ∑ v ∈ S, √(qq G (S.erase v)) ^ 2 = ∑ v ∈ S, qq G (S.erase v) :=
      Finset.sum_congr rfl fun v hv => Real.sq_sqrt (hq v hv)
    have h7 : ∑ v ∈ S, √(tt M (S.erase v)) ^ 2 = ∑ v ∈ S, tt M (S.erase v) :=
      Finset.sum_congr rfl fun v hv => Real.sq_sqrt (ht v hv)
    rw [h6, h7] at h5
    exact (pow_le_pow_left₀ (Finset.sum_nonneg fun v _ => sg_nonneg _ _) h4 2).trans h5
  have c3 : ∑ v ∈ S, sg G M (S.erase v) = (n - 2) * sg G M S := by
    unfold sg
    rw [c1 fun a b => ad G a b * √(M a b)]
    simp [ad_self]
  have c4 : ∑ v ∈ S, tt M (S.erase v) = (n - 2) * tt M S + ∑ v ∈ S, M v v := c1 M
  have c5 : ∑ v ∈ S, qq G (S.erase v) = (n - 2) * (ee G S - n) := by
    have h4 : ∀ v ∈ S, qq G (S.erase v) = ee G (S.erase v) - (n - 2) := fun v hv => by
      unfold qq
      rw [Finset.card_erase_of_mem hv, Nat.cast_sub (Finset.card_pos.2 ⟨v, hv⟩), ← hn]; push_cast; ring
    have h5 : ∑ v ∈ S, ee G (S.erase v) = (n - 2) * ee G S := by
      unfold ee
      rw [c1 fun a b => ad G a b]
      simp [ad_self]
    rw [Finset.sum_congr rfl h4, Finset.sum_sub_distrib, h5, Finset.sum_const, nsmul_eq_mul, ← hn]
    ring
  rw [c3, c4, c5] at c2
  -- Cauchy-Schwarz over the edges
  have c6 : sg G M S ^ 2 ≤ ee G S * ∑ a ∈ S, ∑ b ∈ S, ad G a b * M a b := by
    have h4 := Finset.sum_mul_sq_le_sq_mul_sq (S ×ˢ S) (fun p => ad G p.1 p.2) fun p => ad G p.1 p.2 * √(M p.1 p.2)
    simp only [Finset.sum_product] at h4
    have h5 : ∑ a ∈ S, ∑ b ∈ S, ad G a b * (ad G a b * √(M a b)) = sg G M S :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [← mul_assoc, ← pow_two, ad_sq]
    have h6 : ∑ a ∈ S, ∑ b ∈ S, (ad G a b * √(M a b)) ^ 2 = ∑ a ∈ S, ∑ b ∈ S, ad G a b * M a b :=
      Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => by
        rw [mul_pow, ad_sq, Real.sq_sqrt (hM.nonneg a ha b hb)]
    rw [h5, h6] at h4
    simp only [ad_sq] at h4
    exact h4
  have c7 : ∑ v ∈ S, M v v + ∑ a ∈ S, ∑ b ∈ S, ad G a b * M a b ≤ tt M S := by
    have h4 : ∑ v ∈ S, M v v = ∑ a ∈ S, ∑ b ∈ S, if a = b then M a b else 0 :=
      Finset.sum_congr rfl fun a ha => by rw [Finset.sum_ite_eq, ite_eq_left ha]
    rw [h4, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a ha => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun b hb => ?_
    have h5 := hM.nonneg a ha b hb
    by_cases hab : a = b
    · rw [ite_eq_left hab, hab, ad_self]; linarith
    · rw [ite_eq_right hab, zero_add]
      calc ad G a b * M a b ≤ 1 * M a b := mul_le_mul_of_nonneg_right (ad_le_one a b) h5
        _ = M a b := one_mul _
  have c8 : ee G S ≤ n * (n - 1) := by
    have h4 : ∀ a ∈ S, ∑ b ∈ S, ad G a b ≤ n - 1 := fun a ha => by
      have h5 : ∑ b ∈ S, ad G a b ≤ ∑ b ∈ S, ((1 : ℝ) - if a = b then 1 else 0) :=
        Finset.sum_le_sum fun b _ => by
          by_cases hab : a = b
          · rw [hab, ad_self]; simp
          · simp only [hab, ite_false, sub_zero]; exact ad_le_one a b
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_ite_eq, ite_eq_left ha, ← hn] at h5
      exact h5
    have h5 := Finset.sum_le_sum h4
    rw [Finset.sum_const, nsmul_eq_mul, ← hn] at h5
    exact h5
  have hqn : qq G S = ee G S - n + 1 := by rw [qq, hn]
  rw [hqn] at hqS ⊢
  refine avg_real hn3 (by linarith) c6 c7 (Finset.sum_nonneg fun v hv => hM.nonneg v hv v hv) ?_ c8 hqS
  exact Finset.sum_nonneg fun a ha => Finset.sum_nonneg fun b hb => mul_nonneg (ad_nonneg a b) (hM.nonneg a ha b hb)

/-- **Theorem** (Liu, Tang, Zhang). -/
theorem main (S : Finset V) (hS : Conn G S) (M : V → V → ℝ) (hM : Dnn M S) : sg G M S ^ 2 ≤ qq G S * tt M S := by
  induction S using Finset.strongInduction generalizing M with
  | H S ih =>
    -- `2m - n + 1 ≥ 0` follows from the theorem for the matrix of ones
    have hq : ∀ T, T ⊂ S → Conn G T → 0 ≤ qq G T := by
      intro T hT hc
      have h1 := ih T hT hc (fun _ _ => 1) ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => zero_le_one, fun x => by
        have : ∑ u ∈ T, ∑ v ∈ T, x u * 1 * x v = (∑ u ∈ T, x u) ^ 2 := by
          rw [pow_two, Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
        rw [this]; exact sq_nonneg _⟩
      have h2 : tt (fun _ _ => 1) T = (#T : ℝ) ^ 2 := by simp [tt, pow_two]
      have h3 : (0 : ℝ) < #T := by exact_mod_cast hc.1.card_pos
      rw [h2] at h1
      by_contra h4
      have := mul_neg_of_neg_of_pos (not_le.1 h4) (pow_pos h3 2)
      linarith [sq_nonneg (sg G (fun _ _ => 1) T)]
    have hpos := hS.1.card_pos
    rcases Nat.lt_or_ge (#S) 3 with h3 | h3
    · interval_cases hc : #S
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hc
        simp [sg, qq, ee, ad_self]
      · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hc
        obtain ⟨u, hu, w, hw, huw⟩ := hS.2 {a} {b} rfl (Finset.disjoint_singleton.2 hab) (Finset.singleton_nonempty a)
          (Finset.singleton_nonempty b)
        rw [Finset.mem_singleton] at hu hw
        subst hu hw
        have h1 := hM.psd fun t => if t = u then 1 else -1
        have h2 := hM.symm u (by simp) w (by simp)
        have h4 := hM.nonneg u (by simp) w (by simp)
        have a1 : ad G u w = 1 := by simp [ad, huw]
        have a2 : ad G w u = 1 := by simp [ad, huw.symm]
        rw [Finset.sum_pair hab, Finset.sum_pair hab, Finset.sum_pair hab] at h1
        simp only [ite_true, ite_eq_right hab.symm] at h1
        have e1 : sg G M {u, w} = 2 * √(M u w) := by
          rw [sg, Finset.sum_pair hab, Finset.sum_pair hab, Finset.sum_pair hab, ad_self, ad_self, a1, a2, ← h2]; ring
        have e2 : qq G {u, w} = 1 := by
          rw [qq, ee, Finset.sum_pair hab, Finset.sum_pair hab, Finset.sum_pair hab, ad_self, ad_self, a1, a2, hc]; norm_num
        have e3 : tt M {u, w} = M u u + 2 * M u w + M w w := by
          rw [tt, Finset.sum_pair hab, Finset.sum_pair hab, Finset.sum_pair hab, ← h2]; ring
        rw [e1, e2, e3, mul_pow, Real.sq_sqrt h4]
        linarith
    by_cases hcut : ∀ v ∈ S, Conn G (S.erase v)
    · refine avg_step h3 hM (fun v hv => ih _ (Finset.erase_ssubset hv) (hcut v hv) M (hM.mono (Finset.erase_subset v S)))
        (fun v hv => hq _ (Finset.erase_ssubset hv) (hcut v hv)) ?_
      -- `2m - n + 1 ≥ 0` for `S` itself
      obtain ⟨v, hv⟩ := hS.1
      have h4 := hq _ (Finset.erase_ssubset hv) (hcut v hv)
      obtain ⟨u, hu, w, hw, huw⟩ := hS.2 {v} (S.erase v) (by rw [← Finset.insert_eq, Finset.insert_erase hv])
        (Finset.disjoint_singleton_left.2 (Finset.notMem_erase v S)) (Finset.singleton_nonempty v) (hcut v hv).1
      rw [Finset.mem_singleton] at hu
      subst hu
      have h5 : ee G (S.erase u) + 1 ≤ ee G S := by
        unfold ee
        rw [sum_erase2 hv, ad_self]
        have h6 : 1 ≤ ∑ b ∈ S, ad G u b := by
          have h7 : ad G u w = 1 := by simp [ad, huw]
          rw [← h7]
          exact Finset.single_le_sum (fun b _ => ad_nonneg u b) (Finset.mem_of_mem_erase hw)
        have h7 : 0 ≤ ∑ a ∈ S, ad G a u := Finset.sum_nonneg fun a _ => ad_nonneg a u
        linarith
      have h6 : ((S.erase u).card : ℝ) = #S - 1 := by
        rw [Finset.card_erase_of_mem hv, Nat.cast_sub hpos]; push_cast; ring
      unfold qq at h4 ⊢
      rw [h6] at h4
      linarith
    · push Not at hcut
      obtain ⟨v, hv, hc⟩ := hcut
      have hne : (S.erase v).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hv]; omega
      unfold Conn at hc
      push Not at hc
      obtain ⟨U, W, hUW, hd, hU, hW, hno⟩ := hc hne
      have hvU : v ∉ U := fun h => Finset.notMem_erase v S (by rw [← hUW]; exact Finset.mem_union_left _ h)
      have hvW : v ∉ W := fun h => Finset.notMem_erase v S (by rw [← hUW]; exact Finset.mem_union_right _ h)
      have hSe : S = insert v (U ∪ W) := by rw [hUW, Finset.insert_erase hv]
      have c1 := hS.insert_left hv hUW hno
      have c2 := hS.insert_left hv (by rw [Finset.union_comm]; exact hUW) fun w hw u hu h => hno u hu w hw h.symm
      have s1 : insert v U ⊂ S := by
        rw [hSe]
        obtain ⟨w, hw⟩ := hW
        refine Finset.ssubset_iff_of_subset (Finset.insert_subset_insert _ Finset.subset_union_left) |>.2 ⟨w, ?_, ?_⟩
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hw)
        · rw [Finset.mem_insert, not_or]
          exact ⟨fun h => hvW (by rw [← h]; exact hw), Finset.disjoint_right.1 hd hw⟩
      have s2 : insert v W ⊂ S := by
        rw [hSe]
        obtain ⟨u, hu⟩ := hU
        refine Finset.ssubset_iff_of_subset (Finset.insert_subset_insert _ Finset.subset_union_right) |>.2 ⟨u, ?_, ?_⟩
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hu)
        · rw [Finset.mem_insert, not_or]
          exact ⟨fun h => hvU (by rw [← h]; exact hu), Finset.disjoint_left.1 hd hu⟩
      have k1 := hq _ s1 c1
      have k2 := hq _ s2 c2
      have k3 := ih _ s1 c1
      have k4 := ih _ s2 c2
      rw [hSe] at hM ⊢
      exact cut_step hvU hvW hd hno hM k3 k4 k1 k2

end SquareEnergy
