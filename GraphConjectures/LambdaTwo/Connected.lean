import GraphConjectures.LambdaTwo.Graph
import GraphConjectures.LambdaTwo.SquareEnergy

/-!
# Connected graphs: `λ₂ + 1 ≤ R`

This is conjecture #643 of T. Cazenave's list (Theorem 31 in *Lemmas and conjectures in spectral graph theory*, arXiv:2611.03879,
where the inequality is strict). It was proved by R. Maskrey (note of 21 November 2026, cited there) from the theorem of Liu, Tang and
Zhang (`SquareEnergy.main`); the proof here is a variant of that proof.
-/

open Finset SimpleGraph

namespace LambdaTwo

variable {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W} [DecidableRel G.Adj]

theorem conn_univ (hG : G.Connected) : SquareEnergy.Conn G (Finset.univ : Finset W) := by
  obtain ⟨v0⟩ := hG.nonempty
  refine ⟨⟨v0, Finset.mem_univ _⟩, fun U T hUT hd hU hT => ?_⟩
  obtain ⟨u, hu⟩ := hU
  obtain ⟨w, hw⟩ := hT
  obtain ⟨p⟩ := hG.preconnected u w
  obtain ⟨d, _, h1, h2⟩ := p.exists_boundary_dart (↑U : Set W) (by exact_mod_cast hu)
    (by simpa using Finset.disjoint_right.1 hd hw)
  refine ⟨d.fst, by exact_mod_cast h1, d.snd, ?_, d.adj⟩
  have h3 : d.snd ∈ U ∪ T := by rw [hUT]; exact Finset.mem_univ _
  exact (Finset.mem_union.1 h3).resolve_left (by exact_mod_cast h2)

theorem Spec.orth {B : W → W → ℝ} {β : W → ℝ} {u : W → W → ℝ} (h : Spec B β u) {i j : W} (hij : i ≠ j) :
    ∑ v, u i v * u j v = 0 := by
  have h1 := h.norm (u j)
  rw [h.one j, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at h1
  have h2 : ∑ v, u j v * u j v = 1 := by rw [← h.one j]; exact Finset.sum_congr rfl fun v _ => by ring
  rw [h2] at h1
  have h3 : ∑ k ∈ Finset.univ.erase j, (∑ v, u k v * u j v) ^ 2 = 0 := by linarith
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).1 h3 i (Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩)
  exact pow_eq_zero_iff two_ne_zero |>.1 h4

theorem Spec.form_eig {B : W → W → ℝ} {β : W → ℝ} {u : W → W → ℝ} (h : Spec B β u) (i : W) :
    LambdaTwo.form B (u i) = β i := by
  have h1 : ∀ v, ∑ w, u i v * B v w * u i w = β i * u i v ^ 2 := fun v => by
    have := h.eig i v
    calc ∑ w, u i v * B v w * u i w = u i v * ∑ w, B v w * u i w := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by ring
      _ = _ := by rw [this]; ring
  rw [LambdaTwo.form, Finset.sum_congr rfl fun v _ => h1 v, ← Finset.mul_sum, h.one i, mul_one]

/-- The Randić index as a sum over ordered pairs. -/
theorem two_randic : 2 * randic G = ∑ u, ∑ v, SquareEnergy.ad G u v / √((G.degree u : ℝ) * G.degree v) := by
  rw [randic, ← RandicRadius.sum_adj_eq]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h1 : RandicRadius.nb G u = Finset.univ.filter fun v => G.Adj u v := by ext v; simp
  rw [h1, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [randicWeight_mk, SquareEnergy.ad]
  split_ifs <;> simp

theorem degree_eq_sum (v : W) : (G.degree v : ℝ) = ∑ w, SquareEnergy.ad G v w := by
  simp only [SquareEnergy.ad]
  rw [← card_neighborFinset_eq_degree, Finset.sum_boole]
  congr 2
  ext w; simp

/-- `m/λ₁ ≤ R` (Favaron, Mahéo, Saclé). -/
theorem randic_ge_div {l : ℝ} (hl : 0 < l) (hf : ∀ x : W → ℝ, form (SquareEnergy.ad G) x ≤ l * ∑ v, x v ^ 2) :
    (∑ u, ∑ v, SquareEnergy.ad G u v) / (2 * l) ≤ randic G := by
  have h1 := hf fun v => √(G.degree v : ℝ)
  have h2 : ∑ v, √(G.degree v : ℝ) ^ 2 = ∑ u, ∑ v, SquareEnergy.ad G u v :=
    Finset.sum_congr rfl fun v _ => by rw [Real.sq_sqrt (Nat.cast_nonneg _), degree_eq_sum]
  rw [h2, form] at h1
  have h3 : ∀ u v, 2 / l * SquareEnergy.ad G u v - 1 / l ^ 2 * (√(G.degree u : ℝ) * SquareEnergy.ad G u v * √(G.degree v : ℝ)) ≤
      SquareEnergy.ad G u v / √((G.degree u : ℝ) * G.degree v) := fun u v => by
    by_cases huv : G.Adj u v
    · have a1 : SquareEnergy.ad G u v = 1 := by simp [SquareEnergy.ad, huv]
      have d1 : 0 < √(G.degree u : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (G.degree_pos_iff_exists_adj u).2 ⟨v, huv⟩)
      have d2 : 0 < √(G.degree v : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (G.degree_pos_iff_exists_adj v).2 ⟨u, huv.symm⟩)
      rw [a1, Real.sqrt_mul (Nat.cast_nonneg _)]
      set p := √(G.degree u : ℝ) * √(G.degree v : ℝ) with hp
      have hp0 : 0 < p := mul_pos d1 d2
      have h4 : 1 / p - (2 / l * 1 - 1 / l ^ 2 * (√(G.degree u : ℝ) * 1 * √(G.degree v : ℝ))) = (p - l) ^ 2 / (p * l ^ 2) := by
        rw [mul_one, mul_one, ← hp]; field_simp; ring
      have h5 := div_nonneg (sq_nonneg (p - l)) (show 0 ≤ p * l ^ 2 by positivity)
      linarith
    · have a1 : SquareEnergy.ad G u v = 0 := by simp [SquareEnergy.ad, huv]
      rw [a1]; simp
  have h4 := Finset.sum_le_sum fun u (_ : u ∈ (Finset.univ : Finset W)) => Finset.sum_le_sum fun v (_ : v ∈ (Finset.univ : Finset W)) => h3 u v
  rw [← two_randic] at h4
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at h4
  set e := ∑ u, ∑ v, SquareEnergy.ad G u v with he
  have h5 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 / l ^ 2 by positivity)
  have h6 : 1 / l ^ 2 * (l * e) = e / l := by field_simp
  have h7 : e / (2 * l) = e / l / 2 := by field_simp
  have h8 : 2 / l * e = 2 * (e / l) := by ring
  linarith

/-- Two eigenvalues `a ≥ b` of a connected graph: with `c = max b 0` we have `a² + c² ≤ 2m - n + 1`. -/
theorem two_eigenvalues (hG : G.Connected) {β : W → ℝ} {u : W → W → ℝ} (h : Spec (SquareEnergy.ad G) β u) {i j : W} (hij : i ≠ j)
    (hi : 0 < β i) : β i ^ 2 + max (β j) 0 ^ 2 ≤ (∑ v, ∑ w, SquareEnergy.ad G v w) - Fintype.card W + 1 := by
  obtain ⟨c, hc⟩ : ∃ c, c = max (β j) 0 := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; exact le_max_right _ _
  have hcb : c * β j = c ^ 2 := by
    rw [hc]
    rcases le_total (β j) 0 with h1 | h1
    · rw [max_eq_right h1]; ring
    · rw [max_eq_left h1]; ring
  rw [← hc]
  obtain ⟨X, hX⟩ : ∃ X : W → W → ℝ, ∀ v w, X v w = β i * (u i v * u i w) + c * (u j v * u j w) := ⟨_, fun _ _ => rfl⟩
  have s1 : ∀ z : W → ℝ, ∑ v, ∑ w, z v * X v w ^ 2 * z w = β i ^ 2 * (∑ v, z v * u i v ^ 2) ^ 2 +
      2 * (β i * c) * (∑ v, z v * (u i v * u j v)) ^ 2 + c ^ 2 * (∑ v, z v * u j v ^ 2) ^ 2 := by
    intro z
    have sqs : ∀ f : W → ℝ, (∑ v, f v) ^ 2 = ∑ v, ∑ w, f v * f w := fun f => by rw [pow_two, Finset.sum_mul_sum]
    rw [sqs, sqs, sqs]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by rw [hX]; ring
  have hM : SquareEnergy.Dnn (fun v w => X v w ^ 2) (Finset.univ : Finset W) := by
    refine ⟨fun v _ w _ => ?_, fun v _ w _ => sq_nonneg _, fun z => ?_⟩
    · have : X v w = X w v := by rw [hX, hX]; ring
      rw [this]
    · rw [s1]
      have := mul_nonneg hi.le hc0
      positivity
  have hmain := SquareEnergy.main (Finset.univ : Finset W) (conn_univ hG) _ hM
  have e1 : SquareEnergy.tt (fun v w => X v w ^ 2) (Finset.univ : Finset W) = β i ^ 2 + c ^ 2 := by
    have := s1 fun _ => 1
    simp only [one_mul, mul_one, h.one, h.orth hij] at this
    rw [SquareEnergy.tt, this]; ring
  have e2 : β i ^ 2 + c ^ 2 ≤ SquareEnergy.sg G (fun v w => X v w ^ 2) (Finset.univ : Finset W) := by
    have h1 : ∑ v, ∑ w, SquareEnergy.ad G v w * X v w = β i ^ 2 + c ^ 2 := by
      have h2 : ∑ v, ∑ w, SquareEnergy.ad G v w * X v w = β i * form (SquareEnergy.ad G) (u i) + c * form (SquareEnergy.ad G) (u j) := by
        simp only [form, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by rw [hX]; ring
      rw [h2, h.form_eig, h.form_eig, hcb]; ring
    rw [← h1]
    refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (SquareEnergy.ad_nonneg v w)
    rw [Real.sqrt_sq_eq_abs]; exact le_abs_self _
  have hpos : 0 < β i ^ 2 + c ^ 2 := by positivity
  rw [e1] at hmain
  have h3 : (β i ^ 2 + c ^ 2) ^ 2 ≤ SquareEnergy.qq G (Finset.univ : Finset W) * (β i ^ 2 + c ^ 2) :=
    (pow_le_pow_left₀ hpos.le e2 2).trans hmain
  rw [pow_two] at h3
  have h4 := le_of_mul_le_mul_right h3 hpos
  simpa [SquareEnergy.qq, SquareEnergy.ee] using h4

/-- The two largest eigenvalues, and the bound `max λ₂ 0 + 1 ≤ R` for connected graphs. -/
theorem exists_eigenvalues (hG : G.Connected) (hn : 1 < Fintype.card W) : ∃ b : ℝ, lambda2 G hn ≤ b ∧ max b 0 + 1 ≤ randic G ∧
    (Fintype.card W = 2 → b ≤ -1) := by
  obtain ⟨β, u, hs⟩ := exists_spec (SquareEnergy.ad G) SquareEnergy.ad_symm
  have hne : (Finset.univ : Finset W).Nonempty := by
    obtain ⟨v⟩ := hG.nonempty; exact ⟨v, Finset.mem_univ v⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ β hne
  have hi' : ∀ j, β j ≤ β i := fun j => hi j (Finset.mem_univ j)
  obtain ⟨X, hX, hXi⟩ := exists_two (G := G) hn
  obtain ⟨j, hj, hlj⟩ := hs.exists_ge {i} (by simp) X hX hXi
  have hij : i ≠ j := fun e => hj (by simp [e])
  obtain ⟨n, hndef⟩ : ∃ n : ℝ, n = Fintype.card W := ⟨_, rfl⟩
  have hn2 : (2 : ℝ) ≤ n := by rw [hndef]; exact_mod_cast hn
  obtain ⟨e, he⟩ : ∃ e, e = ∑ v, ∑ w, SquareEnergy.ad G v w := ⟨_, rfl⟩
  have hform := hs.form_le hi'
  -- the average degree is at most `β i` and at least one
  have hray : e ≤ β i * n := by
    have h1 := hform fun _ => 1
    have h2 : form (SquareEnergy.ad G) (fun _ => 1) = e := by simp [form, he]
    rw [h2] at h1
    simpa [hndef] using h1
  have hen : n ≤ e := by
    have h1 : ∀ v, 1 ≤ ∑ w, SquareEnergy.ad G v w := fun v => by
      rw [← degree_eq_sum]
      have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.1 hn
      exact_mod_cast hG.preconnected.degree_pos_of_nontrivial v
    have h2 := Finset.sum_le_sum fun v (_ : v ∈ (Finset.univ : Finset W)) => h1 v
    rw [← he] at h2
    simpa [hndef] using h2
  have hL : 1 ≤ β i := by
    by_contra h1
    nlinarith [not_le.1 h1]
  have htr : ∑ k, β k = 0 := by rw [← hs.tr]; simp [SquareEnergy.ad_self]
  have htr2 : ∑ k, β k ^ 2 = e := by
    rw [← hs.tr2, he]; simp only [SquareEnergy.ad_sq]
  have hsq := two_eigenvalues hG hs hij (by linarith)
  rw [← he, ← hndef] at hsq
  have hpair : ∀ f : W → ℝ, (∀ k, 0 ≤ f k) → f i + f j ≤ ∑ k, f k := fun f hf => by
    rw [← Finset.sum_pair hij]; exact Finset.sum_le_univ_sum_of_nonneg hf
  have h3 : (β i + 1) ^ 2 + (β j + 1) ^ 2 ≤ e + n := by
    have h4 := hpair (fun k => (β k + 1) ^ 2) fun k => sq_nonneg _
    have h5 : ∑ k, (β k + 1) ^ 2 = e + n := by
      have h6 : ∀ k, (β k + 1) ^ 2 = β k ^ 2 + 2 * β k + 1 := fun k => by ring
      simp only [h6, Finset.sum_add_distrib, ← Finset.mul_sum, htr, htr2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hndef]
      ring
    rwa [h5] at h4
  obtain ⟨c, hc⟩ : ∃ c, c = max (β j) 0 := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; exact le_max_right _ _
  have hcn : 2 * (c + 1) ≤ n := by
    rcases le_total (β j) 0 with h1 | h1
    · rw [hc, max_eq_right h1]; linarith
    · rw [hc, max_eq_left h1]
      by_contra h2
      have h2 := not_le.1 h2
      nlinarith [sq_nonneg (n - 2 * (β i + 1))]
  rw [← hc] at hsq
  refine ⟨β j, hlj, ?_, fun h2 => ?_⟩
  · rw [← hc]
    refine le_trans ?_ (randic_ge_div (show 0 < β i by linarith) hform)
    rw [← he, le_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg (β i - (c + 1))]
  · have h4 : ({i, j} : Finset W) = Finset.univ := by
      rw [← Finset.card_eq_iff_eq_univ, Finset.card_pair hij, h2]
    rw [← h4, Finset.sum_pair hij] at htr
    linarith

/-- **Theorem** (conjecture #643, R. Maskrey). `λ₂ + 1 ≤ R` for every connected graph with at least two vertices. -/
theorem lambda2_add_one_le (hG : G.Connected) (hn : 1 < Fintype.card W) : lambda2 G hn + 1 ≤ randic G := by
  obtain ⟨b, h1, h2, _⟩ := exists_eigenvalues hG hn
  linarith [le_max_left b 0]

end LambdaTwo
