import GraphConjectures.RandicRadius.Final
import GraphConjectures.Basic

/-!
# The Randić index, the maximum degree and the radius

For a connected graph `G` with at least two vertices, Randić index `R`, maximum degree `Δ`, radius `rad`, diameter `diam`:

* `R ≥ d(a, b)/2 + √Δ - 1` for all vertices `a`, `b`;
* `R ≥ rad + √Δ - 3/2`;
* `rad ≤ 1 + R - log λ` and `diam ≤ 2 R - log λ` for every positive eigenvalue `λ` of the adjacency matrix, in particular the
  largest one.  These are rows 11 and 22 of Table 1 of T. Cazenave, *Lemmas and conjectures in spectral graph theory*,
  arXiv:2611.03879.
-/

open Finset SimpleGraph

namespace RandicRadius

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem dg_eq [DecidableRel G.Adj] (v : V) : dg G v = G.degree v := by
  unfold dg
  rw [← G.card_neighborFinset_eq_degree]
  congr 1
  ext w; rw [mem_nb, G.mem_neighborFinset]

/-- a sum over the edges and the corresponding sum over ordered pairs -/
theorem sum_adj_eq [DecidableRel G.Adj] (f : Sym2 V → ℝ) :
    ∑ u, ∑ v ∈ nb G u, f s(u, v) = 2 * ∑ e ∈ G.edgeFinset, f e := by
  classical
  set P : Finset (V × V) := Finset.univ.filter fun p => G.Adj p.1 p.2 with hP
  have h1 : ∑ u, ∑ v ∈ nb G u, f s(u, v) = ∑ p ∈ P, f s(p.1, p.2) := by
    rw [hP, Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext v; simp
  have h2 : ∀ p ∈ P, s(p.1, p.2) ∈ G.edgeFinset := by
    intro p hp
    rw [hP, Finset.mem_filter] at hp
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact hp.2
  rw [h1, ← Finset.sum_fiberwise_of_maps_to h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  induction e with
  | _ a b =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    have h3 : (P.filter fun p => s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
      ext ⟨c, d⟩
      rw [Finset.mem_filter, hP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      simp only [Finset.mem_univ, true_and, Sym2.eq_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨_, h⟩; exact h
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨he, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨he.symm, Or.inr ⟨rfl, rfl⟩⟩
    rw [h3, Finset.sum_pair (by simp only [ne_eq, Prod.mk.injEq, not_and]; intro h; exact absurd h he.ne)]
    rw [Sym2.eq_swap (a := b) (b := a)]; ring

/-- the two definitions of the Randić index agree -/
theorem randic_eq [DecidableRel G.Adj] : randic G = R G := by
  unfold randic R
  rw [eq_div_iff two_ne_zero, mul_comm, ← sum_adj_eq]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [randicWeight_mk, Real.sqrt_mul (Nat.cast_nonneg _), dg_eq, dg_eq]
  unfold gg
  rw [one_div_mul_one_div]

theorem dg_pos_of_connected (hG : G.Connected) [Nontrivial V] (v : V) : 0 < dg G v := by
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨u, hu, _⟩ := step (hG.preconnected v w) hw.symm
  exact dg_pos hu

/-- **Theorem.**  If every vertex and every midpoint of an edge has distance at least `r/2` from some vertex, then
`R(G) ≥ r/2 + √d_x - 1` for every vertex `x`. -/
theorem randic_ge [DecidableRel G.Adj] (hG : G.Connected) [Nontrivial V] {r : ℕ}
    (h1 : ∀ c, ∃ y, r ≤ 2 * G.dist c y) (h2 : ∀ u v, G.Adj u v → ∃ y, r ≤ 2 * min (G.dist u y) (G.dist v y) + 1)
    (x : V) : (r : ℝ) / 2 + √(G.degree x : ℝ) - 1 ≤ randic G := by
  rw [randic_eq, ← dg_eq]
  refine good _ G rfl (fun a b _ _ => hG.preconnected a b) r ?_ x (dg_pos_of_connected hG x)
  intro a b hab
  rcases hab with ⟨rfl, _⟩ | hab
  · obtain ⟨y, hy⟩ := h1 a
    exact ⟨y, dg_pos_of_connected hG y, by rw [DC_self]; exact hy⟩
  · obtain ⟨y, hy⟩ := h2 a b hab
    exact ⟨y, dg_pos_of_connected hG y, by rw [DC_adj hab]; exact hy⟩

/-- **Theorem A**: `R ≥ d(a, b)/2 + √Δ - 1`. -/
theorem randic_ge_dist [DecidableRel G.Adj] (hG : G.Connected) [Nontrivial V] (a b x : V) :
    (G.dist a b : ℝ) / 2 + √(G.degree x : ℝ) - 1 ≤ randic G := by
  rw [randic_eq, ← dg_eq]
  exact good _ G rfl (fun a b _ _ => hG.preconnected a b) _
    (Big_of_dist (fun a b _ _ => hG.preconnected a b) (dg_pos_of_connected hG a) (dg_pos_of_connected hG b))
    x (dg_pos_of_connected hG x)

/-- **Theorem B**: `R ≥ rad + √Δ - 3/2`. -/
theorem randic_ge_radius [DecidableRel G.Adj] (hG : G.Connected) [Nontrivial V] (x : V) :
    (G.radius.toNat : ℝ) + √(G.degree x : ℝ) - 3 / 2 ≤ randic G := by
  have hrad : G.radius ≠ ⊤ := radius_ne_top_iff.2 hG
  have hrad0 : G.radius ≠ 0 := radius_ne_zero_of_nontrivial
  have h0 : 1 ≤ G.radius.toNat := by
    rw [Nat.one_le_iff_ne_zero, ne_eq, ENat.toNat_eq_zero]
    exact fun h => h.elim hrad0 hrad
  -- every vertex has distance at least `rad` from some vertex
  have far : ∀ c, ∃ y, G.radius.toNat ≤ G.dist c y := by
    intro c
    obtain ⟨y, hy⟩ := G.exists_edist_eq_eccent_of_finite c
    refine ⟨y, ?_⟩
    have h1 : G.radius ≤ G.edist c y := by rw [hy]; exact radius_le_eccent
    rw [← (hG.preconnected c y).coe_dist_eq_edist] at h1
    have h2 := ENat.toNat_le_toNat h1 (ENat.natCast_ne_top _)
    rwa [ENat.toNat_natCast] at h2
  have h := randic_ge hG (r := 2 * G.radius.toNat - 1)
    (fun c => by obtain ⟨y, hy⟩ := far c; exact ⟨y, by omega⟩)
    (fun u v huv => by
      obtain ⟨y, hy⟩ := far u
      have := dist_adj (y := y) huv
      exact ⟨y, by omega⟩) x
  have hc : ((2 * G.radius.toNat - 1 : ℕ) : ℝ) = 2 * G.radius.toNat - 1 := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * G.radius.toNat)]; ring
  rw [hc] at h
  linarith

/-! ### Eigenvalues of the adjacency matrix -/

/-- `|λ| ≤ d_x` for some vertex `x` -/
theorem eigenvalue_le [DecidableRel G.Adj] {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (G.adjMatrix ℝ).mulVecLin μ) : ∃ x, |μ| ≤ G.degree x := by
  obtain ⟨y, hy⟩ := hμ.exists_hasEigenvector
  obtain ⟨v, hv⟩ := Function.ne_iff.1 hy.2
  obtain ⟨x, -, hx⟩ := Finset.exists_max_image Finset.univ (fun v => |y v|) ⟨v, Finset.mem_univ v⟩
  have hx0 : 0 < |y x| := (abs_pos.2 hv).trans_le (hx v (Finset.mem_univ v))
  refine ⟨x, ?_⟩
  have h1 : ∑ w ∈ G.neighborFinset x, y w = μ * y x := by
    have := congrFun hy.apply_eq_smul x
    rw [Matrix.mulVecLin_apply, SimpleGraph.adjMatrix_mulVec_apply] at this
    simpa using this
  have h2 : |μ| * |y x| ≤ G.degree x * |y x| := by
    rw [← abs_mul, ← h1]
    calc |∑ w ∈ G.neighborFinset x, y w| ≤ ∑ w ∈ G.neighborFinset x, |y w| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _w ∈ G.neighborFinset x, |y x| := Finset.sum_le_sum fun w _ => hx w (Finset.mem_univ w)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree]
  exact le_of_mul_le_mul_right h2 hx0

/-- `log d ≤ 2 √d - 2` -/
theorem log_le_two {d : ℝ} (hd : 0 < d) : Real.log d ≤ 2 * √d - 2 := by
  have h1 : 0 < √d := Real.sqrt_pos.2 hd
  have h2 := Real.log_le_sub_one_of_pos h1
  have h3 : Real.log d = 2 * Real.log √d := by
    rw [Real.log_sqrt hd.le]; ring
  linarith

/-- `log d ≤ √d - 1/2` -/
theorem log_le_half {d : ℝ} (hd : 0 < d) : Real.log d ≤ √d - 1 / 2 := by
  have h1 : 0 < √d := Real.sqrt_pos.2 hd
  have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < √d / 2)
  have h3 : Real.log d = 2 * Real.log √d := by
    rw [Real.log_sqrt hd.le]; ring
  rw [Real.log_div h1.ne' two_ne_zero] at h2
  have h4 := Real.log_two_lt_d9
  linarith

/-- **Row 11 of Cazenave's table**: `rad ≤ 1 + R - log λ` for every positive eigenvalue `λ` of the adjacency matrix. -/
theorem row11 [DecidableRel G.Adj] (hG : G.Connected) [Nontrivial V] {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (G.adjMatrix ℝ).mulVecLin μ) (h0 : 0 < μ) :
    (G.radius.toNat : ℝ) ≤ 1 + randic G - Real.log μ := by
  obtain ⟨x, hx⟩ := eigenvalue_le hμ
  rw [abs_of_pos h0] at hx
  have h1 := randic_ge_radius hG x
  have h2 := log_le_half (h0.trans_le hx)
  have h3 := Real.log_le_log h0 hx
  linarith

/-- **Row 22 of Cazenave's table**: `diam ≤ 2 R - log λ`. -/
theorem row22 [DecidableRel G.Adj] (hG : G.Connected) [Nontrivial V] {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (G.adjMatrix ℝ).mulVecLin μ) (h0 : 0 < μ) :
    (G.diam : ℝ) ≤ 2 * randic G - Real.log μ := by
  obtain ⟨x, hx⟩ := eigenvalue_le hμ
  rw [abs_of_pos h0] at hx
  obtain ⟨a, b, hab⟩ := G.exists_dist_eq_diam
  have h1 := randic_ge_dist hG a b x
  rw [hab] at h1
  have h2 := log_le_two (h0.trans_le hx)
  have h3 := Real.log_le_log h0 hx
  linarith

/-- Ilić's theorem for graphs that are not paths or cycles: `R > rad` if some degree is at least three. -/
theorem radius_lt_randic [DecidableRel G.Adj] (hG : G.Connected) [Nontrivial V] {x : V} (hx : 3 ≤ G.degree x) :
    (G.radius.toNat : ℝ) < randic G := by
  have h1 := randic_ge_radius hG x
  have h2 : (1.7 : ℝ) ≤ √(G.degree x : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    have : (3 : ℝ) ≤ G.degree x := by exact_mod_cast hx
    linarith
  linarith

#print axioms randic_ge
#print axioms randic_ge_dist
#print axioms randic_ge_radius
#print axioms row11
#print axioms row22
#print axioms radius_lt_randic

end RandicRadius
