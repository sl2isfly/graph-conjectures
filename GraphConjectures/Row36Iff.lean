import GraphConjectures.Row36
import GraphConjectures.RandicRadius.Main

/-!
# All counterexamples to row 36

The inequality `rad ≤ R + max_v (√τ_v)^{1/4}` fails for a connected graph with `n ≥ 2` vertices if and only if the graph is a path,
`n` is even and `n ≥ 681 837 570`.
-/

open Finset SimpleGraph

namespace Row36

open RandicRadius

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-! ### The radius is at most `n/2` -/

theorem exists_centre (hG : G.Connected) [Nontrivial V] :
    ∃ a b, IsC G a b ∧ ∀ y, DC G a b y + 1 ≤ Fintype.card V := by
  classical
  have hc : Conn G := fun a b _ _ => hG.preconnected a b
  have hpos := dg_pos_of_connected hG
  have key : ∀ m, m + 1 ≤ Fintype.card V →
      ∃ (T : Finset V) (a b : V), T.card = m + 1 ∧ IsC G a b ∧ ∀ y ∈ T, DC G a b y ≤ m := by
    intro m
    induction m with
    | zero =>
      intro _
      obtain ⟨v⟩ := hG.nonempty
      exact ⟨{v}, v, v, by simp, IsC.self (hpos v), by
        intro y hy; rw [Finset.mem_singleton] at hy; rw [hy, DC_self, SimpleGraph.dist_self]⟩
    | succ m ih =>
      intro hm
      obtain ⟨T, a, b, hT, hab, hD⟩ := ih (by omega)
      -- a vertex outside `T` that is adjacent to a vertex of `T`
      obtain ⟨t, ht, y, hy, hty⟩ : ∃ t ∈ T, ∃ y, y ∉ T ∧ G.Adj t y := by
        obtain ⟨t₀, ht₀⟩ : T.Nonempty := by rw [← Finset.card_pos]; omega
        obtain ⟨y₀, hy₀⟩ : ∃ y, y ∉ T := by
          by_contra hcon
          push Not at hcon
          have : T = Finset.univ := Finset.eq_univ_iff_forall.2 hcon
          rw [this, Finset.card_univ] at hT; omega
        obtain ⟨p⟩ := hG.preconnected t₀ y₀
        induction p with
        | nil => exact absurd ht₀ hy₀
        | cons h q ihp =>
          rename_i u v w
          by_cases hv : v ∈ T
          · exact ihp hv hy₀
          · exact ⟨_, ht₀, v, hv, h⟩
      have h1 := DC_step (a := a) (b := b) hty
      have h2 := hD t ht
      obtain ⟨a', b', g1, g2, g3⟩ := half_steps hc hab (hpos y) 1
      refine ⟨insert y T, a', b', by rw [Finset.card_insert_of_notMem hy, hT], g1, fun z hz => ?_⟩
      rw [Finset.mem_insert] at hz
      rcases hz with rfl | hz
      · omega
      · have h3 := g2 z
        have h4 := hD z hz
        omega
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.2 hG.nonempty
  obtain ⟨T, a, b, hT, hab, hD⟩ := key (Fintype.card V - 1) (by omega)
  have hTu : T = Finset.univ := by
    rw [← Finset.card_eq_iff_eq_univ]; omega
  refine ⟨a, b, hab, fun y => ?_⟩
  have := hD y (by rw [hTu]; exact Finset.mem_univ y)
  omega

/-- if every vertex has distance at most `h` from `a`, the radius is at most `h` -/
theorem radius_le_of (hG : G.Connected) (a : V) {h : ℕ} (hh : ∀ y, G.dist a y ≤ h) : G.radius.toNat ≤ h := by
  have h1 : G.radius ≤ (h : ℕ∞) := by
    refine radius_le_eccent.trans ((eccent_le_iff a _).2 fun y => ?_)
    rw [← (hG.preconnected a y).coe_dist_eq_edist]
    exact_mod_cast hh y
  have h2 := ENat.toNat_le_toNat h1 (ENat.natCast_ne_top h)
  rwa [ENat.toNat_natCast] at h2

theorem two_radius_le (hG : G.Connected) [Nontrivial V] : 2 * G.radius.toNat ≤ Fintype.card V := by
  obtain ⟨a, b, hab, hD⟩ := exists_centre hG
  have : G.radius.toNat ≤ Fintype.card V / 2 := by
    refine radius_le_of hG a fun y => ?_
    have h1 := hD y
    rcases hab with ⟨rfl, _⟩ | hab
    · rw [DC_self] at h1; omega
    · have h2 := dist_adj (y := y) hab
      rw [DC_adj hab] at h1; omega
  omega

/-! ### Graphs with fewer vertices -/

/-- `(3/2 - √2)^8 ≤ 2/(n-2)` for `n ≤ 681 837 569` -/
theorem numeric' {t : ℝ} (ht : 2 / 681837567 ≤ t) : 3 / 2 - √2 ≤ (√t) ^ ((1 : ℝ) / 4) := by
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 ≤ √2 := Real.sqrt_nonneg _
  have hs1 : √2 < 3 / 2 := by nlinarith
  have ha : 0 < 3 / 2 - √2 := by linarith
  have e8 : (3 / 2 - √2) ^ 8 = (665857 - 470832 * √2) / 256 := by
    have e2 : (3 / 2 - √2) ^ 2 = 17 / 4 - 3 * √2 := by nlinarith
    have e4 : (3 / 2 - √2) ^ 4 = 577 / 16 - 51 / 2 * √2 := by
      calc (3 / 2 - √2) ^ 4 = ((3 / 2 - √2) ^ 2) ^ 2 := by ring
        _ = _ := by rw [e2]; nlinarith
    calc (3 / 2 - √2) ^ 8 = ((3 / 2 - √2) ^ 4) ^ 2 := by ring
      _ = _ := by rw [e4]; nlinarith
  have hlow : (665856.998046875 : ℝ) / 470832 ≤ √2 := by
    apply Real.le_sqrt_of_sq_le
    norm_num
  have h1 : (3 / 2 - √2) ^ 8 ≤ t := by
    refine le_trans ?_ ht
    rw [e8]
    have h2 : (665857 - 470832 * √2) * (665857 + 470832 * √2) = 1 := by nlinarith
    have h3 : 681837567 / 512 ≤ 665857 + 470832 * √2 := by
      rw [div_le_iff₀ (by norm_num)] at hlow
      linarith
    have h4 : 0 < 665857 - 470832 * √2 := by nlinarith
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith
  have ht0 : 0 ≤ t := le_trans (by norm_num) ht
  have h5 : (3 / 2 - √2) ^ 4 ≤ √t := by
    apply Real.le_sqrt_of_sq_le
    calc ((3 / 2 - √2) ^ 4) ^ 2 = (3 / 2 - √2) ^ 8 := by ring
      _ ≤ t := h1
  calc 3 / 2 - √2 = ((3 / 2 - √2) ^ 4) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; norm_num
    _ ≤ (√t) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) h5 (by norm_num)

theorem temp_nonneg [DecidableRel G.Adj] (v : V) : 0 ≤ (√(temperature G v)) ^ ((1 : ℝ) / 4) :=
  Real.rpow_nonneg (Real.sqrt_nonneg _) _

/-- Row 36 is true for all connected graphs with fewer than `681 837 570` vertices. -/
theorem holds_below [DecidableRel G.Adj] (hG : G.Connected) [Nontrivial V] (hn : Fintype.card V < 681837570) :
    ∃ v, (G.radius.toNat : ℝ) ≤ randic G + (√(temperature G v)) ^ ((1 : ℝ) / 4) := by
  obtain ⟨x, -, hx⟩ := Finset.exists_max_image Finset.univ (fun v => G.degree v) (Finset.univ_nonempty (α := V))
  refine ⟨x, ?_⟩
  have h0 := temp_nonneg (G := G) x
  rcases Nat.lt_or_ge (G.degree x) 3 with h3 | h3
  swap
  · linarith [radius_lt_randic hG h3]
  have hdx := dg_pos_of_connected hG x
  rw [dg_eq] at hdx
  rcases (by omega : G.degree x = 1 ∨ G.degree x = 2) with h1 | h2
  · -- all degrees are one: a single edge
    have hdx1 : dg G x = 1 := by rw [dg_eq]; exact h1
    obtain ⟨y, hy⟩ := exists_leaf hdx1
    have hxy := leaf_adj hy
    have hdy : dg G y = 1 := by
      have a1 := dg_pos hxy.symm
      have a2 := hx y (Finset.mem_univ y)
      rw [dg_eq] at a1 ⊢; omega
    have hy' : nb G y = {x} := leaf_of_dg_one hdy hxy
    have hrad : G.radius.toNat ≤ 1 := by
      refine radius_le_of hG x fun z => ?_
      by_contra hcon
      have hzx : z ≠ x := by rintro rfl; rw [SimpleGraph.dist_self] at hcon; omega
      have b1 := dist_leaf hy (hG.preconnected x z) hzx
      have hzy : z ≠ y := by rintro rfl; rw [SimpleGraph.dist_self] at b1; omega
      have b2 := dist_leaf hy' (hG.preconnected y z) hzy
      omega
    have hR := R_ge_sqrt G (x := x) (fun u => by rw [dg_eq, dg_eq]; exact hx u (Finset.mem_univ u))
    rw [hdx1, ← randic_eq] at hR
    have : (G.radius.toNat : ℝ) ≤ 1 := by exact_mod_cast hrad
    push_cast at hR
    rw [Real.sqrt_one] at hR
    linarith
  · have hR := randic_ge_radius hG x
    rw [h2] at hR
    push_cast at hR
    have hn3 : 3 ≤ Fintype.card V := by
      have := G.degree_lt_card_verts x; omega
    have hτ : 2 / 681837567 ≤ temperature G x := by
      unfold temperature
      rw [h2]
      push_cast
      have a1 : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn3
      have a2 : (Fintype.card V : ℝ) ≤ 681837569 := by exact_mod_cast (by omega : Fintype.card V ≤ 681837569)
      apply div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    have := numeric' hτ
    linarith

/-! ### Connected graphs in which all degrees are at most two -/

/-- all degrees equal two: a cycle -/
theorem R_two_regular (h : ∀ v, dg G v = 2) : R G = Fintype.card V / 2 := by
  have h2 : gg 2 * gg 2 = 1 / 2 := by
    have := gg_sq 2; push_cast at this; linarith
  unfold R
  have : ∀ u, ∑ v ∈ nb G u, gg (dg G u) * gg (dg G v) = 1 := by
    intro u
    rw [Finset.sum_congr rfl fun v _ => by rw [h u, h v, h2], Finset.sum_const, nsmul_eq_mul]
    change (dg G u : ℝ) * _ = 1
    rw [h u]; norm_num
  rw [Finset.sum_congr rfl fun u _ => this u]
  simp

/-- A connected graph with a vertex of degree one and all degrees at most two is a path. -/
theorem iso_of_leaf (hG : G.Connected) (h2 : ∀ v, dg G v ≤ 2) {l : V} (hl : dg G l = 1) {n : ℕ}
    (hn : Fintype.card V = n) : Nonempty (G ≃g pathGraph n) := by
  classical
  -- the distance from `l` determines the vertex
  have hinj : ∀ i v w, G.dist l v = i → G.dist l w = i → v = w := by
    intro i
    induction i with
    | zero =>
      intro v w hv hw
      rw [(hG.preconnected l v).dist_eq_zero_iff] at hv
      rw [(hG.preconnected l w).dist_eq_zero_iff] at hw
      rw [← hv, ← hw]
    | succ i ih =>
      intro v w hv hw
      have hvl : v ≠ l := by rintro rfl; rw [SimpleGraph.dist_self] at hv; omega
      have hwl : w ≠ l := by rintro rfl; rw [SimpleGraph.dist_self] at hw; omega
      obtain ⟨p, hp, hdp⟩ := step (hG.preconnected v l) hvl
      obtain ⟨q, hq, hdq⟩ := step (hG.preconnected w l) hwl
      rw [SimpleGraph.dist_comm, SimpleGraph.dist_comm (u := v)] at hdp
      rw [SimpleGraph.dist_comm, SimpleGraph.dist_comm (u := w)] at hdq
      have hpq : p = q := ih p q (by omega) (by omega)
      subst hpq
      by_contra hne
      by_cases hpl : p = l
      · have := dg_ge_two hp.symm hq.symm hne
        rw [hpl] at this; omega
      · obtain ⟨o, ho, hdo⟩ := step (hG.preconnected p l) hpl
        rw [SimpleGraph.dist_comm, SimpleGraph.dist_comm (u := p)] at hdo
        have h3 : ({o, v, w} : Finset V) ⊆ nb G p := by
          intro z hz
          rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact mem_nb.2 ho
          · exact mem_nb.2 hp.symm
          · exact mem_nb.2 hq.symm
        have h4 := Finset.card_le_card h3
        rw [Finset.card_eq_three.2 ⟨o, v, w, by rintro rfl; omega, by rintro rfl; omega, hne, rfl⟩] at h4
        have := h2 p
        unfold dg at this; omega
  -- all distances are smaller than `n`
  have hsurj : ∀ i v, G.dist l v = i → ∀ j ≤ i, ∃ w, G.dist l w = j := by
    intro i
    induction i with
    | zero => intro v hv j hj; exact ⟨v, by omega⟩
    | succ i ih =>
      intro v hv j hj
      rcases Nat.eq_or_lt_of_le hj with rfl | hj
      · exact ⟨v, hv⟩
      · have hvl : v ≠ l := by rintro rfl; rw [SimpleGraph.dist_self] at hv; omega
        obtain ⟨p, hp, hdp⟩ := step (hG.preconnected v l) hvl
        rw [SimpleGraph.dist_comm, SimpleGraph.dist_comm (u := v)] at hdp
        exact ih p (by omega) j (by omega)
  have hlt : ∀ v, G.dist l v < n := by
    intro v
    choose f hf using fun j : Fin (G.dist l v + 1) => hsurj _ v rfl j (by omega)
    have hfi : Function.Injective f := by
      intro a b hab
      have h1 := hf a
      have h2 := hf b
      rw [hab] at h1
      exact Fin.ext (by omega)
    have := Fintype.card_le_of_injective f hfi
    rw [Fintype.card_fin, hn] at this
    omega
  let f : V → Fin n := fun v => ⟨G.dist l v, hlt v⟩
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨fun v w hvw => hinj _ v w rfl (congrArg Fin.val hvw).symm, by rw [hn, Fintype.card_fin]⟩
  refine ⟨⟨Equiv.ofBijective f hf, ?_⟩⟩
  intro v w
  simp only [Equiv.ofBijective_apply]
  rw [pathGraph_adj]
  simp only [f]
  have near : ∀ {v w}, G.dist l v + 1 = G.dist l w → G.Adj v w := by
    intro v w hvw
    have hwl : w ≠ l := by rintro rfl; rw [SimpleGraph.dist_self] at hvw; omega
    obtain ⟨p, hp, hdp⟩ := step (hG.preconnected w l) hwl
    rw [SimpleGraph.dist_comm, SimpleGraph.dist_comm (u := w)] at hdp
    have : p = v := hinj _ p v rfl (by omega)
    rw [← this]; exact hp.symm
  constructor
  · rintro (h | h)
    · exact near h
    · exact (near h).symm
  · intro h
    have a1 := dist_adj' (y := l) h
    have a2 := dist_adj' (y := l) h.symm
    have a3 : G.dist l v ≠ G.dist l w := fun hh => h.ne (hinj _ v w rfl hh.symm)
    omega

/-! ### Isomorphic graphs -/

section iso
variable {W : Type*} [Fintype W] [DecidableEq W] {G' : SimpleGraph W}

theorem nb_iso (e : G ≃g G') (v : V) : nb G' (e v) = (nb G v).map e.toEquiv.toEmbedding := by
  ext w
  rw [Finset.mem_map, mem_nb]
  constructor
  · intro h
    refine ⟨e.symm w, ?_, by simp⟩
    rw [mem_nb, ← e.map_adj_iff]; simpa using h
  · rintro ⟨u, hu, rfl⟩
    rw [mem_nb] at hu
    exact e.map_adj_iff.2 hu

theorem dg_iso (e : G ≃g G') (v : V) : dg G' (e v) = dg G v := by
  unfold dg; rw [nb_iso e v, Finset.card_map]

theorem R_iso (e : G ≃g G') : R G' = R G := by
  unfold R
  congr 1
  rw [← Equiv.sum_comp e.toEquiv]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h1 : nb G' (e.toEquiv u) = (nb G u).map e.toEquiv.toEmbedding := nb_iso e u
  rw [h1, Finset.sum_map]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h2 : dg G' (e.toEquiv u) = dg G u := dg_iso e u
  have h3 : dg G' (e.toEquiv.toEmbedding v) = dg G v := dg_iso e v
  rw [h2, h3]

theorem radius_iso (e : G ≃g G') : G'.radius = G.radius := by
  rw [radius_eq_iInf_iSup_edist, radius_eq_iInf_iSup_edist]
  refine (Equiv.iInf_congr e.toEquiv fun u => ?_).symm
  refine (Equiv.iSup_congr e.toEquiv fun v => ?_).symm
  exact e.edist_eq u v

end iso

/-- **All counterexamples to row 36.**  For a connected graph `G` with `n ≥ 2` vertices the inequality
`rad ≤ R + (√τ_v)^{1/4}` fails for all vertices `v` if and only if `G` is a path, `n` is even and `n ≥ 681 837 570`. -/
theorem row36_iff [DecidableRel G.Adj] (hG : G.Connected) [Nontrivial V] :
    (∀ v, randic G + (√(temperature G v)) ^ ((1 : ℝ) / 4) < (G.radius.toNat : ℝ)) ↔
      Nonempty (G ≃g pathGraph (Fintype.card V)) ∧ Even (Fintype.card V) ∧ 681837570 ≤ Fintype.card V := by
  have hn2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  constructor
  · intro h
    have hRr : randic G < (G.radius.toNat : ℝ) := by
      obtain ⟨v⟩ := hG.nonempty
      linarith [h v, temp_nonneg (G := G) v]
    have hrad := two_radius_le hG
    have hradR : (G.radius.toNat : ℝ) ≤ (Fintype.card V : ℝ) / 2 := by
      have : ((2 * G.radius.toNat : ℕ) : ℝ) ≤ Fintype.card V := by exact_mod_cast hrad
      push_cast at this; linarith
    have hd2 : ∀ v, dg G v ≤ 2 := by
      intro v
      by_contra hcon
      have := radius_lt_randic hG (x := v) (by rw [← dg_eq]; omega)
      linarith
    -- a vertex of degree one
    obtain ⟨l, hl⟩ : ∃ l, dg G l = 1 := by
      by_contra hcon
      push Not at hcon
      have h3 : ∀ v, dg G v = 2 := fun v => by
        have := hd2 v; have := hcon v; have := dg_pos_of_connected hG v; omega
      have := R_two_regular h3
      rw [← randic_eq] at this
      linarith
    have hbig : 681837570 ≤ Fintype.card V := by
      by_contra hcon
      obtain ⟨v, hv⟩ := holds_below hG (by omega)
      linarith [h v]
    obtain ⟨e⟩ := iso_of_leaf hG hd2 hl rfl
    refine ⟨⟨e⟩, ?_, hbig⟩
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    -- the ends of the path have distance `n - 1`
    have hn0 : Fintype.card V ≠ 0 := by omega
    set a : V := e.symm ⟨0, by omega⟩ with ha
    set b : V := e.symm ⟨Fintype.card V - 1, by omega⟩ with hb
    have hab : (Fintype.card V : ℝ) - 1 ≤ G.dist a b := by
      have h1 : ((Fintype.card V - 1 : ℕ) : ℕ∞) ≤ G.edist a b := by
        rw [← e.edist_eq, ha, hb]
        simp only [RelIso.apply_symm_apply]
        exact edist_ge _ _ (Or.inl (by simp))
      rw [← (hG.preconnected a b).coe_dist_eq_edist] at h1
      have h2 : Fintype.card V - 1 ≤ G.dist a b := by exact_mod_cast h1
      have h3 : Fintype.card V ≤ G.dist a b + 1 := by omega
      have : (Fintype.card V : ℝ) ≤ G.dist a b + 1 := by exact_mod_cast h3
      linarith
    -- a vertex of degree two
    obtain ⟨x, hx⟩ : ∃ x, dg G x = 2 := by
      by_contra hcon
      push Not at hcon
      have h1 : ∀ v, dg G v = 1 := fun v => by
        have := hd2 v; have := hcon v; have := dg_pos_of_connected hG v; omega
      obtain ⟨u, hu⟩ := exists_leaf hl
      have hlu := leaf_adj hu
      have hu' := leaf_of_dg_one (h1 u) hlu
      have hall : ∀ z, G.dist l z ≤ 1 := by
        intro z
        by_contra hcon2
        have hzx : z ≠ l := by rintro rfl; rw [SimpleGraph.dist_self] at hcon2; omega
        have b1 := dist_leaf hu (hG.preconnected l z) hzx
        have hzy : z ≠ u := by rintro rfl; rw [SimpleGraph.dist_self] at b1; omega
        have b2 := dist_leaf hu' (hG.preconnected u z) hzy
        omega
      have h5 := radius_le_of hG l hall
      have h6 : (Finset.univ : Finset V) ⊆ {l, u} := by
        intro z _
        rw [Finset.mem_insert, Finset.mem_singleton]
        by_contra hcon2
        push Not at hcon2
        have b1 := dist_leaf hu (hG.preconnected l z) hcon2.1
        have b2 := (hG.preconnected u z).pos_dist_of_ne hcon2.2.symm
        have := hall z
        omega
      have h7 := (Finset.card_le_card h6).trans Finset.card_le_two
      rw [Finset.card_univ] at h7
      omega
    have hR := randic_ge_dist hG a b x
    rw [← dg_eq, hx] at hR
    push_cast at hR
    have hs : (1.4 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
    have h8 : (G.radius.toNat : ℝ) ≤ ((Fintype.card V : ℝ) - 1) / 2 := by
      obtain ⟨m, hm⟩ := hodd
      have : 2 * G.radius.toNat + 1 ≤ Fintype.card V := by omega
      have : ((2 * G.radius.toNat + 1 : ℕ) : ℝ) ≤ Fintype.card V := by exact_mod_cast this
      push_cast at this; linarith
    linarith
  · rintro ⟨⟨e⟩, ⟨m, hm⟩, hbig⟩ v
    have hm' : Fintype.card V = 2 * m := by omega
    rw [hm'] at e
    obtain ⟨_, h1⟩ := counterexample (m := m) (by omega)
    have h2 := h1 (e v)
    have hr : (pathGraph (2 * m)).radius = G.radius := radius_iso e
    have hR : randic (pathGraph (2 * m)) = randic G := by
      rw [randic_eq, randic_eq]; exact R_iso e
    have ht : temperature (pathGraph (2 * m)) (e v) = temperature G v := by
      unfold temperature
      rw [← dg_eq, ← dg_eq, dg_iso e v, Fintype.card_fin, hm']
    rw [hr, hR, ht] at h2
    exact h2

#print axioms holds_below
#print axioms row36_iff

end Row36
