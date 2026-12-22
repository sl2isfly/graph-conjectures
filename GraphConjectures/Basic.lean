import Mathlib

/-! Definitions that are shared by several files. -/

open Finset SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The weight `1/√(d_u d_v)` of a pair of vertices. -/
noncomputable def randicWeight (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun u v => 1 / √((G.degree u : ℝ) * G.degree v), fun u v => by simp only [mul_comm]⟩ e

/-- The Randić index `R(G) = ∑_{uv ∈ E(G)} 1/√(d_u d_v)`. -/
noncomputable def randic [DecidableEq V] : ℝ := ∑ e ∈ G.edgeFinset, randicWeight G e

/-- The "temperature" `d_v / (n - d_v)` of a vertex. -/
noncomputable def temperature (v : V) : ℝ := (G.degree v : ℝ) / (Fintype.card V - G.degree v)

@[simp] theorem randicWeight_mk (u v : V) :
    randicWeight G s(u, v) = 1 / √((G.degree u : ℝ) * G.degree v) := rfl

theorem randicWeight_nonneg (e : Sym2 V) : 0 ≤ randicWeight G e := by
  induction e with
  | _ u v => simp only [randicWeight_mk]; positivity
