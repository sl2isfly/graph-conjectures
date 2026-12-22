import GraphConjectures.Bound44.Phi

/-! Polynomial inequalities for Bound 44.  Each proof is an explicit certificate: the polynomial is
written as a sum of products of non-negative quantities. -/

namespace Bound44

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

theorem low_N0 {x h k N : ℝ}
    (h0 : 0 ≤ x - 3)
    (h1 : 0 ≤ h - x)
    (h2 : 0 ≤ k)
    (h3 : 0 ≤ N - 2*h*x + 2*h + k*x - k + x^2 - 2*x)
    (c0 : 0 ≤ -2*h*k + k + x - 1)
    : 0 ≤ ((x-1)*((2*h-x)-k))*N*(2*h-x)-(x*Phi h x x-N)*(N-k*(2*h-1)) := by
  obtain ⟨u, e0⟩ : ∃ y : ℝ, y = x - 3 := ⟨_, rfl⟩
  obtain ⟨e, e1⟩ : ∃ y : ℝ, y = h - x := ⟨_, rfl⟩
  obtain ⟨k', e2⟩ : ∃ y : ℝ, y = k := ⟨_, rfl⟩
  obtain ⟨n, e3⟩ : ∃ y : ℝ, y = N - 2*h*x + 2*h + k*x - k + x^2 - 2*x := ⟨_, rfl⟩
  rw [← e0] at h0
  rw [← e1] at h1
  rw [← e2] at h2
  rw [← e3] at h3
  obtain ⟨G0, k0⟩ : ∃ y : ℝ, y = -2*e*k' - 2*k'*u - 5*k' + u + 2 := ⟨_, rfl⟩
  have g0 : 0 ≤ G0 := by subst k0 e0 e1 e2 e3; linarith [c0]
  have q_x : x = u + 3 := by subst e0 e1 e2 e3; ring
  have q_h : h = e + u + 3 := by subst e0 e1 e2 e3; ring
  have q_k : k = k' := by subst e0 e1 e2 e3; ring
  have q_N : N = n + u + (u + 2)*(2*e - k' + u + 3) + 3 := by subst e0 e1 e2 e3; ring
  have key : (0 : ℝ) ≤
      3 * n * G0 + u * n * G0 + 6 * u^3 * e * k' + 60 * e * k' + u^4 * k' + 18 * u^2 * e^2 +
      u^2 * k' * n + 34 * e^2 + 10 * u^2 * k'^2 + 16 * u^2 * e + n^2 + 2 * u^2 * e * k'^2 +
      12 * e^3 * k' + 8 * e * n + 10 * u * e * k'^2 + 42 * u * e + 9 * u^3 * k' + 29 * u * k'^2 +
      36 * u * e^2 * k' + 2 * u^3 * e + 50 * e^2 * k' + 29 * u^2 * k' + 3 * n + 18 * k' +
      38 * u^2 * e * k' + 2 * u^3 * e^2 + 2 * u * k' * n + 36 * e + 2 * u * e^2 * n +
      6 * u^2 * e^2 * k' + 12 * e * k'^2 + 4 * u * e^3 * k' + 8 * e^3 + 2 * e^2 * n +
      82 * u * e * k' + 4 * u^2 * e^3 + 39 * u * k' + 46 * u * e^2 + 26 * k'^2 + u * n +
      u^3 * k'^2 + 12 * u * e^3 + 4 * u * e * n := by
    positivity
  refine key.trans_eq ?_
  rw [q_x, q_h, q_k, q_N]
  subst k0
  unfold Phi
  ring

theorem low_N1 {x h k N : ℝ}
    (h0 : 0 ≤ x - 3)
    (h1 : 0 ≤ h - x)
    (h2 : 0 ≤ k)
    (h3 : 0 ≤ N - 2*h*x + 2*h + k*x - k + x^2 - 2*x)
    (c0 : 0 ≤ -2*h*k + k + x - 1)
    : 0 ≤ ((x-1)*((2*h-x)-k))*N*(2*h-(x+1))-(x*Phi h x (x+1)-N)*(N-k*(2*h-1)) := by
  obtain ⟨u, e0⟩ : ∃ y : ℝ, y = x - 3 := ⟨_, rfl⟩
  obtain ⟨e, e1⟩ : ∃ y : ℝ, y = h - x := ⟨_, rfl⟩
  obtain ⟨k', e2⟩ : ∃ y : ℝ, y = k := ⟨_, rfl⟩
  obtain ⟨n, e3⟩ : ∃ y : ℝ, y = N - 2*h*x + 2*h + k*x - k + x^2 - 2*x := ⟨_, rfl⟩
  rw [← e0] at h0
  rw [← e1] at h1
  rw [← e2] at h2
  rw [← e3] at h3
  obtain ⟨G0, k0⟩ : ∃ y : ℝ, y = -2*e*k' - 2*k'*u - 5*k' + u + 2 := ⟨_, rfl⟩
  have g0 : 0 ≤ G0 := by subst k0 e0 e1 e2 e3; linarith [c0]
  have q_x : x = u + 3 := by subst e0 e1 e2 e3; ring
  have q_h : h = e + u + 3 := by subst e0 e1 e2 e3; ring
  have q_k : k = k' := by subst e0 e1 e2 e3; ring
  have q_N : N = n + u + (u + 2)*(2*e - k' + u + 3) + 3 := by subst e0 e1 e2 e3; ring
  have key : (0 : ℝ) ≤
      3 * n * G0 + u * n * G0 + 6 * u^3 * e * k' + 64 * e * k' + u^4 * k' + 14 * u^2 * e^2 +
      u^2 * k' * n + 18 * e^2 + 9 * u^2 * k'^2 + n^2 + 2 * u^2 * e * k'^2 + 2 * k' * n +
      12 * e^3 * k' + 4 * e * n + 10 * u * e * k'^2 + 8 * u^3 * k' + 25 * u * k'^2 +
      36 * u * e^2 * k' + 50 * e^2 * k' + 22 * u^2 * k' + 3 * n + 6 * k' + 40 * u^2 * e * k' +
      2 * u^3 * e^2 + 3 * u * k' * n + 2 * u * e^2 * n + 6 * u^2 * e^2 * k' + 12 * e * k'^2 +
      4 * u * e^3 * k' + 8 * e^3 + 2 * e^2 * n + 88 * u * e * k' + 4 * u^2 * e^3 + 23 * u * k' +
      30 * u * e^2 + 22 * k'^2 + u * n + u^3 * k'^2 + 12 * u * e^3 + 2 * u * e * n := by
    positivity
  refine key.trans_eq ?_
  rw [q_x, q_h, q_k, q_N]
  subst k0
  unfold Phi
  ring

theorem low_N2 {x h b k N : ℝ}
    (h0 : 0 ≤ x - 3)
    (h1 : 0 ≤ h - x)
    (h2 : 0 ≤ k)
    (h3 : 0 ≤ N - 2*h*x + 2*h + k*x - k + x^2 - 2*x)
    (h4 : 0 ≤ b - x - 2)
    (c0 : 0 ≤ -2*h*k + k + x - 1)
    (c1 : 0 ≤ -b + 2*h - 1)
    : 0 ≤ ((x-1)*((2*h-x)-k))*N*(2*h-b)-(x*Phi h x b-N)*(N-k*(2*h-1)) := by
  obtain ⟨u, e0⟩ : ∃ y : ℝ, y = x - 3 := ⟨_, rfl⟩
  obtain ⟨e, e1⟩ : ∃ y : ℝ, y = h - x := ⟨_, rfl⟩
  obtain ⟨k', e2⟩ : ∃ y : ℝ, y = k := ⟨_, rfl⟩
  obtain ⟨n, e3⟩ : ∃ y : ℝ, y = N - 2*h*x + 2*h + k*x - k + x^2 - 2*x := ⟨_, rfl⟩
  obtain ⟨v, e4⟩ : ∃ y : ℝ, y = b - x - 2 := ⟨_, rfl⟩
  rw [← e0] at h0
  rw [← e1] at h1
  rw [← e2] at h2
  rw [← e3] at h3
  rw [← e4] at h4
  obtain ⟨G0, k0⟩ : ∃ y : ℝ, y = -2*e*k' - 2*k'*u - 5*k' + u + 2 := ⟨_, rfl⟩
  have g0 : 0 ≤ G0 := by subst k0 e0 e1 e2 e3 e4; linarith [c0]
  obtain ⟨G1, k1⟩ : ∃ y : ℝ, y = 2*e + u - v := ⟨_, rfl⟩
  have g1 : 0 ≤ G1 := by subst k1 e0 e1 e2 e3 e4; linarith [c1]
  have q_x : x = u + 3 := by subst e0 e1 e2 e3 e4; ring
  have q_h : h = e + u + 3 := by subst e0 e1 e2 e3 e4; ring
  have q_b : b = u + v + 5 := by subst e0 e1 e2 e3 e4; ring
  have q_k : k = k' := by subst e0 e1 e2 e3 e4; ring
  have q_N : N = n + u + (u + 2)*(2*e - k' + u + 3) + 3 := by subst e0 e1 e2 e3 e4; ring
  have key : (0 : ℝ) ≤
      7 * u^2 * k' * G1 + 2 * n * (e - v - 1)^2 + 4 * k'^2 * G1 + 4 * u * k'^2 * G1 +
      u^3 * k' * G1 + u^2 * k'^2 * G1 + (1/2) * u * n * (2*e - v - 3)^2 +
      (5/2) * G1 * (e - v - 1)^2 + (1/8) * v * G0 * (2*e - v - 3)^2 + u^2 * e^2 * G1 +
      u^2 * G1 * (e - v - 1)^2 + (1/2) * u^2 * v * (2*e - v - 3)^2 + (3/8) * G1 * (2*e - v - 3)^2 +
      u * G0 * (2*e - v - 3)^2 + u * G0 * (e - v - 1)^2 + (3/8) * e * v^2 * G0 +
      10 * e^2 * k' * G1 + 3 * u * v * (2*e - v - 3)^2 + (21/4) * u * G1 * (e - v - 1)^2 +
      (1/16) * k' * v * G1 * (e - v)^2 + (1/2) * u * n * G0 + e * n * G0 + (5/2) * n * G0 +
      6 * u * e * v * G0 + 3 * (2*e - v - 3)^2 + 15 * v * G0 + (9/8) * G0 * (2*e - v - 3)^2 +
      3 * v^2 * G0 + (3/16) * u * G1 * (2*e - v - 3)^2 + 13 * u * e * k' + (1/2) * u^2 * v^3 +
      e^3 * k' + (21/8) * k' + (15/4) * u * k' * v^2 + 29 * u^2 * k' + (27/4) +
      2 * u^2 * e * k' * v + 2 * e^2 * k' * n + (1/16) * e^2 * k' * v^2 + 4 * u^3 * e * k' +
      (121/8) * u * e + (237/16) * u * v + (25/8) * e * k' * v^2 + 17 * u * k'^2 +
      (15/8) * u * e * k' * v^2 + (1/2) * u^2 * n + (9/16) * u^2 * v^2 + (87/4) * u * k' * v +
      u^2 * k' * v^2 + u * e * k' * n + (15/16) * u * e^2 * k' * v + (3/2) * k' * n + 8 * n +
      18 * u + (7/8) * e^3 * k' * v + (315/8) * k' * v + u * k' * n * v + (3/16) * u * k' * v^3 +
      (185/8) * v + 32 * u * e^2 * k' + (35/4) * e * k' + (1/2) * u * e * v + n * v^2 +
      (17/16) * u^2 + (71/8) * u * v^2 + (5/4) * u^2 * e * v + (5/8) * k' * v^3 +
      (1/2) * u * k' * n + 21 * u * e^2 + 18 * k'^2 + 4 * u^2 * k'^2 + n^2 + (21/8) * v^3 +
      16 * u^2 * e^2 * k' + 2 * k' * n * v + 5 * n * v + (157/4) * e + (51/4) * u^2 * e +
      (27/8) * k' * v^2 + 4 * e * k' * n + 14 * u * e^3 * k' + 3 * u^2 * e^2 +
      (1/2) * e^2 * k' * v + (43/2) * v^2 + (1/2) * u * n * v^2 + 2 * u * e * k'^2 + 4 * e * k'^2 +
      u^3 * v + (7/4) * e * k' * v + 4 * u * e * k' * v + (31/8) * u^2 * v + (37/16) * u * v^3 +
      (181/4) * u * k' + 7 * u^2 * k' * v + (1/16) * k' * v^4 + (91/2) * e^2 * k' + u^3 +
      2 * e * n + 5 * u * e * n := by
    positivity
  refine key.trans_eq ?_
  rw [q_x, q_h, q_b, q_k, q_N]
  subst k0 k1
  unfold Phi
  ring

theorem low_Nm {x h b k N : ℝ}
    (h0 : 0 ≤ -b + x - 1)
    (h1 : 0 ≤ b - 2)
    (h2 : 0 ≤ h - x)
    (h3 : 0 ≤ k)
    (h4 : 0 ≤ N - 2*h*x + 2*h + k*x - k + x^2 - 2*x)
    (c0 : 0 ≤ -2*h*k + k + x - 1)
    : 0 ≤ ((x-1)*((2*h-x)-k))*N*(2*h-b)-(x*Phi h x b-N)*(N-k*(2*h-1)) := by
  obtain ⟨v, e0⟩ : ∃ y : ℝ, y = -b + x - 1 := ⟨_, rfl⟩
  obtain ⟨w, e1⟩ : ∃ y : ℝ, y = b - 2 := ⟨_, rfl⟩
  obtain ⟨e, e2⟩ : ∃ y : ℝ, y = h - x := ⟨_, rfl⟩
  obtain ⟨k', e3⟩ : ∃ y : ℝ, y = k := ⟨_, rfl⟩
  obtain ⟨n, e4⟩ : ∃ y : ℝ, y = N - 2*h*x + 2*h + k*x - k + x^2 - 2*x := ⟨_, rfl⟩
  rw [← e0] at h0
  rw [← e1] at h1
  rw [← e2] at h2
  rw [← e3] at h3
  rw [← e4] at h4
  obtain ⟨G0, k0⟩ : ∃ y : ℝ, y = -2*e*k' - 2*k'*v - 2*k'*w - 5*k' + v + w + 2 := ⟨_, rfl⟩
  have g0 : 0 ≤ G0 := by subst k0 e0 e1 e2 e3 e4; linarith [c0]
  have q_x : x = v + w + 3 := by subst e0 e1 e2 e3 e4; ring
  have q_h : h = e + v + w + 3 := by subst e0 e1 e2 e3 e4; ring
  have q_b : b = w + 2 := by subst e0 e1 e2 e3 e4; ring
  have q_k : k = k' := by subst e0 e1 e2 e3 e4; ring
  have q_N : N = n + v + w + (v + w + 2)*(2*e - k' + v + w + 3) + 3 := by subst e0 e1 e2 e3 e4; ring
  have key : (0 : ℝ) ≤
      5 * G0 * (2*e - 1)^2 + w * n * G0 + v^3 * G0 + 6 * k' * (4*e - 1)^2 + v * n * G0 +
      4 * n * G0 + 3 * v * k' * (4*e - 1)^2 + 3 * v^2 * G0 + (17/4) * v * G0 * (e - 1)^2 +
      10 * w * e * k'^2 + 2 * v * e^2 * n + 15 * v^2 * k'^2 + 4 * w^3 * e + 136 * e +
      (41/2) * v * w * e^2 * k' + (257/2) * v^2 * e + 36 * w^2 * e * k' + 10 * v^3 * w * e +
      (451/4) * v * w + 11 * v * n + 12 * v * e^3 + 10 * v * e * n + 26 * v * w * k'^2 +
      (29/2) * v^2 * e^2 * k' + v * w * k' * n + 11 * w^2 * k'^2 + 2 * w^3 * e^2 + w^4 * k' +
      v^4 * k' + 2 * e^2 * n + w^2 * k' * n + 14 * e^2 * k' + 7 * n + (129/4) * v * e^2 * k' +
      34 * v * w^2 * e + 2 * v^3 * k'^2 + (463/4) * v^2 + v^2 * w * n + 4 * v * w * e * k'^2 +
      6 * v^2 * w^2 * k' + 4 * w * e^3 * k' + 26 * v^3 * w + 30 * k'^2 + (1/4) * v * k' +
      2 * w * e^2 * n + 16 * v * w^2 * e * k' + 2 * e * k' * n + 12 * e * k'^2 + 3 * k' * n +
      2 * v * w^3 * e + 32 * w * e * k' + 66 * v^2 * w * e + 4 * v^3 * e * k' + 3 * v * w^3 +
      v^3 * n + (223/4) * v * w * e^2 + 14 * v^2 * w * e^2 + 18 * w^2 + 6 * w * e * n +
      10 * v * e * k'^2 + 28 * v * w^2 * k' + 37 * v * k'^2 + 213 * v * e + 2 * v^2 * e * n +
      7 * v^2 * e * k' + 10 * w^3 * k' + 33 * w * k' + (73/2) * v * w * k' + 16 * v^2 * w * k' +
      6 * w^2 * e^2 * k' + 3 * v^4 * w + (305/2) * v * w * e + 2 * w * n + 76 * w * e^2 * k' +
      30 * w^2 * k' + 44 + 8 * e^3 + 11 * v^4 + (99/2) * v * e^2 + (1/2) * v^2 * k' + 3 * v^3 * k' +
      43 * v * w * e * k' + 6 * w^3 * e * k' + 2 * e * k' + 7 * k' + (243/2) * v +
      2 * w^2 * e * k'^2 + 12 * e * n + 10 * v * w^2 * e^2 + v * k' * n + 4 * v^4 * e +
      124 * w * e + (25/2) * v * e^3 * k' + 3 * v * w * n + 5 * v * w^3 * k' + 33 * v * w^2 +
      2 * v^2 * e * k'^2 + 10 * e^2 + (135/4) * v^2 * e^2 + 8 * v^2 * w^2 * e + 33 * w * k'^2 +
      4 * v * w^2 * k'^2 + 8 * v * w * e^3 + 5 * v^2 * w * k'^2 + 4 * w^2 * e^3 + 2 * w^3 + 49 * w +
      6 * v^3 * e^2 + 84 * v^2 * w + 22 * w^2 * e^2 + 18 * v^2 * w^2 + 12 * w * e^3 + w^3 * k'^2 +
      3 * w * k' * n + n^2 + 42 * w * e^2 + v^5 + 2 * v * w * e * n + 3 * v^3 * w * k' +
      6 * v^2 * n + 4 * v^2 * e^3 + 36 * v^3 * e + 36 * w^2 * e + v^2 * w^3 + 52 * e^3 * k' +
      3 * v^3 * w^2 + 51 * v^3 + 12 * v^2 * w * e * k' := by
    positivity
  refine key.trans_eq ?_
  rw [q_x, q_h, q_b, q_k, q_N]
  subst k0
  unfold Phi
  ring

theorem low_K2 {x h b : ℝ}
    (h0 : 0 ≤ x - 3)
    (h1 : 0 ≤ h - x)
    (h2 : 0 ≤ b - x - 2)
    : 0 ≤ 8*h*((2*h-x)*(x-1))*(2*h-b)-(2*h-1)*(4*x*Phi h x b-x-2*((2*h-x)*(x-1))) := by
  obtain ⟨u, e0⟩ : ∃ y : ℝ, y = x - 3 := ⟨_, rfl⟩
  obtain ⟨e, e1⟩ : ∃ y : ℝ, y = h - x := ⟨_, rfl⟩
  obtain ⟨v, e2⟩ : ∃ y : ℝ, y = b - x - 2 := ⟨_, rfl⟩
  rw [← e0] at h0
  rw [← e1] at h1
  rw [← e2] at h2
  have q_x : x = u + 3 := by subst e0 e1 e2; ring
  have q_h : h = e + u + 3 := by subst e0 e1 e2; ring
  have q_b : b = u + v + 5 := by subst e0 e1 e2; ring
  have key : (0 : ℝ) ≤
      (145/12) + (99/37) * u + 105 * v + (13304/185) * u * v + (8/3) * e * v + (104/3) * v^2 +
      (38/3) * u^2 * v + (7/9) * u^2 * (2*e - v)^2 + (76/3) * (e - v - 1)^2 +
      (3708/185) * u * (e - v - 1)^2 + (40/3) * e * (e - v - 1)^2 + (8/3) * u^2 * (e - v - 1)^2 +
      (376/185) * u * e * (e - v - 1)^2 + (19/12) * (4*e - 1)^2 + (422/185) * u * (4*e - 1)^2 +
      (1/3) * v * (4*e - 1)^2 + (1/3) * u^2 * (4*e - 1)^2 + (58/185) * u * e * (4*e - 1)^2 +
      (1108/185) * u * (e - 2*v)^2 + (8/3) * e * (e - 2*v)^2 + (8/9) * u^2 * (e - 2*v)^2 +
      (184/185) * u * e * (e - 2*v)^2 + u^2 * (2*e - v - 1)^2 +
      (368/185) * u * e * (2*e - v - 1)^2 := by
    positivity
  refine key.trans_eq ?_
  rw [q_x, q_h, q_b]
  unfold Phi
  ring

theorem low_Km {x h b : ℝ}
    (h0 : 0 ≤ -b + x - 1)
    (h1 : 0 ≤ b - 2)
    (h2 : 0 ≤ h - x)
    : 0 ≤ 8*h*((2*h-x)*(x-1))*(2*h-b)-(2*h-1)*(4*x*Phi h x b-x-2*((2*h-x)*(x-1))) := by
  obtain ⟨v, e0⟩ : ∃ y : ℝ, y = -b + x - 1 := ⟨_, rfl⟩
  obtain ⟨w, e1⟩ : ∃ y : ℝ, y = b - 2 := ⟨_, rfl⟩
  obtain ⟨e, e2⟩ : ∃ y : ℝ, y = h - x := ⟨_, rfl⟩
  rw [← e0] at h0
  rw [← e1] at h1
  rw [← e2] at h2
  have q_x : x = v + w + 3 := by subst e0 e1 e2; ring
  have q_h : h = e + v + w + 3 := by subst e0 e1 e2; ring
  have q_b : b = w + 2 := by subst e0 e1 e2; ring
  have key : (0 : ℝ) ≤
      111 + 238 * e + 120 * e^2 + 16 * e^3 + 85 * w + 186 * w * e + 96 * w * e^2 + 16 * w * e^3 +
      16 * w^2 + 36 * w^2 * e + 16 * w^2 * e^2 + 289 * v + 354 * v * e + 128 * v * e^2 +
      16 * v * e^3 + 184 * v * w + 176 * v * w * e + 48 * v * w * e^2 + 28 * v * w^2 +
      16 * v * w^2 * e + 228 * v^2 + 164 * v^2 * e + 32 * v^2 * e^2 + 100 * v^2 * w +
      40 * v^2 * w * e + 8 * v^2 * w^2 + 72 * v^3 + 24 * v^3 * e + 16 * v^3 * w + 8 * v^4 := by
    positivity
  refine key.trans_eq ?_
  rw [q_x, q_h, q_b]
  unfold Phi
  ring

theorem low_L0 {x h : ℝ}
    (h0 : 0 ≤ x - 3)
    (h1 : 0 ≤ h - x)
    : 0 ≤ 4*h*((2*h-x)*(x-1))*(2*h-x)*Phi h 1 x-(2*h-1)*x*Phi h x x*(2*Phi h 1 x-x) := by
  obtain ⟨u, e0⟩ : ∃ y : ℝ, y = x - 3 := ⟨_, rfl⟩
  obtain ⟨e, e1⟩ : ∃ y : ℝ, y = h - x := ⟨_, rfl⟩
  rw [← e0] at h0
  rw [← e1] at h1
  have q_x : x = u + 3 := by subst e0 e1; ring
  have q_h : h = e + u + 3 := by subst e0 e1; ring
  have key : (0 : ℝ) ≤
      27 + 174 * e + 474 * e^2 + 404 * e^3 + 136 * e^4 + 16 * e^5 + 54 * u + 304 * u * e +
      764 * u * e^2 + 584 * u * e^3 + 168 * u * e^4 + 16 * u * e^5 + 36 * u^2 + 196 * u^2 * e +
      430 * u^2 * e^2 + 268 * u^2 * e^3 + 48 * u^2 * e^4 + 10 * u^3 + 56 * u^3 * e +
      100 * u^3 * e^2 + 40 * u^3 * e^3 + u^4 + 6 * u^4 * e + 8 * u^4 * e^2 := by
    positivity
  refine key.trans_eq ?_
  rw [q_x, q_h]
  unfold Phi
  ring

theorem low_L1 {x h : ℝ}
    (h0 : 0 ≤ x - 3)
    (h1 : 0 ≤ h - x)
    : 0 ≤ 4*h*((2*h-x)*(x-1))*(2*h-(x+1))*Phi h 1 (x+1)-(2*h-1)*x*Phi h x (x+1)*(2*Phi h 1 (x+1)-(x+1)) := by
  obtain ⟨u, e0⟩ : ∃ y : ℝ, y = x - 3 := ⟨_, rfl⟩
  obtain ⟨e, e1⟩ : ∃ y : ℝ, y = h - x := ⟨_, rfl⟩
  rw [← e0] at h0
  rw [← e1] at h1
  have q_x : x = u + 3 := by subst e0 e1; ring
  have q_h : h = e + u + 3 := by subst e0 e1; ring
  have key : (0 : ℝ) ≤
      (6999/32) + (9933/32) * u + (397/16) * e + (2539/16) * u^2 + (785/16) * u * e + 34 * u^3 +
      (145/4) * u^2 * e + (5/2) * u^4 + (27/2) * u^3 * e + 2 * u^4 * e + (105/32) * (4*e - 1)^2 +
      (403/32) * u * (4*e - 1)^2 + (215/16) * e * (4*e - 1)^2 + (181/16) * u^2 * (4*e - 1)^2 +
      (411/16) * u * e * (4*e - 1)^2 + 7 * e^2 * (4*e - 1)^2 + 4 * u^3 * (4*e - 1)^2 +
      (57/4) * u^2 * e * (4*e - 1)^2 + 10 * u * e^2 * (4*e - 1)^2 + e^3 * (4*e - 1)^2 +
      (1/2) * u^4 * (4*e - 1)^2 + (5/2) * u^3 * e * (4*e - 1)^2 + 3 * u^2 * e^2 * (4*e - 1)^2 +
      u * e^3 * (4*e - 1)^2 := by
    positivity
  refine key.trans_eq ?_
  rw [q_x, q_h]
  unfold Phi
  ring

theorem low_aux {x h : ℝ}
    (h0 : 0 ≤ x - 3)
    (h1 : 0 ≤ h - x)
    : 0 ≤ (2*h-x)*(2*h-1)-(2*(h-1)^2-(x-1)^2+x) := by
  obtain ⟨u, e0⟩ : ∃ y : ℝ, y = x - 3 := ⟨_, rfl⟩
  obtain ⟨e, e1⟩ : ∃ y : ℝ, y = h - x := ⟨_, rfl⟩
  rw [← e0] at h0
  rw [← e1] at h1
  have q_x : x = u + 3 := by subst e0 e1; ring
  have q_h : h = e + u + 3 := by subst e0 e1; ring
  have key : (0 : ℝ) ≤
      8 + 8 * e + 2 * e^2 + 6 * u + 2 * u * e + u^2 := by
    positivity
  refine key.trans_eq ?_
  rw [q_x, q_h]
  ring

theorem leafy_z {h b : ℝ}
    (h0 : 0 ≤ h - 3)
    (h1 : 0 ≤ b - h)
    : 0 ≤ (h-1)*((2*h-1)*(2*h-b)-b)-(2*h-1)*(2*(h-1)^2-(b-1)^2) := by
  obtain ⟨u, e0⟩ : ∃ y : ℝ, y = h - 3 := ⟨_, rfl⟩
  obtain ⟨t, e1⟩ : ∃ y : ℝ, y = b - h := ⟨_, rfl⟩
  rw [← e0] at h0
  rw [← e1] at h1
  have q_h : h = u + 3 := by subst e0 e1; ring
  have q_b : b = t + u + 3 := by subst e0 e1; ring
  have key : (0 : ℝ) ≤
      4 + 8 * t + 5 * t^2 + 4 * u + 8 * u * t + 2 * u * t^2 + u^2 + 2 * u^2 * t := by
    positivity
  refine key.trans_eq ?_
  rw [q_h, q_b]
  ring

theorem R4_1 {x h c : ℝ}
    (h0 : 0 ≤ x - 4)
    (h1 : 0 ≤ -h + x)
    (h2 : 0 ≤ c)
    (c0 : 0 ≤ -c + x - 1)
    (c1 : 0 ≤ 2*h - 2*x + 1)
    : 0 ≤ (x-1)*((2*h-x)*(2*h-1)-c)-(2*(h-1)^2-(x-1)^2)*(2*h-1) := by
  obtain ⟨u, e0⟩ : ∃ y : ℝ, y = x - 4 := ⟨_, rfl⟩
  obtain ⟨g, e1⟩ : ∃ y : ℝ, y = -h + x := ⟨_, rfl⟩
  obtain ⟨c', e2⟩ : ∃ y : ℝ, y = c := ⟨_, rfl⟩
  rw [← e0] at h0
  rw [← e1] at h1
  rw [← e2] at h2
  obtain ⟨G0, k0⟩ : ∃ y : ℝ, y = -c' + u + 3 := ⟨_, rfl⟩
  have g0 : 0 ≤ G0 := by subst k0 e0 e1 e2; linarith [c0]
  obtain ⟨G1, k1⟩ : ∃ y : ℝ, y = 1 - 2*g := ⟨_, rfl⟩
  have g1 : 0 ≤ G1 := by subst k1 e0 e1 e2; linarith [c1]
  have q_x : x = u + 4 := by subst e0 e1 e2; ring
  have q_h : h = -g + u + 4 := by subst e0 e1 e2; ring
  have q_c : c = c' := by subst e0 e1 e2; ring
  have key : (0 : ℝ) ≤
      c' + c'^2 + (4/3) * u * g * c' + (8/3) * g * c'^2 + G0 + 3 * c' * G0 + (4/3) * u * g * G0 +
      (16/3) * g * c' * G0 + (1/3) * u * g * G1 + (11/3) * g * c' * G1 + 2 * G0 * G0 +
      (8/3) * g * G0 * G0 + (11/3) * g * G0 * G1 + g * G1 * G1 := by
    positivity
  refine key.trans_eq ?_
  rw [q_x, q_h, q_c]
  subst k0 k1
  ring

theorem R4_2 {x h c : ℝ}
    (h0 : 0 ≤ x - 4)
    (h1 : 0 ≤ -h + x - (1/2))
    (h2 : 0 ≤ c)
    (c0 : 0 ≤ -c + x - 1)
    (c1 : 0 ≤ 2*h - x - 1)
    : 0 ≤ (2*h-1)*(2*x-1)*((2*h-x)*(2*h-1)-c)-4*h*(2*(h-1)^2-(x-1)^2)*(2*h-1) := by
  obtain ⟨u, e0⟩ : ∃ y : ℝ, y = x - 4 := ⟨_, rfl⟩
  obtain ⟨g, e1⟩ : ∃ y : ℝ, y = -h + x - (1/2) := ⟨_, rfl⟩
  obtain ⟨c', e2⟩ : ∃ y : ℝ, y = c := ⟨_, rfl⟩
  rw [← e0] at h0
  rw [← e1] at h1
  rw [← e2] at h2
  obtain ⟨G0, k0⟩ : ∃ y : ℝ, y = -c' + u + 3 := ⟨_, rfl⟩
  have g0 : 0 ≤ G0 := by subst k0 e0 e1 e2; linarith [c0]
  obtain ⟨G1, k1⟩ : ∃ y : ℝ, y = -2*g + u + 2 := ⟨_, rfl⟩
  have g1 : 0 ≤ G1 := by subst k1 e0 e1 e2; linarith [c1]
  have q_x : x = u + 4 := by subst e0 e1 e2; ring
  have q_h : h = -g + u + (7/2) := by subst e0 e1 e2; ring
  have q_c : c = c' := by subst e0 e1 e2; ring
  have key : (0 : ℝ) ≤
      2 * g * G1 * (2*g - 1)^2 + 5 * g * c'^2 * G1 + 15 * g * G0 * G1 + 5 * u * g * G0 * G1 +
      5 * g * c' * G0 * G1 + 24 * g * G1 * G1 + 10 * u * g * G1 * G1 + G1 * G1 + 7 * c'^2 * G1 +
      28 * G0 * G1 + 7 * c' * G0 * G1 + 10 * G0 * G0 + (7/2) * c' * G0 * G0 + (7/2) * c'^2 * G0 +
      3 * u * G0 * G0 + 9 * u * G0 * G1 + 2 * g^2 + 14 * u^2 * g + 200 + 169 * u + 46 * u^2 +
      (1/2) * c' + 2 * u^2 * g^2 + 2 * u * c' + 31 * u * g + 4 * u^3 + u^3 * g + (1/2) * u^2 * c' +
      (1/2) * c'^2 + (1/2) * u * c'^2 := by
    positivity
  refine key.trans_eq ?_
  rw [q_x, q_h, q_c]
  subst k0 k1
  ring

theorem two_1 {h b : ℝ}
    (h0 : 0 ≤ h - 3)
    (h1 : 0 ≤ b - h)
    : 0 ≤ (h-1)*(2*h-b)-(Phi h 2 b-b) := by
  obtain ⟨u, e0⟩ : ∃ y : ℝ, y = h - 3 := ⟨_, rfl⟩
  obtain ⟨t, e1⟩ : ∃ y : ℝ, y = b - h := ⟨_, rfl⟩
  rw [← e0] at h0
  rw [← e1] at h1
  have q_h : h = u + 3 := by subst e0 e1; ring
  have q_b : b = t + u + 3 := by subst e0 e1; ring
  have key : (0 : ℝ) ≤
      t + t^2 + u * t := by
    positivity
  refine key.trans_eq ?_
  rw [q_h, q_b]
  unfold Phi
  ring

theorem two_2 {h b : ℝ}
    (h0 : 0 ≤ b - h)
    (h1 : 0 ≤ -b + 2*h - 1)
    (c0 : 0 ≤ h - 3)
    : 0 ≤ 4*h*(h-1)*(2*h-b)-(2*h-1)*(2*Phi h 1 b-b) := by
  obtain ⟨t, e0⟩ : ∃ y : ℝ, y = b - h := ⟨_, rfl⟩
  obtain ⟨w, e1⟩ : ∃ y : ℝ, y = -b + 2*h - 1 := ⟨_, rfl⟩
  rw [← e0] at h0
  rw [← e1] at h1
  obtain ⟨G0, k0⟩ : ∃ y : ℝ, y = t + w - 2 := ⟨_, rfl⟩
  have g0 : 0 ≤ G0 := by subst k0 e0 e1; linarith [c0]
  have q_h : h = t + w + 1 := by subst e0 e1; ring
  have q_b : b = 2*t + w + 1 := by subst e0 e1; ring
  have key : (0 : ℝ) ≤
      (3/7) * w + (24/7) * t^2 + 6 * t * w + 4 * w^2 + 8 * t^3 + 12 * t^2 * w + 4 * t * w^2 +
      (1/7) * (2*t - 1)^2 + (4/7) * G0 := by
    positivity
  refine key.trans_eq ?_
  rw [q_h, q_b]
  subst k0
  unfold Phi
  ring

theorem two_3 {h b M : ℝ}
    (h0 : 0 ≤ b - h)
    (h1 : 0 ≤ -b + 2*h - 1)
    (h2 : 0 ≤ M - h - (1/2))
    (c0 : 0 ≤ h - 3)
    : 0 ≤ (h-1)*(2*h-b)*M-b*(Phi h 2 b-M) := by
  obtain ⟨t, e0⟩ : ∃ y : ℝ, y = b - h := ⟨_, rfl⟩
  obtain ⟨w, e1⟩ : ∃ y : ℝ, y = -b + 2*h - 1 := ⟨_, rfl⟩
  obtain ⟨n, e2⟩ : ∃ y : ℝ, y = M - h - (1/2) := ⟨_, rfl⟩
  rw [← e0] at h0
  rw [← e1] at h1
  rw [← e2] at h2
  obtain ⟨G0, k0⟩ : ∃ y : ℝ, y = t + w - 2 := ⟨_, rfl⟩
  have g0 : 0 ≤ G0 := by subst k0 e0 e1 e2; linarith [c0]
  have q_h : h = t + w + 1 := by subst e0 e1 e2; ring
  have q_b : b = 2*t + w + 1 := by subst e0 e1 e2; ring
  have q_M : M = n + t + w + (3/2) := by subst e0 e1 e2; ring
  have key : (0 : ℝ) ≤
      (3/32) + (13/16) * w + n + 3 * t * n + (1/2) * w^2 + 2 * w * n + t * w * n + w^2 * n +
      (5/8) * (2*t - 1)^2 + (9/64) * t * (4*t - 1)^2 + (5/64) * w * (4*t - 1)^2 +
      (7/64) * G0 * (4*t - 1)^2 := by
    positivity
  refine key.trans_eq ?_
  rw [q_h, q_b, q_M]
  subst k0
  unfold Phi
  ring

theorem two_4 {h b c : ℝ}
    (h0 : 0 ≤ -c + h)
    (h1 : 0 ≤ b + c - 2*h)
    (h2 : 0 ≤ -b + 2*h - 1)
    (c0 : 0 ≤ b - c - 1)
    (c1 : 0 ≤ h - 3)
    : 0 ≤ (c+b)*(2*h-b)*(2*h-1-c)-b*(2*Phi h 2 b-(c+b)) := by
  obtain ⟨a, e0⟩ : ∃ y : ℝ, y = -c + h := ⟨_, rfl⟩
  obtain ⟨v, e1⟩ : ∃ y : ℝ, y = b + c - 2*h := ⟨_, rfl⟩
  obtain ⟨w, e2⟩ : ∃ y : ℝ, y = -b + 2*h - 1 := ⟨_, rfl⟩
  rw [← e0] at h0
  rw [← e1] at h1
  rw [← e2] at h2
  obtain ⟨G0, k0⟩ : ∃ y : ℝ, y = 2*a + v - 1 := ⟨_, rfl⟩
  have g0 : 0 ≤ G0 := by subst k0 e0 e1 e2; linarith [c0]
  obtain ⟨G1, k1⟩ : ∃ y : ℝ, y = a + v + w - 2 := ⟨_, rfl⟩
  have g1 : 0 ≤ G1 := by subst k1 e0 e1 e2; linarith [c1]
  have q_h : h = a + v + w + 1 := by subst e0 e1 e2; ring
  have q_b : b = 2*a + 2*v + w + 1 := by subst e0 e1 e2; ring
  have q_c : c = v + w + 1 := by subst e0 e1 e2; ring
  have key : (0 : ℝ) ≤
      (14/11) * w + (18/11) * v^2 + 2 * v * w + w^2 + v^3 + v^2 * w + (1/11) * (2*v - 1)^2 +
      (161/33) * v * G0 + (124/33) * w * G0 + 2 * v^2 * G0 + 4 * v * w * G0 + w^2 * G0 +
      G0 * (2*a - 1)^2 + (8/11) * G1 + (62/33) * G0 * G0 + 5 * v * G0 * G0 + 2 * w * G0 * G0 +
      (8/33) * G0 * G1 := by
    positivity
  refine key.trans_eq ?_
  rw [q_h, q_b, q_c]
  subst k0 k1
  unfold Phi
  ring

end Bound44
