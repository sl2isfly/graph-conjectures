import GraphConjectures.Bound44.Phi

/-! Polynomial inequalities for Bound 44.  Each proof is an explicit certificate: the polynomial is
written as a sum of products of non-negative quantities. -/

namespace Bound44

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

theorem H2_SS0 {x h : ℝ}
    (h0 : 0 ≤ -h + x - (1/2))
    (h1 : 0 ≤ 2*h - x - 1)
    (c0 : 0 ≤ x - 4)
    : 0 ≤ (((2*h-x)*((2*h-1)*(2*x-1)))-h*x)*(2*h-x)-(2*h-1)*x*(2*Phi h 1 x-x) := by
  obtain ⟨g, e0⟩ : ∃ y : ℝ, y = -h + x - (1/2) := ⟨_, rfl⟩
  obtain ⟨w, e1⟩ : ∃ y : ℝ, y = 2*h - x - 1 := ⟨_, rfl⟩
  rw [← e0] at h0
  rw [← e1] at h1
  obtain ⟨G0, k0⟩ : ∃ y : ℝ, y = 2*g + w - 2 := ⟨_, rfl⟩
  have g0 : 0 ≤ G0 := by subst k0 e0 e1; linarith [c0]
  have q_x : x = 2*g + w + 2 := by subst e0 e1; ring
  have q_h : h = g + w + (3/2) := by subst e0 e1; ring
  have key : (0 : ℝ) ≤
      8 * g + 5 * w + 34 * g^2 + 30 * g * w + (19/2) * w^2 + 40 * g^3 + 46 * g^2 * w +
      17 * g * w^2 + 3 * w^3 + 16 * g^4 + 24 * g^3 * w + 8 * g^2 * w^2 + (1/2) * G0 := by
    positivity
  refine key.trans_eq ?_
  rw [q_x, q_h]
  subst k0
  unfold Phi
  ring

theorem H2_SS1 {x h b : ℝ}
    (h0 : 0 ≤ -h + x - (1/2))
    (h1 : 0 ≤ b - x - 1)
    (h2 : 0 ≤ -b + 2*h - 1)
    : 0 ≤ (((2*h-x)*((2*h-1)*(2*x-1)))-h*x)*(2*h-b)-(2*h-1)*x*(2*Phi h 1 b-b) := by
  obtain ⟨g, e0⟩ : ∃ y : ℝ, y = -h + x - (1/2) := ⟨_, rfl⟩
  obtain ⟨v, e1⟩ : ∃ y : ℝ, y = b - x - 1 := ⟨_, rfl⟩
  obtain ⟨w, e2⟩ : ∃ y : ℝ, y = -b + 2*h - 1 := ⟨_, rfl⟩
  rw [← e0] at h0
  rw [← e1] at h1
  rw [← e2] at h2
  have q_x : x = 2*g + v + w + 3 := by subst e0 e1 e2; ring
  have q_h : h = g + v + w + (5/2) := by subst e0 e1 e2; ring
  have q_b : b = 2*g + 2*v + w + 4 := by subst e0 e1 e2; ring
  have key : (0 : ℝ) ≤
      (185/2) + 121 * w + (103/2) * w^2 + 7 * w^3 + (441/2) * v + (421/2) * v * w + 58 * v * w^2 +
      4 * v * w^3 + 183 * v^2 + 115 * v^2 * w + 16 * v^2 * w^2 + 64 * v^3 + 20 * v^3 * w + 8 * v^4 +
      234 * g + 207 * g * w + 45 * g * w^2 + 413 * g * v + 245 * g * v * w + 28 * g * v * w^2 +
      228 * g * v^2 + 68 * g * v^2 * w + 40 * g * v^3 + 222 * g^2 + 118 * g^2 * w + 8 * g^2 * w^2 +
      260 * g^2 * v + 72 * g^2 * v * w + 72 * g^2 * v^2 + 96 * g^3 + 24 * g^3 * w + 56 * g^3 * v +
      16 * g^4 := by
    positivity
  refine key.trans_eq ?_
  rw [q_x, q_h, q_b]
  unfold Phi
  ring

theorem H2_B1p {x h b : ℝ}
    (h0 : 0 ≤ -h + x - (1/2))
    (h1 : 0 ≤ b - x - 1)
    (h2 : 0 ≤ -b + 2*h - 1)
    : 0 ≤ ((2*h-x)*((2*h-1)*(2*x-1)))*(2*h-b+1)+4*h*x*(1-Phi h x b) := by
  obtain ⟨g, e0⟩ : ∃ y : ℝ, y = -h + x - (1/2) := ⟨_, rfl⟩
  obtain ⟨v, e1⟩ : ∃ y : ℝ, y = b - x - 1 := ⟨_, rfl⟩
  obtain ⟨w, e2⟩ : ∃ y : ℝ, y = -b + 2*h - 1 := ⟨_, rfl⟩
  rw [← e0] at h0
  rw [← e1] at h1
  rw [← e2] at h2
  have q_x : x = 2*g + v + w + 3 := by subst e0 e1 e2; ring
  have q_h : h = g + v + w + (5/2) := by subst e0 e1 e2; ring
  have q_b : b = 2*g + 2*v + w + 4 := by subst e0 e1 e2; ring
  have key : (0 : ℝ) ≤
      5 + 7 * w + 2 * w^2 + 57 * v + 44 * v * w + 8 * v * w^2 + 72 * v^2 + 38 * v^2 * w +
      4 * v^2 * w^2 + 30 * v^3 + 8 * v^3 * w + 4 * v^4 + 24 * g + 26 * g * w + 6 * g * w^2 +
      130 * g * v + 74 * g * v * w + 8 * g * v * w^2 + 100 * g * v^2 + 28 * g * v^2 * w +
      20 * g * v^3 + 72 * g^2 + 52 * g^2 * w + 8 * g^2 * w^2 + 124 * g^2 * v + 40 * g^2 * v * w +
      40 * g^2 * v^2 + 64 * g^3 + 24 * g^3 * w + 40 * g^3 * v + 16 * g^4 := by
    positivity
  refine key.trans_eq ?_
  rw [q_x, q_h, q_b]
  unfold Phi
  ring

theorem H2_B1m {x h b : ℝ}
    (h0 : 0 ≤ -h + x - (1/2))
    (h1 : 0 ≤ -b + x - 2)
    (h2 : 0 ≤ b - 2)
    (c0 : 0 ≤ 2*h - x - 1)
    : 0 ≤ ((2*h-x)*((2*h-1)*(2*x-1)))*(2*h-b+1)+4*h*x*(1-Phi h x b) := by
  obtain ⟨g, e0⟩ : ∃ y : ℝ, y = -h + x - (1/2) := ⟨_, rfl⟩
  obtain ⟨v, e1⟩ : ∃ y : ℝ, y = -b + x - 2 := ⟨_, rfl⟩
  obtain ⟨w, e2⟩ : ∃ y : ℝ, y = b - 2 := ⟨_, rfl⟩
  rw [← e0] at h0
  rw [← e1] at h1
  rw [← e2] at h2
  obtain ⟨G0, k0⟩ : ∃ y : ℝ, y = -2*g + v + w + 2 := ⟨_, rfl⟩
  have g0 : 0 ≤ G0 := by subst k0 e0 e1 e2; linarith [c0]
  have q_x : x = v + w + 4 := by subst e0 e1 e2; ring
  have q_h : h = -g + v + w + (7/2) := by subst e0 e1 e2; ring
  have q_b : b = w + 2 := by subst e0 e1 e2; ring
  have key : (0 : ℝ) ≤
      2 * v * G0 * G0 + w^2 * (g - v - 1)^2 + 3 * G0 * G0 * (g - v - 2)^2 + G0 * (2*g - 1)^2 +
      w * G0 * (2*g - 1)^2 + 9 * (g - v - 2)^2 + 7 * g * G0 * (g - v - 2)^2 +
      21 * g * (g - v - 2)^2 + 2 * g^2 * (g - v - 2)^2 + 3 * g * v * (g - v - 2)^2 +
      (31/2) * G0 * (g - v - 2)^2 + (3/4) * v * G0 * (2*g - v)^2 + 24 * v + (5/2) * g^2 * v +
      3 * v^3 + (1/2) * g * v^3 + (13/2) * v^2 * w + 20 * g * v + 4 * g^3 + (1/2) * g^2 * w +
      12 * v^2 + 14 + (1/4) * v^4 + 2 * g + 9 * v * w + g^2 * v * w + (5/4) * v^3 * w +
      5 * g * v^2 + 5 * g^3 * w + 5 * g * v * w := by
    positivity
  refine key.trans_eq ?_
  rw [q_x, q_h, q_b]
  subst k0
  unfold Phi
  ring

theorem H2_K {x h b : ℝ}
    (h0 : 0 ≤ -h + x - (1/2))
    (h1 : 0 ≤ -b + x - 2)
    (h2 : 0 ≤ b - 2)
    (c0 : 0 ≤ 2*h - x - 1)
    : 0 ≤ 2*h*((2*h-x)*((2*h-1)*(2*x-1)))*(2*h-b)*2-(2*h-1)*(8*h*x*Phi h x b-4*h*x-((2*h-x)*((2*h-1)*(2*x-1)))) := by
  obtain ⟨g, e0⟩ : ∃ y : ℝ, y = -h + x - (1/2) := ⟨_, rfl⟩
  obtain ⟨v, e1⟩ : ∃ y : ℝ, y = -b + x - 2 := ⟨_, rfl⟩
  obtain ⟨w, e2⟩ : ∃ y : ℝ, y = b - 2 := ⟨_, rfl⟩
  rw [← e0] at h0
  rw [← e1] at h1
  rw [← e2] at h2
  obtain ⟨G0, k0⟩ : ∃ y : ℝ, y = -2*g + v + w + 2 := ⟨_, rfl⟩
  have g0 : 0 ≤ G0 := by subst k0 e0 e1 e2; linarith [c0]
  have q_x : x = v + w + 4 := by subst e0 e1 e2; ring
  have q_h : h = -g + v + w + (7/2) := by subst e0 e1 e2; ring
  have q_b : b = w + 2 := by subst e0 e1 e2; ring
  have key : (0 : ℝ) ≤
      (447972856158854/20381601331297) * v^2 + (2078008049347664/61144803993891) * v * w^2 +
      (2166294638730487/244579215975564) * g^5 +
      (109522037982584/305724019969455) * g * (2*g - 1)^2 +
      (3072816970308502/305724019969455) * g^2 * (2*g - 1)^2 +
      (439121117916578/61144803993891) * w^2 * (2*g - 1)^2 +
      (241956012990130/61144803993891) * g * w^2 * (g - 2*v)^2 +
      (12488233616734/183434411981673) * v^3 * (g - 2*v)^2 +
      (1221367498121/40763202662594) * w^3 * (g - 2*v)^2 +
      (3458249869165331/305724019969455) * v * (2*g - v)^2 +
      (13235628476457556/305724019969455) * g * v * (2*g - v)^2 +
      (195610222620682/305724019969455) * g^3 * (2*g - v)^2 +
      (764217800697791/81526405325188) * g * v^2 * (2*g - v)^2 +
      (1052153331547423/917172059908365) * v^3 * (2*g - v)^2 +
      (2395773486150527/305724019969455) * v^2 * w * (2*g - v)^2 +
      (28120160975/311169485974) * w^3 * (2*g - v)^2 +
      (158177159954573/61144803993891) * w^3 * (g - v - 1)^2 +
      (3179052617662682/61144803993891) * (g - v - 2)^2 +
      (46507751776051219/305724019969455) * g * (g - v - 2)^2 +
      (5276533486618714/305724019969455) * v * (g - v - 2)^2 +
      (4471557929739181/61144803993891) * g^2 * (g - v - 2)^2 +
      (10746512245601711/122289607987782) * g * v * (g - v - 2)^2 +
      (11031397739420689/305724019969455) * v * w * (g - v - 2)^2 +
      (15809766080890013/1222896079877820) * g^3 * (g - v - 2)^2 +
      (5703719712700714/305724019969455) * g^2 * v * (g - v - 2)^2 +
      (42206287511186033/1222896079877820) * g * v * w * (g - v - 2)^2 +
      (5633911402128517/611448039938910) * v * w^2 * (g - v - 2)^2 +
      (142437659236408/61144803993891) * w^2 * G0 * (g - 1)^2 +
      (839074374808256/61144803993891) * g * G0 * (2*g - 1)^2 +
      (1423672771118756/101908006656485) * v * G0 * (2*g - 1)^2 +
      (431526128557976/61144803993891) * g^2 * G0 * (2*g - 1)^2 +
      (86558373849944/101908006656485) * v^2 * G0 * (2*g - 1)^2 +
      (147096478801355/61144803993891) * w^2 * G0 * (2*g - 1)^2 +
      (16743265517440976/305724019969455) * v * G0 * (2*g - v)^2 +
      (583756819068157/101908006656485) * g * v * G0 * (2*g - v)^2 +
      (4457611651550579/305724019969455) * v^2 * G0 * (2*g - v)^2 +
      (6645563155318670/61144803993891) * G0 * (g - v - 2)^2 +
      (3956926893604908/20381601331297) * g * G0 * (g - v - 2)^2 +
      (4577087355984792/101908006656485) * v * G0 * (g - v - 2)^2 +
      (660201960775190/20381601331297) * g^2 * G0 * (g - v - 2)^2 +
      (10248691023870203/1222896079877820) * g * v * G0 * (g - v - 2)^2 +
      (2523292256130591/203816013312970) * v * w * G0 * (g - v - 2)^2 +
      (50632005406067/20381601331297) * v * G0 * G0 +
      (6468577696536952/61144803993891) * g * v * G0 * G0 +
      (856928018341528/61144803993891) * v * w * G0 * G0 +
      (1241006091483/20381601331297) * g * v * w * G0 * G0 +
      (78804202769070/20381601331297) * w * G0 * G0 * (g - 1)^2 +
      (98664827485606/20381601331297) * g * G0 * G0 * (2*g - 1)^2 +
      (190869437172500/61144803993891) * v * G0 * G0 * (2*g - 1)^2 +
      (2265600926944846/20381601331297) * G0 * G0 * (g - v - 2)^2 +
      (99079910998516/20381601331297) * g * G0 * G0 * (g - v - 2)^2 +
      (1614571774654739/122289607987782) * w * G0 * G0 * (g - v - 2)^2 := by
    positivity
  refine key.trans_eq ?_
  rw [q_x, q_h, q_b]
  subst k0
  unfold Phi
  ring

theorem H2_B4 {x h : ℝ}
    (h0 : 0 ≤ -h + x - (1/2))
    (h1 : 0 ≤ x - 4)
    (c0 : 0 ≤ 2*h - x - 1)
    : 0 ≤ 2*((2*h-x)*((2*h-1)*(2*x-1)))*(2*h-x)-(2*x+1)*(2*h-1)*(2*Phi h 1 x-x) := by
  obtain ⟨g, e0⟩ : ∃ y : ℝ, y = -h + x - (1/2) := ⟨_, rfl⟩
  obtain ⟨u, e1⟩ : ∃ y : ℝ, y = x - 4 := ⟨_, rfl⟩
  rw [← e0] at h0
  rw [← e1] at h1
  obtain ⟨G0, k0⟩ : ∃ y : ℝ, y = -2*g + u + 2 := ⟨_, rfl⟩
  have g0 : 0 ≤ G0 := by subst k0 e0 e1; linarith [c0]
  have q_x : x = u + 4 := by subst e0 e1; ring
  have q_h : h = -g + u + (7/2) := by subst e0 e1; ring
  have key : (0 : ℝ) ≤
      162 + 18 * g + 156 * u + 56 * g^2 + 38 * g * u + 46 * u^2 + 36 * g^2 * u + 12 * g * u^2 +
      4 * u^3 + 8 * g^2 * u^2 + 20 * g^2 * G0 + 8 * g^2 * u * G0 := by
    positivity
  refine key.trans_eq ?_
  rw [q_x, q_h]
  subst k0
  unfold Phi
  ring

theorem H2_B32p {x h : ℝ}
    (h0 : 0 ≤ -h + x - 1)
    (h1 : 0 ≤ 2*h - x - 1)
    (c0 : 0 ≤ x - 4)
    : 0 ≤ ((2*h-x)*((2*h-1)*(2*x-1)))*((2*h-1)*(2*h-(x-1))-2)-(2*h-1)^2*x*(2*Phi h x (x-1)-((x-1)+2)) := by
  obtain ⟨p, e0⟩ : ∃ y : ℝ, y = -h + x - 1 := ⟨_, rfl⟩
  obtain ⟨w, e1⟩ : ∃ y : ℝ, y = 2*h - x - 1 := ⟨_, rfl⟩
  rw [← e0] at h0
  rw [← e1] at h1
  obtain ⟨G0, k0⟩ : ∃ y : ℝ, y = 2*p + w - 1 := ⟨_, rfl⟩
  have g0 : 0 ≤ G0 := by subst k0 e0 e1; linarith [c0]
  have q_x : x = 2*p + w + 3 := by subst e0 e1; ring
  have q_h : h = p + w + 2 := by subst e0 e1; ring
  have key : (0 : ℝ) ≤
      3 * p^2 * (4*p - 1)^2 + (5/2) * w * (4*p^2 + 2*p*w + 6*p - 1)^2 +
      (3/2) * G0 * (2*p*w + 3*p/2 - 1)^2 + 2 * (4*p^2 + 2*p*w + 6*p - 1)^2 + 48 * p^4 +
      (61/8) * p^2 * w + 38 * p^3 * w + 9 * p^2 * w^2 + (5/2) * p + 12 * p^3 * w^2 + 40 * p^4 * w +
      (11/2) + (1/2) * p * w + (11/8) * p^2 + (325/4) * p^3 + 32 * p^5 := by
    positivity
  refine key.trans_eq ?_
  rw [q_x, q_h]
  subst k0
  unfold Phi
  ring

theorem H2_B32m {x h : ℝ}
    (h0 : 0 ≤ h - x + 1)
    (h1 : 0 ≤ x - 4)
    : 0 ≤ ((2*h-x)*((2*h-1)*(2*x-1)))*((2*h-1)*(2*h-(x-1))-2)-(2*h-1)^2*x*(2*Phi h x (x-1)-((x-1)+2)) := by
  obtain ⟨p, e0⟩ : ∃ y : ℝ, y = h - x + 1 := ⟨_, rfl⟩
  obtain ⟨u, e1⟩ : ∃ y : ℝ, y = x - 4 := ⟨_, rfl⟩
  rw [← e0] at h0
  rw [← e1] at h1
  have q_x : x = u + 4 := by subst e0 e1; ring
  have q_h : h = p + u + 3 := by subst e0 e1; ring
  have key : (0 : ℝ) ≤
      10 + 4 * u + 74 * p + 68 * p * u + 16 * p * u^2 + 388 * p^2 + 380 * p^2 * u +
      128 * p^2 * u^2 + 16 * p^2 * u^3 + 264 * p^3 + 176 * p^3 * u + 32 * p^3 * u^2 + 48 * p^4 +
      16 * p^4 * u := by
    positivity
  refine key.trans_eq ?_
  rw [q_x, q_h]
  unfold Phi
  ring

theorem H2_B31 {x h : ℝ}
    (h0 : 0 ≤ -h + x - (1/2))
    (h1 : 0 ≤ x - 4)
    (c0 : 0 ≤ 2*h - x - 1)
    : 0 ≤ 5*(((2*h-x)*((2*h-1)*(2*x-1)))*((2*h-1)*(2*h-(x-1))-1))-3*(4*h*x*(2*h-1)*(Phi h x (x-1)-(x-1)))-2*((2*h-1)^2*x*(2*Phi h x (x-1)-((x-1)+1))) := by
  obtain ⟨g, e0⟩ : ∃ y : ℝ, y = -h + x - (1/2) := ⟨_, rfl⟩
  obtain ⟨u, e1⟩ : ∃ y : ℝ, y = x - 4 := ⟨_, rfl⟩
  rw [← e0] at h0
  rw [← e1] at h1
  obtain ⟨G0, k0⟩ : ∃ y : ℝ, y = -2*g + u + 2 := ⟨_, rfl⟩
  have g0 : 0 ≤ G0 := by subst k0 e0 e1; linarith [c0]
  have q_x : x = u + 4 := by subst e0 e1; ring
  have q_h : h = -g + u + (7/2) := by subst e0 e1; ring
  have key : (0 : ℝ) ≤
      (1/3) * u^3 * (4*g - 3)^2 + (9/2) * u * G0 * G0 * (4*g - 1)^2 + 2 * g * u * G0 * (8*g - 1)^2 +
      57 * G0 * G0 * (2*g - 1)^2 + (7/3) * u * G0 * (8*g - 3)^2 + (11/2) * g * G0 * (8*g - 3)^2 +
      9 * (8*g - 3)^2 + (7/2) * (4*g - 3)^2 + (11/3) * g * (8*g - 3)^2 + 3 * g * u * (8*g - 1)^2 +
      (5/2) * u * (8*g - 3)^2 + (164/3) * G0 * (2*g - 1)^2 + (5/6) * u + 32 * g^4 +
      (38/3) * g^2 * u + (152/3) * g^3 * u + (128/3) * g^2 * u^2 + (2/3) * g + 48 * g^4 * u +
      (1/6) + (1/6) * g * u + (1/2) * u^3 + (1/3) * g^2 + (8/3) * g^3 + (8/3) * g^2 * u^3 := by
    positivity
  refine key.trans_eq ?_
  rw [q_x, q_h]
  subst k0
  unfold Phi
  ring

theorem H2_C1 {x h b : ℝ}
    (h0 : 0 ≤ -h + x - (1/2))
    (h1 : 0 ≤ b - x - 1)
    (h2 : 0 ≤ -b + 2*h - 1)
    : 0 ≤ 8*(b*(((2*h-x)*((2*h-1)*(2*x-1)))*(2*h-b)-4*h*x*(Phi h x b-b)))-4*h*x*((2*b-2*x-1)*(4*b+(2*h-b))) := by
  obtain ⟨g, e0⟩ : ∃ y : ℝ, y = -h + x - (1/2) := ⟨_, rfl⟩
  obtain ⟨v, e1⟩ : ∃ y : ℝ, y = b - x - 1 := ⟨_, rfl⟩
  obtain ⟨w, e2⟩ : ∃ y : ℝ, y = -b + 2*h - 1 := ⟨_, rfl⟩
  rw [← e0] at h0
  rw [← e1] at h1
  rw [← e2] at h2
  have q_x : x = 2*g + v + w + 3 := by subst e0 e1 e2; ring
  have q_h : h = g + v + w + (5/2) := by subst e0 e1 e2; ring
  have q_b : b = 2*g + 2*v + w + 4 := by subst e0 e1 e2; ring
  have key : (0 : ℝ) ≤
      1250 + 1420 * w + 518 * w^2 + 60 * w^3 + 3310 * v + 2922 * v * w + 772 * v * w^2 +
      56 * v * w^3 + 3824 * v^2 + 2672 * v^2 * w + 544 * v^2 * w^2 + 32 * v^2 * w^3 + 2200 * v^3 +
      1096 * v^3 * w + 128 * v^3 * w^2 + 608 * v^4 + 160 * v^4 * w + 64 * v^5 + 4192 * g +
      4052 * g * w + 1220 * g * w^2 + 112 * g * w^3 + 9044 * g * v + 6476 * g * v * w +
      1304 * g * v * w^2 + 64 * g * v * w^3 + 7656 * g * v^2 + 3784 * g * v^2 * w +
      416 * g * v^2 * w^2 + 2848 * g * v^3 + 736 * g * v^3 * w + 384 * g * v^4 + 6264 * g^2 +
      4856 * g^2 * w + 1088 * g^2 * w^2 + 64 * g^2 * w^3 + 9936 * g^2 * v + 5104 * g^2 * v * w +
      576 * g^2 * v * w^2 + 5376 * g^2 * v^2 + 1408 * g^2 * v^2 * w + 960 * g^2 * v^3 + 4800 * g^3 +
      2624 * g^3 * w + 320 * g^3 * w^2 + 4928 * g^3 * v + 1344 * g^3 * v * w + 1280 * g^3 * v^2 +
      1792 * g^4 + 512 * g^4 * w + 896 * g^4 * v + 256 * g^5 := by
    positivity
  refine key.trans_eq ?_
  rw [q_x, q_h, q_b]
  unfold Phi
  ring

theorem H2_E0 {x h : ℝ}
    (h0 : 0 ≤ -h + x - (1/2))
    (h1 : 0 ≤ x - 4)
    (c0 : 0 ≤ 2*h - x - 1)
    : 0 ≤ ((2*h-x)*((2*h-1)*(2*x-1)))*(2*h-x)-4*h*x*(Phi h x x-x) := by
  obtain ⟨g, e0⟩ : ∃ y : ℝ, y = -h + x - (1/2) := ⟨_, rfl⟩
  obtain ⟨u, e1⟩ : ∃ y : ℝ, y = x - 4 := ⟨_, rfl⟩
  rw [← e0] at h0
  rw [← e1] at h1
  obtain ⟨G0, k0⟩ : ∃ y : ℝ, y = -2*g + u + 2 := ⟨_, rfl⟩
  have g0 : 0 ≤ G0 := by subst k0 e0 e1; linarith [c0]
  have q_x : x = u + 4 := by subst e0 e1; ring
  have q_h : h = -g + u + (7/2) := by subst e0 e1; ring
  have key : (0 : ℝ) ≤
      (45/16) + (109/4) * g + (21/4) * u + (3/4) * u^2 * (2*g - 1)^2 + u^2 * (g - 1)^2 +
      (103/16) * (4*g - 1)^2 + (23/8) * u * (4*g - 1)^2 + (49/2) * g * G0 +
      (19/8) * G0 * (4*g - 1)^2 + (1/4) * u * G0 * (4*g - 1)^2 + 13 * g * G0 * G0 := by
    positivity
  refine key.trans_eq ?_
  rw [q_x, q_h]
  subst k0
  unfold Phi
  ring

theorem H2_Em {x h b : ℝ}
    (h0 : 0 ≤ -h + x - (1/2))
    (h1 : 0 ≤ -b + x - 1)
    (h2 : 0 ≤ b - 2)
    (c0 : 0 ≤ x - 4)
    (c1 : 0 ≤ 2*h - x - 1)
    : 0 ≤ ((2*h-x)*((2*h-1)*(2*x-1)))*(2*h-b)-4*h*x*(Phi h x b-b) := by
  obtain ⟨g, e0⟩ : ∃ y : ℝ, y = -h + x - (1/2) := ⟨_, rfl⟩
  obtain ⟨v, e1⟩ : ∃ y : ℝ, y = -b + x - 1 := ⟨_, rfl⟩
  obtain ⟨w, e2⟩ : ∃ y : ℝ, y = b - 2 := ⟨_, rfl⟩
  rw [← e0] at h0
  rw [← e1] at h1
  rw [← e2] at h2
  obtain ⟨G0, k0⟩ : ∃ y : ℝ, y = v + w - 1 := ⟨_, rfl⟩
  have g0 : 0 ≤ G0 := by subst k0 e0 e1 e2; linarith [c0]
  obtain ⟨G1, k1⟩ : ∃ y : ℝ, y = -2*g + v + w + 1 := ⟨_, rfl⟩
  have g1 : 0 ≤ G1 := by subst k1 e0 e1 e2; linarith [c1]
  have q_x : x = v + w + 3 := by subst e0 e1 e2; ring
  have q_h : h = -g + v + w + (5/2) := by subst e0 e1 e2; ring
  have q_b : b = w + 2 := by subst e0 e1 e2; ring
  have key : (0 : ℝ) ≤
      (14086/2757) + (1244/2757) * g + (60172/2757) * v + (7336/2757) * g^2 + (39268/8271) * g * w +
      (135715/5514) * v^2 + (4774/2757) * v * w + (132212/8271) * g^2 * w + (30118/8271) * g * w^2 +
      (24331/2757) * v^3 + (54910/8271) * v^2 * w + (4888/8271) * g^3 * w +
      (17801/8271) * g^2 * w^2 + (2843/5514) * v^4 + (15670/8271) * v^3 * w +
      (11869/16542) * v^2 * w^2 + (5471/8271) * w^2 * (g - v)^2 +
      (4204/2757) * v * G0 * (g - v - 1)^2 + (704/2757) * v^2 * G1 +
      (94318/8271) * G1 * (g - v - 1)^2 + (866/8271) * v * G1 * (g - v - 1)^2 +
      (113/919) * v * G1 * (2*g - 1)^2 + (347/8271) * w * G1 * (2*g - v - 1)^2 +
      (5990/8271) * w * G1 * (g - v)^2 + (569/5514) * G0 * G0 * (2*g - 1)^2 +
      (659/5514) * G0 * G0 * (2*g - v - 1)^2 + (123/919) * v * G0 * G1 +
      (9754/8271) * G0 * G1 * (g - v - 1)^2 + (511/919) * G0 * G1 * (2*g - v - 1)^2 +
      (200/2757) * v * G1 * G1 := by
    positivity
  refine key.trans_eq ?_
  rw [q_x, q_h, q_b]
  subst k0 k1
  unfold Phi
  ring

theorem H2_C2 {x h b : ℝ}
    (h0 : 0 ≤ -h + x - (1/2))
    (h1 : 0 ≤ -b + x - 1)
    (h2 : 0 ≤ b - 2)
    (c0 : 0 ≤ x - 4)
    (c1 : 0 ≤ 2*h - x - 1)
    : 0 ≤ 2*((2*h-x)*((2*h-1)*(2*x-1)))*(2*h-b)-(2*h-1)*x*(4*Phi h x b-(2*x+1)) := by
  obtain ⟨g, e0⟩ : ∃ y : ℝ, y = -h + x - (1/2) := ⟨_, rfl⟩
  obtain ⟨v, e1⟩ : ∃ y : ℝ, y = -b + x - 1 := ⟨_, rfl⟩
  obtain ⟨w, e2⟩ : ∃ y : ℝ, y = b - 2 := ⟨_, rfl⟩
  rw [← e0] at h0
  rw [← e1] at h1
  rw [← e2] at h2
  obtain ⟨G0, k0⟩ : ∃ y : ℝ, y = v + w - 1 := ⟨_, rfl⟩
  have g0 : 0 ≤ G0 := by subst k0 e0 e1 e2; linarith [c0]
  obtain ⟨G1, k1⟩ : ∃ y : ℝ, y = -2*g + v + w + 1 := ⟨_, rfl⟩
  have g1 : 0 ≤ G1 := by subst k1 e0 e1 e2; linarith [c1]
  have q_x : x = v + w + 3 := by subst e0 e1 e2; ring
  have q_h : h = -g + v + w + (5/2) := by subst e0 e1 e2; ring
  have q_b : b = w + 2 := by subst e0 e1 e2; ring
  have key : (0 : ℝ) ≤
      (159/28) + (589/14) * v + (359/28) * w + (1207/28) * v^2 + (319/7) * v * w + (37/28) * w^2 +
      (117/7) * v^3 + (116/7) * v^2 * w + 4 * v * w^2 + 8 * g^2 * w^2 + 4 * g * v^2 * w + 2 * v^4 +
      2 * v^3 * w + (297/7) * (g - v - 1)^2 + (15/7) * w * (g - v - 1)^2 +
      (117/28) * w * (2*g - 1)^2 + (36/7) * G0 * (g - v - 1)^2 + (5/14) * G1 + (4/7) * g * v * G1 +
      (29/7) * v^2 * G1 + 22 * G1 * (g - v - 1)^2 + 2 * w * G1 * (g - v - 1)^2 +
      (1/2) * v * G1 * (2*g - 1)^2 + 6 * G0 * G1 * (g - v - 1)^2 + (19/28) * G1 * G1 := by
    positivity
  refine key.trans_eq ?_
  rw [q_x, q_h, q_b]
  subst k0 k1
  unfold Phi
  ring

theorem H2_C3 {x h : ℝ}
    (h0 : 0 ≤ -h + x - (1/2))
    (h1 : 0 ≤ x - 4)
    (c0 : 0 ≤ 2*h - x - 1)
    (c1 : 0 ≤ 2*h^2 - 4*h - x^2 + 3*x + 1)
    : 0 ≤ 2*((2*h-x)*((2*h-1)*(2*x-1)))*(2*h-x)*Phi h 1 x+2*h*x*(2*h-x)*(x-1)-2*(2*h-1)*x*Phi h x x*(2*Phi h 1 x-x) := by
  obtain ⟨g, e0⟩ : ∃ y : ℝ, y = -h + x - (1/2) := ⟨_, rfl⟩
  obtain ⟨u, e1⟩ : ∃ y : ℝ, y = x - 4 := ⟨_, rfl⟩
  rw [← e0] at h0
  rw [← e1] at h1
  obtain ⟨G0, k0⟩ : ∃ y : ℝ, y = -2*g + u + 2 := ⟨_, rfl⟩
  have g0 : 0 ≤ G0 := by subst k0 e0 e1; linarith [c0]
  obtain ⟨G1, k1⟩ : ∃ y : ℝ, y = 2*g^2 - 4*g*u - 10*g + u^2 + 5*u + (15/2) := ⟨_, rfl⟩
  have g1 : 0 ≤ G1 := by subst k1 e0 e1; linarith [c1]
  have q_x : x = u + 4 := by subst e0 e1; ring
  have q_h : h = -g + u + (7/2) := by subst e0 e1; ring
  have key : (0 : ℝ) ≤
      u * G0 * G1 * (2*g - 1)^2 + 26 * g * G0 * G1 + 10 * g * G1 * G1 +
      (27/2) * u * G1 * (2*g - 1)^2 + (1/4) * g * u * G1 * (8*g - 1)^2 +
      (3/4) * u * G0 * G1 * (4*g - 1)^2 + (3/128) * g * G0 * (8*g - 1)^2 +
      (17/32) * G0 * G1 * (8*g - 1)^2 + 25 * G1 + 4 * G0 * (8*g - 1)^2 +
      (457/128) * G1 * (8*g - 1)^2 + (19373/128) * u + (937/16) * g * u^2 + (1/4) * u^4 +
      (121/16) * g^2 * u + (6091/128) * u^2 + (27/16) * g + (43/4) * g * u^3 + (37825/256) +
      (16625/128) * g * u + (151/32) * u^3 + (525/32) * g^2 + (2909/8) * g^3 := by
    positivity
  refine key.trans_eq ?_
  rw [q_x, q_h]
  subst k0 k1
  unfold Phi
  ring

theorem H2_C4 {x h b : ℝ}
    (h0 : 0 ≤ -h + x - (1/2))
    (h1 : 0 ≤ b - x - 1)
    (h2 : 0 ≤ -b + 2*h - 1)
    : 0 ≤ ((2*h-x)*((2*h-1)*(2*x-1)))*(2*h-b)-(2*h-1)*x*(2*Phi h x b-b) := by
  obtain ⟨g, e0⟩ : ∃ y : ℝ, y = -h + x - (1/2) := ⟨_, rfl⟩
  obtain ⟨v, e1⟩ : ∃ y : ℝ, y = b - x - 1 := ⟨_, rfl⟩
  obtain ⟨w, e2⟩ : ∃ y : ℝ, y = -b + 2*h - 1 := ⟨_, rfl⟩
  rw [← e0] at h0
  rw [← e1] at h1
  rw [← e2] at h2
  have q_x : x = 2*g + v + w + 3 := by subst e0 e1 e2; ring
  have q_h : h = g + v + w + (5/2) := by subst e0 e1 e2; ring
  have q_b : b = 2*g + 2*v + w + 4 := by subst e0 e1 e2; ring
  have key : (0 : ℝ) ≤
      4 + 6 * w + 2 * w^2 + 50 * v + 42 * v * w + 8 * v * w^2 + 64 * v^2 + 36 * v^2 * w +
      4 * v^2 * w^2 + 28 * v^3 + 8 * v^3 * w + 4 * v^4 + 34 * g + 34 * g * w + 8 * g * w^2 +
      128 * g * v + 76 * g * v * w + 8 * g * v * w^2 + 96 * g * v^2 + 28 * g * v^2 * w +
      20 * g * v^3 + 80 * g^2 + 56 * g^2 * w + 8 * g^2 * w^2 + 124 * g^2 * v + 40 * g^2 * v * w +
      40 * g^2 * v^2 + 64 * g^3 + 24 * g^3 * w + 40 * g^3 * v + 16 * g^4 := by
    positivity
  refine key.trans_eq ?_
  rw [q_x, q_h, q_b]
  unfold Phi
  ring

theorem H2_big0 {x h : ℝ}
    (h0 : 0 ≤ x - 5)
    (h1 : 0 ≤ -h + x - 2)
    (c0 : 0 ≤ 2*h - x - 1)
    : 0 ≤ ((2*h-x)*((2*h-1)*(2*x-1)))*(2*h-x+1)+4*h*x*(1-Phi h x x) := by
  obtain ⟨u, e0⟩ : ∃ y : ℝ, y = x - 5 := ⟨_, rfl⟩
  obtain ⟨p, e1⟩ : ∃ y : ℝ, y = -h + x - 2 := ⟨_, rfl⟩
  rw [← e0] at h0
  rw [← e1] at h1
  obtain ⟨G0, k0⟩ : ∃ y : ℝ, y = -2*p + u := ⟨_, rfl⟩
  have g0 : 0 ≤ G0 := by subst k0 e0 e1; linarith [c0]
  have q_x : x = u + 5 := by subst e0 e1; ring
  have q_h : h = -p + u + 3 := by subst e0 e1; ring
  have key : (0 : ℝ) ≤
      90 + 71 * u + 174 * p + (21/2) * u^2 + 135 * u * p + 28 * u^2 * p + 4 * u * p^2 +
      4 * u^2 * p^2 + 8 * p^2 * G0 + 4 * p^3 * G0 + (1/2) * u * G0 * (2*p - 1)^2 +
      2 * G0 * G0 * (p - 1)^2 := by
    positivity
  refine key.trans_eq ?_
  rw [q_x, q_h]
  subst k0
  unfold Phi
  ring

theorem H2_big1 {x h : ℝ}
    (h0 : 0 ≤ x - 5)
    (h1 : 0 ≤ -h + x - 2)
    (c0 : 0 ≤ 2*h - x - 1)
    : 0 ≤ ((2*h-x)*((2*h-1)*(2*x-1)))*(2*h-(x-1)+1)+4*h*x*(1-Phi h x (x-1)) := by
  obtain ⟨u, e0⟩ : ∃ y : ℝ, y = x - 5 := ⟨_, rfl⟩
  obtain ⟨p, e1⟩ : ∃ y : ℝ, y = -h + x - 2 := ⟨_, rfl⟩
  rw [← e0] at h0
  rw [← e1] at h1
  obtain ⟨G0, k0⟩ : ∃ y : ℝ, y = -2*p + u := ⟨_, rfl⟩
  have g0 : 0 ≤ G0 := by subst k0 e0 e1; linarith [c0]
  have q_x : x = u + 5 := by subst e0 e1; ring
  have q_h : h = -p + u + 3 := by subst e0 e1; ring
  have key : (0 : ℝ) ≤
      15 + 16 * u + 114 * p + 4 * u^2 + 94 * u * p + 12 * p^2 + 18 * u^2 * p + 16 * u * p^2 +
      4 * u^2 * p^2 + 4 * G0 * (2*p - 1)^2 + u * G0 * (2*p - 1)^2 := by
    positivity
  refine key.trans_eq ?_
  rw [q_x, q_h]
  subst k0
  unfold Phi
  ring

end Bound44
