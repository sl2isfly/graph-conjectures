import GraphConjectures.Bound44.Phi

/-! Polynomial inequalities for Bound 44.  Each proof is an explicit certificate: the polynomial is
written as a sum of products of non-negative quantities. -/

namespace Bound44

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

theorem H1_SS0 {x h : ℝ}
    (h0 : 0 ≤ -h + x)
    (h1 : 0 ≤ 2*h - x - 1)
    (c1 : 0 ≤ x - 4)
    : 0 ≤ ((4*h*((2*h-x)*(x-1)))-h*x)*(2*h-x)-(2*h-1)*x*(2*Phi h 1 x-x) := by
  obtain ⟨g, e0⟩ : ∃ y : ℝ, y = -h + x := ⟨_, rfl⟩
  obtain ⟨w, e1⟩ : ∃ y : ℝ, y = 2*h - x - 1 := ⟨_, rfl⟩
  rw [← e0] at h0
  rw [← e1] at h1
  obtain ⟨G1, k1⟩ : ∃ y : ℝ, y = 2*g + w - 3 := ⟨_, rfl⟩
  have g1 : 0 ≤ G1 := by subst k1 e0 e1; linarith [c1]
  have q_x : x = 2*g + w + 1 := by subst e0 e1; ring
  have q_h : h = g + w + 1 := by subst e0 e1; ring
  have key : (0 : ℝ) ≤
      (25/9) * g * w + (7/9) * w^2 + (152/27) * g^3 + (238/27) * g^2 * w + 11 * g * w^2 + 3 * w^3 +
      16 * g^4 + 24 * g^3 * w + 8 * g^2 * w^2 + (2/3) * G1 + (7/9) * g * G1 + (11/9) * w * G1 +
      (32/27) * g^2 * G1 := by
    positivity
  refine key.trans_eq ?_
  rw [q_x, q_h]
  subst k1
  unfold Phi
  ring

theorem H1_SS1 {x h b : ℝ}
    (h0 : 0 ≤ -h + x)
    (h1 : 0 ≤ b - x - 1)
    (h2 : 0 ≤ -b + 2*h - 1)
    : 0 ≤ ((4*h*((2*h-x)*(x-1)))-h*x)*(2*h-b)-(2*h-1)*x*(2*Phi h 1 b-b) := by
  obtain ⟨g, e0⟩ : ∃ y : ℝ, y = -h + x := ⟨_, rfl⟩
  obtain ⟨v, e1⟩ : ∃ y : ℝ, y = b - x - 1 := ⟨_, rfl⟩
  obtain ⟨w, e2⟩ : ∃ y : ℝ, y = -b + 2*h - 1 := ⟨_, rfl⟩
  rw [← e0] at h0
  rw [← e1] at h1
  rw [← e2] at h2
  have q_x : x = 2*g + v + w + 2 := by subst e0 e1 e2; ring
  have q_h : h = g + v + w + 2 := by subst e0 e1 e2; ring
  have q_b : b = 2*g + 2*v + w + 3 := by subst e0 e1 e2; ring
  have key : (0 : ℝ) ≤
      18 + 41 * w + 30 * w^2 + 7 * w^3 + 71 * v + 105 * v * w + 44 * v * w^2 + 4 * v * w^3 +
      87 * v^2 + 81 * v^2 * w + 16 * v^2 * w^2 + 44 * v^3 + 20 * v^3 * w + 8 * v^4 + 80 * g +
      113 * g * w + 39 * g * w^2 + 197 * g * v + 175 * g * v * w + 28 * g * v * w^2 +
      156 * g * v^2 + 68 * g * v^2 * w + 40 * g * v^3 + 102 * g^2 + 82 * g^2 * w + 8 * g^2 * w^2 +
      176 * g^2 * v + 72 * g^2 * v * w + 72 * g^2 * v^2 + 64 * g^3 + 24 * g^3 * w + 56 * g^3 * v +
      16 * g^4 := by
    positivity
  refine key.trans_eq ?_
  rw [q_x, q_h, q_b]
  unfold Phi
  ring

theorem H1_B1p {x h b : ℝ}
    (h0 : 0 ≤ -h + x)
    (h1 : 0 ≤ b - x - 1)
    (h2 : 0 ≤ -b + 2*h - 1)
    : 0 ≤ (4*h*((2*h-x)*(x-1)))*(2*h-b+1)+4*h*x*(1-Phi h x b) := by
  obtain ⟨g, e0⟩ : ∃ y : ℝ, y = -h + x := ⟨_, rfl⟩
  obtain ⟨v, e1⟩ : ∃ y : ℝ, y = b - x - 1 := ⟨_, rfl⟩
  obtain ⟨w, e2⟩ : ∃ y : ℝ, y = -b + 2*h - 1 := ⟨_, rfl⟩
  rw [← e0] at h0
  rw [← e1] at h1
  rw [← e2] at h2
  have q_x : x = 2*g + v + w + 2 := by subst e0 e1 e2; ring
  have q_h : h = g + v + w + 2 := by subst e0 e1 e2; ring
  have q_b : b = 2*g + 2*v + w + 3 := by subst e0 e1 e2; ring
  have key : (0 : ℝ) ≤
      16 * v + 16 * v * w + 4 * v * w^2 + 32 * v^2 + 24 * v^2 * w + 4 * v^2 * w^2 + 20 * v^3 +
      8 * v^3 * w + 4 * v^4 + 40 * g * v + 36 * g * v * w + 8 * g * v * w^2 + 60 * g * v^2 +
      28 * g * v^2 * w + 20 * g * v^3 + 16 * g^2 * w + 8 * g^2 * w^2 + 64 * g^2 * v +
      40 * g^2 * v * w + 40 * g^2 * v^2 + 32 * g^3 + 24 * g^3 * w + 40 * g^3 * v + 16 * g^4 := by
    positivity
  refine key.trans_eq ?_
  rw [q_x, q_h, q_b]
  unfold Phi
  ring

theorem H1_B1m {x h b : ℝ}
    (h0 : 0 ≤ -h + x)
    (h1 : 0 ≤ -b + x - 2)
    (h2 : 0 ≤ b - 2)
    (c0 : 0 ≤ 2*h - 2*x + 1)
    (c1 : 0 ≤ 2*h - x - 1)
    : 0 ≤ (4*h*((2*h-x)*(x-1)))*(2*h-b+1)+4*h*x*(1-Phi h x b) := by
  obtain ⟨g, e0⟩ : ∃ y : ℝ, y = -h + x := ⟨_, rfl⟩
  obtain ⟨v, e1⟩ : ∃ y : ℝ, y = -b + x - 2 := ⟨_, rfl⟩
  obtain ⟨w, e2⟩ : ∃ y : ℝ, y = b - 2 := ⟨_, rfl⟩
  rw [← e0] at h0
  rw [← e1] at h1
  rw [← e2] at h2
  obtain ⟨G0, k0⟩ : ∃ y : ℝ, y = 1 - 2*g := ⟨_, rfl⟩
  have g0 : 0 ≤ G0 := by subst k0 e0 e1 e2; linarith [c0]
  obtain ⟨G1, k1⟩ : ∃ y : ℝ, y = -2*g + v + w + 3 := ⟨_, rfl⟩
  have g1 : 0 ≤ G1 := by subst k1 e0 e1 e2; linarith [c1]
  have q_x : x = v + w + 4 := by subst e0 e1 e2; ring
  have q_h : h = -g + v + w + 4 := by subst e0 e1 e2; ring
  have q_b : b = w + 2 := by subst e0 e1 e2; ring
  have key : (0 : ℝ) ≤
      (165260301559/20615084696) + (49278269329/2576885587) * g +
      (3381894286/7730656761) * v * w^2 + (542545834/2576885587) * g^4 +
      (143760328/2576885587) * v^3 * w + (1380073093/7730656761) * w * (g - 2*v)^2 +
      (4439781910/7730656761) * g * w * (g - 2*v)^2 +
      (25486171684/7730656761) * g * v * (2*g - v)^2 + (143760328/2576885587) * v^2 * (2*g - v)^2 +
      (810240910/2576885587) * (g - v - 2)^2 + (82309504164/2576885587) * g * (g - v - 2)^2 +
      (618733782/2576885587) * w * G0 * (2*g - 1)^2 +
      (1217721389/7730656761) * v * G0 * (g - 2*v)^2 +
      (1438644518/7730656761) * w * G0 * (2*g - v)^2 +
      (1748913745676/1352864933175) * g * G1 * (2*g - 1)^2 +
      (2002479506462/1352864933175) * v * G1 * (2*g - 1)^2 +
      (77258910332/270572986635) * w * G1 * (2*g - 1)^2 +
      (185768515322/64422139675) * G1 * (2*g - v)^2 +
      (529704531544/193266419025) * v * G1 * (2*g - v)^2 +
      (9940802127248/450954977725) * G1 * (g - v - 2)^2 +
      (272350531576/18038199109) * g * G1 * (g - v - 2)^2 +
      (540486556144/193266419025) * w * G1 * (g - v - 2)^2 +
      (8265240601/20615084696) * G0 * G0 * (2*g - 1)^2 +
      (9692449756/2576885587) * G0 * G0 * (g - v - 2)^2 + 2 * w * G0 * G1 +
      (11830215191/18038199109) * G0 * G1 * (g - 2*v)^2 + 5 * G1 * G1 +
      (27540732758/7730656761) * v * G1 * G1 + (193314076303/270572986635) * G1 * G1 * (2*g - 1)^2 +
      (232579119956/193266419025) * G1 * G1 * (g - v - 2)^2 := by
    positivity
  refine key.trans_eq ?_
  rw [q_x, q_h, q_b]
  subst k0 k1
  unfold Phi
  ring

theorem H1_K {x h b : ℝ}
    (h0 : 0 ≤ -h + x)
    (h1 : 0 ≤ -b + x - 2)
    (h2 : 0 ≤ b - 2)
    (c0 : 0 ≤ 2*h - 2*x + 1)
    (c1 : 0 ≤ 2*h - x - 1)
    : 0 ≤ 2*h*(4*h*((2*h-x)*(x-1)))*(2*h-b)*2-(2*h-1)*(8*h*x*Phi h x b-4*h*x-(4*h*((2*h-x)*(x-1)))) := by
  obtain ⟨g, e0⟩ : ∃ y : ℝ, y = -h + x := ⟨_, rfl⟩
  obtain ⟨v, e1⟩ : ∃ y : ℝ, y = -b + x - 2 := ⟨_, rfl⟩
  obtain ⟨w, e2⟩ : ∃ y : ℝ, y = b - 2 := ⟨_, rfl⟩
  rw [← e0] at h0
  rw [← e1] at h1
  rw [← e2] at h2
  obtain ⟨G0, k0⟩ : ∃ y : ℝ, y = 1 - 2*g := ⟨_, rfl⟩
  have g0 : 0 ≤ G0 := by subst k0 e0 e1 e2; linarith [c0]
  obtain ⟨G1, k1⟩ : ∃ y : ℝ, y = -2*g + v + w + 3 := ⟨_, rfl⟩
  have g1 : 0 ≤ G1 := by subst k1 e0 e1 e2; linarith [c1]
  have q_x : x = v + w + 4 := by subst e0 e1 e2; ring
  have q_h : h = -g + v + w + 4 := by subst e0 e1 e2; ring
  have q_b : b = w + 2 := by subst e0 e1 e2; ring
  have key : (0 : ℝ) ≤
      (1170436469162769314132/14132685709539451453) * g +
      (18241864360620536766356/3434242627418086703079) * w^3 +
      (1366579541166117939328/3434242627418086703079) * v * w^3 +
      (111839875791909312171232/85856065685452167576975) * g * w^2 * (2*g - 1)^2 +
      (341644885291529484832/3434242627418086703079) * w^2 * (g - 2*v)^2 +
      (267386582883158414996/42398057128618354359) * v * (2*g - v)^2 +
      (389408398468196757904/2018955101362778779) * g * (g - v - 2)^2 +
      (25290596811346796086664/36795456722336643247275) * g * w^3 * G0 +
      (6584146287859789009976/1059951428215458858975) * G0 * (g - 2*v)^2 +
      (246171966673146917968/3179854284646376576925) * v^2 * G0 * (g - 2*v)^2 +
      (197348472361769926173632/257568197056356502730925) * v * w * G0 * (g - 2*v)^2 +
      (148626888166963902838112/257568197056356502730925) * w^2 * G0 * (g - 2*v)^2 +
      (1359094052183612155158472/257568197056356502730925) * w * G0 * (2*g - v)^2 +
      (13106736383091308899000/10302727882254260109237) * g * w * G0 * (2*g - v)^2 +
      (12791846619680499102272/28618688561817389192325) * w^2 * G0 * (g - v - 2)^2 +
      (128009859582279396842104/17171213137090433515395) * v * w^2 * G1 +
      (56600718188394517517398/4088384080259627027475) * g^2 * G1 * (2*g - 1)^2 +
      (82305057112065073572596/51513639411271300546185) * w * G1 * (g - 2*v)^2 +
      (1181243923536785263644368/36795456722336643247275) * G1 * (2*g - v)^2 +
      (3011991339591728108825074/257568197056356502730925) * v * G1 * (2*g - v)^2 +
      (749419443469249995171428/28618688561817389192325) * g * v * G1 * (2*g - v)^2 +
      (7985464294064209037572/90852979561325045055) * G1 * (g - v - 2)^2 +
      (1604588197265894116602572/9539562853939129730775) * g * G1 * (g - v - 2)^2 +
      (150242645606304475860572/5723737712363477838465) * w * G1 * (g - v - 2)^2 +
      (1563363776468981851977944/9539562853939129730775) * g^2 * G1 * (g - v - 2)^2 +
      (39522434753444230256848/9539562853939129730775) * G0 * G0 * (2*g - 1)^2 +
      (507625322567521321724/3179854284646376576925) * v * G0 * G0 * (2*g - 1)^2 +
      (587130668313205916934368/257568197056356502730925) * w * G0 * G0 * (g - 2*v)^2 +
      (20970944340187411796404/9539562853939129730775) * G0 * G0 * (2*g - v)^2 +
      (93915574319535051492344/17171213137090433515395) * v * G0 * G0 * (2*g - v)^2 +
      (398713999607562936536672/9539562853939129730775) * G0 * G0 * (g - v - 2)^2 +
      (51247761373918499180432/3179854284646376576925) * g * G0 * G0 * (g - v - 2)^2 +
      (36415310557442126286368/12265152240778881082425) * w^2 * G0 * G1 +
      (569324905071542815242286/257568197056356502730925) * G0 * G1 * (g - 2*v)^2 +
      (129480578066019956128874/85856065685452167576975) * v * G0 * G1 * (g - 2*v)^2 +
      (403516970983266474382348/772704591169069508192775) * w * G0 * G1 * (g - 2*v)^2 +
      (360586872308851053210524/110386370167009929741825) * w * G0 * G1 * (2*g - v)^2 +
      (425320778951178566286358/28618688561817389192325) * v * G0 * G1 * (g - v - 2)^2 +
      (4724979813466302021762176/257568197056356502730925) * w * G1 * G1 +
      (92422119334020139276912/5723737712363477838465) * v * w * G1 * G1 +
      (639308501180079884129728/36795456722336643247275) * w * G1 * G1 * (g - 1)^2 +
      (401577403006507502032976/85856065685452167576975) * G1 * G1 * (2*g - 1)^2 +
      (285301321107342267829364/85856065685452167576975) * g * G1 * G1 * (2*g - 1)^2 +
      (76590815255883053032412/12265152240778881082425) * v * G1 * G1 * (2*g - 1)^2 +
      (3805118749810203458502908/257568197056356502730925) * G1 * G1 * (2*g - v)^2 +
      16 * v * G1 * G1 * (2*g - v)^2 +
      (11017826309320622247256492/85856065685452167576975) * G1 * G1 * (g - v - 2)^2 +
      (6887472316497819520442344/85856065685452167576975) * g * G1 * G1 * (g - v - 2)^2 +
      16 * w * G1 * G1 * (g - v - 2)^2 := by
    positivity
  refine key.trans_eq ?_
  rw [q_x, q_h, q_b]
  subst k0 k1
  unfold Phi
  ring

theorem H1_B4 {x h : ℝ}
    (h0 : 0 ≤ -h + x)
    (h1 : 0 ≤ x - 4)
    (c0 : 0 ≤ 2*h - 2*x + 1)
    (c1 : 0 ≤ 2*h - x - 1)
    : 0 ≤ 2*(4*h*((2*h-x)*(x-1)))*(2*h-x)-(2*x+1)*(2*h-1)*(2*Phi h 1 x-x) := by
  obtain ⟨g, e0⟩ : ∃ y : ℝ, y = -h + x := ⟨_, rfl⟩
  obtain ⟨u, e1⟩ : ∃ y : ℝ, y = x - 4 := ⟨_, rfl⟩
  rw [← e0] at h0
  rw [← e1] at h1
  obtain ⟨G0, k0⟩ : ∃ y : ℝ, y = 1 - 2*g := ⟨_, rfl⟩
  have g0 : 0 ≤ G0 := by subst k0 e0 e1; linarith [c0]
  obtain ⟨G1, k1⟩ : ∃ y : ℝ, y = -2*g + u + 3 := ⟨_, rfl⟩
  have g1 : 0 ≤ G1 := by subst k1 e0 e1; linarith [c1]
  have q_x : x = u + 4 := by subst e0 e1; ring
  have q_h : h = -g + u + 4 := by subst e0 e1; ring
  have key : (0 : ℝ) ≤
      (170/7) * g + (30/7) * u + (776/63) * g^3 + (92/9) * g^2 * u + 32 * g^4 + (23/21) * u^2 * G0 +
      (5/21) * u * G1 + (1924/63) * g^2 * G1 + 48 * g^3 * G1 + (50/3) * G1 * G1 +
      (382/21) * g * G1 * G1 + 4 * u * G1 * G1 + 16 * g^2 * G1 * G1 := by
    positivity
  refine key.trans_eq ?_
  rw [q_x, q_h]
  subst k0 k1
  unfold Phi
  ring

theorem H1_B32 {x h : ℝ}
    (h0 : 0 ≤ -h + x)
    (h1 : 0 ≤ x - 4)
    (c0 : 0 ≤ 2*h - 2*x + 1)
    (c1 : 0 ≤ 2*h - x - 1)
    : 0 ≤ (4*h*((2*h-x)*(x-1)))*((2*h-1)*(2*h-(x-1))-2)-(2*h-1)^2*x*(2*Phi h x (x-1)-((x-1)+2)) := by
  obtain ⟨g, e0⟩ : ∃ y : ℝ, y = -h + x := ⟨_, rfl⟩
  obtain ⟨u, e1⟩ : ∃ y : ℝ, y = x - 4 := ⟨_, rfl⟩
  rw [← e0] at h0
  rw [← e1] at h1
  obtain ⟨G0, k0⟩ : ∃ y : ℝ, y = 1 - 2*g := ⟨_, rfl⟩
  have g0 : 0 ≤ G0 := by subst k0 e0 e1; linarith [c0]
  obtain ⟨G1, k1⟩ : ∃ y : ℝ, y = -2*g + u + 3 := ⟨_, rfl⟩
  have g1 : 0 ≤ G1 := by subst k1 e0 e1; linarith [c1]
  have q_x : x = u + 4 := by subst e0 e1; ring
  have q_h : h = -g + u + 4 := by subst e0 e1; ring
  have key : (0 : ℝ) ≤
      (1701/58) + (12087/14500) * u^3 + (7328/3625) * g * u^3 + (22209/29000) * u * (4*g - 1)^2 +
      (15097/14500) * g * u * (4*g - 1)^2 + (16757/14500) * u^2 * G1 +
      (7397/29000) * u * G1 * (4*g - 1)^2 + (1432/435) * g^2 * G1 * (4*g - 1)^2 +
      (154/435) * g * u * G1 * (4*g - 1)^2 + (263/1160) * G0 * G0 * (4*g - 1)^2 +
      (1/4) * u * G0 * G0 * (4*g - 1)^2 + (11389/116) * G0 * G1 + (41651/580) * u * G0 * G1 +
      (39914/3625) * u^2 * G0 * G1 + (19541/580) * G1 * G1 + (3181/1160) * G1 * G1 * (4*g - 1)^2 +
      (716/435) * g * G1 * G1 * (4*g - 1)^2 + u * G1 * G1 * (4*g - 1)^2 := by
    positivity
  refine key.trans_eq ?_
  rw [q_x, q_h]
  subst k0 k1
  unfold Phi
  ring

theorem H1_B31 {x h : ℝ}
    (h0 : 0 ≤ -h + x)
    (h1 : 0 ≤ x - 4)
    (c0 : 0 ≤ 2*h - 2*x + 1)
    (c1 : 0 ≤ 2*h - x - 1)
    : 0 ≤ 1*((4*h*((2*h-x)*(x-1)))*((2*h-1)*(2*h-(x-1))-1))-1*(4*h*x*(2*h-1)*(Phi h x (x-1)-(x-1)))-0*((2*h-1)^2*x*(2*Phi h x (x-1)-((x-1)+1))) := by
  obtain ⟨g, e0⟩ : ∃ y : ℝ, y = -h + x := ⟨_, rfl⟩
  obtain ⟨u, e1⟩ : ∃ y : ℝ, y = x - 4 := ⟨_, rfl⟩
  rw [← e0] at h0
  rw [← e1] at h1
  obtain ⟨G0, k0⟩ : ∃ y : ℝ, y = 1 - 2*g := ⟨_, rfl⟩
  have g0 : 0 ≤ G0 := by subst k0 e0 e1; linarith [c0]
  obtain ⟨G1, k1⟩ : ∃ y : ℝ, y = -2*g + u + 3 := ⟨_, rfl⟩
  have g1 : 0 ≤ G1 := by subst k1 e0 e1; linarith [c1]
  have q_x : x = u + 4 := by subst e0 e1; ring
  have q_h : h = -g + u + 4 := by subst e0 e1; ring
  have key : (0 : ℝ) ≤
      4 * u * G1 * G1 * (2*g - 1)^2 + 10 * G1 * G1 * (2*g - 1)^2 + 8 * u * G0 * G1 +
      (73/2) * G0 * G1 + (29/6) * g * G1 * G1 * (2*g - 1)^2 + (17/6) * g^2 * G1 * (4*g - 1)^2 +
      (10/3) * G1 * G1 + (19/24) * g * u * G1 * (4*g - 1)^2 + (29/12) * u * G1 * (2*g - 1)^2 +
      (33/4) * u + (1/24) * g * u^2 + (3/4) * g^2 * u + 14 * g^3 * u + (1/4) * u^2 + (1/2) * g +
      (28/3) * g^4 * u + (53/2) + (19/24) * g * u + (1/6) * g^2 + (1/3) * g^3 + (40/3) * g^5 := by
    positivity
  refine key.trans_eq ?_
  rw [q_x, q_h]
  subst k0 k1
  unfold Phi
  ring

theorem H1_C1 {x h b : ℝ}
    (h0 : 0 ≤ -h + x)
    (h1 : 0 ≤ b - x - 1)
    (h2 : 0 ≤ -b + 2*h - 1)
    : 0 ≤ 8*(b*((4*h*((2*h-x)*(x-1)))*(2*h-b)-4*h*x*(Phi h x b-b)))-4*h*x*((2*b-2*x-1)*(4*b+(2*h-b))) := by
  obtain ⟨g, e0⟩ : ∃ y : ℝ, y = -h + x := ⟨_, rfl⟩
  obtain ⟨v, e1⟩ : ∃ y : ℝ, y = b - x - 1 := ⟨_, rfl⟩
  obtain ⟨w, e2⟩ : ∃ y : ℝ, y = -b + 2*h - 1 := ⟨_, rfl⟩
  rw [← e0] at h0
  rw [← e1] at h1
  rw [← e2] at h2
  have q_x : x = 2*g + v + w + 2 := by subst e0 e1 e2; ring
  have q_h : h = g + v + w + 2 := by subst e0 e1 e2; ring
  have q_b : b = 2*g + 2*v + w + 3 := by subst e0 e1 e2; ring
  have key : (0 : ℝ) ≤
      176 + 224 * w + 92 * w^2 + 12 * w^3 + 656 * v + 712 * v * w + 240 * v * w^2 + 24 * v * w^3 +
      1164 * v^2 + 1116 * v^2 * w + 336 * v^2 * w^2 + 32 * v^2 * w^3 + 1016 * v^3 + 728 * v^3 * w +
      128 * v^3 * w^2 + 416 * v^4 + 160 * v^4 * w + 64 * v^5 + 776 * g + 1036 * g * w +
      452 * g * w^2 + 64 * g * w^3 + 2452 * g * v + 2524 * g * v * w + 776 * g * v * w^2 +
      64 * g * v * w^3 + 3272 * g * v^2 + 2408 * g * v^2 * w + 416 * g * v^2 * w^2 +
      1888 * g * v^3 + 736 * g * v^3 * w + 384 * g * v^4 + 1496 * g^2 + 1784 * g^2 * w +
      640 * g^2 * w^2 + 64 * g^2 * w^3 + 3920 * g^2 * v + 3120 * g^2 * v * w + 576 * g^2 * v * w^2 +
      3456 * g^2 * v^2 + 1408 * g^2 * v^2 * w + 960 * g^2 * v^3 + 1856 * g^3 + 1600 * g^3 * w +
      320 * g^3 * w^2 + 3136 * g^3 * v + 1344 * g^3 * v * w + 1280 * g^3 * v^2 + 1152 * g^4 +
      512 * g^4 * w + 896 * g^4 * v + 256 * g^5 := by
    positivity
  refine key.trans_eq ?_
  rw [q_x, q_h, q_b]
  unfold Phi
  ring

theorem H1_E0 {x h : ℝ}
    (h0 : 0 ≤ -h + x)
    (h1 : 0 ≤ x - 4)
    (c1 : 0 ≤ 2*h - x - 1)
    : 0 ≤ (4*h*((2*h-x)*(x-1)))*(2*h-x)-4*h*x*(Phi h x x-x) := by
  obtain ⟨g, e0⟩ : ∃ y : ℝ, y = -h + x := ⟨_, rfl⟩
  obtain ⟨u, e1⟩ : ∃ y : ℝ, y = x - 4 := ⟨_, rfl⟩
  rw [← e0] at h0
  rw [← e1] at h1
  obtain ⟨G1, k1⟩ : ∃ y : ℝ, y = -2*g + u + 3 := ⟨_, rfl⟩
  have g1 : 0 ≤ G1 := by subst k1 e0 e1; linarith [c1]
  have q_x : x = u + 4 := by subst e0 e1; ring
  have q_h : h = -g + u + 4 := by subst e0 e1; ring
  have key : (0 : ℝ) ≤
      10 * g^3 + 3 * g^2 * u + g^2 * (4*g - 1)^2 + 22 * g^3 * G1 + g^2 * u * G1 +
      7 * g^2 * G1 * G1 := by
    positivity
  refine key.trans_eq ?_
  rw [q_x, q_h]
  subst k1
  unfold Phi
  ring

theorem H1_Em {x h b : ℝ}
    (h0 : 0 ≤ -h + x)
    (h1 : 0 ≤ -b + x - 1)
    (h2 : 0 ≤ b - 2)
    (c0 : 0 ≤ 2*h - 2*x + 1)
    (c2 : 0 ≤ 2*h - x - 1)
    : 0 ≤ (4*h*((2*h-x)*(x-1)))*(2*h-b)-4*h*x*(Phi h x b-b) := by
  obtain ⟨g, e0⟩ : ∃ y : ℝ, y = -h + x := ⟨_, rfl⟩
  obtain ⟨v, e1⟩ : ∃ y : ℝ, y = -b + x - 1 := ⟨_, rfl⟩
  obtain ⟨w, e2⟩ : ∃ y : ℝ, y = b - 2 := ⟨_, rfl⟩
  rw [← e0] at h0
  rw [← e1] at h1
  rw [← e2] at h2
  obtain ⟨G0, k0⟩ : ∃ y : ℝ, y = 1 - 2*g := ⟨_, rfl⟩
  have g0 : 0 ≤ G0 := by subst k0 e0 e1 e2; linarith [c0]
  obtain ⟨G2, k2⟩ : ∃ y : ℝ, y = -2*g + v + w + 2 := ⟨_, rfl⟩
  have g2 : 0 ≤ G2 := by subst k2 e0 e1 e2; linarith [c2]
  have q_x : x = v + w + 3 := by subst e0 e1 e2; ring
  have q_h : h = -g + v + w + 3 := by subst e0 e1 e2; ring
  have q_b : b = w + 2 := by subst e0 e1 e2; ring
  have key : (0 : ℝ) ≤
      (521/80) + (517/40) * v + (56/5) * g * v + (533/80) * v^2 + (449/40) * g * v^2 +
      (79/80) * v^3 + (1/5) * g^4 + (21/5) * g^3 * w + (57/20) * g^2 * v^2 +
      (29/80) * w * (2*g - 1)^2 + (79/80) * w * (2*g - v - 1)^2 + (71/16) * G2 + (389/40) * v * G2 +
      (1/4) * g * v * G2 + (389/80) * v^2 * G2 + (43/20) * G2 * (g - v - 1)^2 +
      12 * g * G2 * (g - v - 1)^2 + (1/16) * G2 * (2*g - 1)^2 + (39/20) * g * G2 * (2*g - 1)^2 +
      (3/16) * G0 * G0 * (2*g - v - 1)^2 + (11/10) * G0 * G0 * (g - v)^2 + 4 * g^2 * G2 * G2 +
      4 * G2 * G2 * (g - v - 1)^2 := by
    positivity
  refine key.trans_eq ?_
  rw [q_x, q_h, q_b]
  subst k0 k2
  unfold Phi
  ring

theorem H1_C2 {x h b : ℝ}
    (h0 : 0 ≤ -h + x)
    (h1 : 0 ≤ -b + x - 1)
    (h2 : 0 ≤ b - 2)
    (c0 : 0 ≤ 2*h - 2*x + 1)
    (c1 : 0 ≤ x - 4)
    (c2 : 0 ≤ 2*h - x - 1)
    : 0 ≤ 2*(4*h*((2*h-x)*(x-1)))*(2*h-b)-(2*h-1)*x*(4*Phi h x b-(2*x+1)) := by
  obtain ⟨g, e0⟩ : ∃ y : ℝ, y = -h + x := ⟨_, rfl⟩
  obtain ⟨v, e1⟩ : ∃ y : ℝ, y = -b + x - 1 := ⟨_, rfl⟩
  obtain ⟨w, e2⟩ : ∃ y : ℝ, y = b - 2 := ⟨_, rfl⟩
  rw [← e0] at h0
  rw [← e1] at h1
  rw [← e2] at h2
  obtain ⟨G0, k0⟩ : ∃ y : ℝ, y = 1 - 2*g := ⟨_, rfl⟩
  have g0 : 0 ≤ G0 := by subst k0 e0 e1 e2; linarith [c0]
  obtain ⟨G1, k1⟩ : ∃ y : ℝ, y = v + w - 1 := ⟨_, rfl⟩
  have g1 : 0 ≤ G1 := by subst k1 e0 e1 e2; linarith [c1]
  obtain ⟨G2, k2⟩ : ∃ y : ℝ, y = -2*g + v + w + 2 := ⟨_, rfl⟩
  have g2 : 0 ≤ G2 := by subst k2 e0 e1 e2; linarith [c2]
  have q_x : x = v + w + 3 := by subst e0 e1 e2; ring
  have q_h : h = -g + v + w + 3 := by subst e0 e1 e2; ring
  have q_b : b = w + 2 := by subst e0 e1 e2; ring
  have key : (0 : ℝ) ≤
      (534/25) + (158/5) * v + (952/25) * g * v + (546/25) * v^2 + (136/25) * g * v^2 +
      (24/5) * v^3 + (168/25) * g^2 * v^2 + (24/5) * w * (g - v - 1)^2 +
      (21/25) * w^2 * (2*g - 1)^2 + (8/25) * G1 * (g - v - 1)^2 + (72/25) * G1 * (2*g - 1)^2 +
      (8/25) * g * G1 * (2*g - 1)^2 + 24 * G2 + (502/25) * v * G2 + (996/25) * g * v * G2 +
      (146/25) * G2 * (g - v - 1)^2 + (652/25) * g * G2 * (g - v - 1)^2 +
      (42/25) * v * G2 * (2*g - 1)^2 + (16/25) * G0 * G0 * (g - v - 1)^2 +
      (21/25) * G0 * G0 * (2*g - v - 1)^2 + 2 * w * G0 * G2 + (26/25) * G0 * G2 * (g - v)^2 +
      (29/25) * G1 * G2 * (2*g - 1)^2 + 8 * G2 * G2 + 12 * v * G2 * G2 +
      8 * G2 * G2 * (g - v - 1)^2 := by
    positivity
  refine key.trans_eq ?_
  rw [q_x, q_h, q_b]
  subst k0 k1 k2
  unfold Phi
  ring

theorem H1_C3 {x h : ℝ}
    (h0 : 0 ≤ -h + x)
    (h1 : 0 ≤ x - 4)
    (c0 : 0 ≤ 2*h - 2*x + 1)
    (c1 : 0 ≤ 2*h - x - 1)
    : 0 ≤ 2*(4*h*((2*h-x)*(x-1)))*(2*h-x)*Phi h 1 x+2*h*x*(2*h-x)*(x-1)-2*(2*h-1)*x*Phi h x x*(2*Phi h 1 x-x) := by
  obtain ⟨g, e0⟩ : ∃ y : ℝ, y = -h + x := ⟨_, rfl⟩
  obtain ⟨u, e1⟩ : ∃ y : ℝ, y = x - 4 := ⟨_, rfl⟩
  rw [← e0] at h0
  rw [← e1] at h1
  obtain ⟨G0, k0⟩ : ∃ y : ℝ, y = 1 - 2*g := ⟨_, rfl⟩
  have g0 : 0 ≤ G0 := by subst k0 e0 e1; linarith [c0]
  obtain ⟨G1, k1⟩ : ∃ y : ℝ, y = -2*g + u + 3 := ⟨_, rfl⟩
  have g1 : 0 ≤ G1 := by subst k1 e0 e1; linarith [c1]
  have q_x : x = u + 4 := by subst e0 e1; ring
  have q_h : h = -g + u + 4 := by subst e0 e1; ring
  have key : (0 : ℝ) ≤
      (1186553/65536) + (925025/600704) * u^3 + (211225/1426672) * u^4 * (8*g - 3)^2 +
      (985893635/875364352) * (16*g - 5)^2 + (10729232857/54053748736) * u^3 * (16*g - 5)^2 +
      (2502424133/27026874368) * u^2 * G0 * (16*g - 5)^2 +
      (196939/10258176) * g^2 * u * G0 * (16*g - 5)^2 +
      (484852259/5067538944) * g * u^2 * G0 * (16*g - 5)^2 + (29205/27436) * u^3 * G1 +
      (145443/1426672) * u^3 * G1 * (8*g - 3)^2 + (26997791/27355136) * g * G1 * (16*g - 5)^2 +
      (26616791/1559242752) * u^2 * G1 * (16*g - 5)^2 + (444197/5129088) * g^3 * G1 * (16*g - 5)^2 +
      (16773/6838784) * g * G0 * G0 * (16*g - 5)^2 +
      (4280695/218841088) * u * G0 * G0 * (16*g - 5)^2 +
      (746227/5706688) * u^2 * G0 * G1 * (16*g - 5)^2 + (2692840263/54710272) * G1 * G1 +
      (65316961/1709696) * g * G1 * G1 + (13105971481/656523264) * u * G1 * G1 +
      (4702/6859) * u^2 * G1 * G1 + (985115/269952) * u * G1 * G1 * (g - 1)^2 +
      (57277803/3419392) * G1 * G1 * (4*g - 1)^2 +
      (515404949/328261632) * u * G1 * G1 * (8*g - 3)^2 +
      (444197/10258176) * g^2 * G1 * G1 * (16*g - 5)^2 := by
    positivity
  refine key.trans_eq ?_
  rw [q_x, q_h]
  subst k0 k1
  unfold Phi
  ring

theorem H1_C41 {x h : ℝ}
    (h0 : 0 ≤ -h + x)
    (h1 : 0 ≤ x - 4)
    (c0 : 0 ≤ 2*h - 2*x + 1)
    (c1 : 0 ≤ 2*h - x - 2)
    : 0 ≤ 2*(4*h*((2*h-x)*(x-1)))*(2*h-(x+1))*Phi h 1 (x+1)-2*(2*h-1)*x*Phi h x (x+1)*(2*Phi h 1 (x+1)-(x+1)) := by
  obtain ⟨g, e0⟩ : ∃ y : ℝ, y = -h + x := ⟨_, rfl⟩
  obtain ⟨u, e1⟩ : ∃ y : ℝ, y = x - 4 := ⟨_, rfl⟩
  rw [← e0] at h0
  rw [← e1] at h1
  obtain ⟨G0, k0⟩ : ∃ y : ℝ, y = 1 - 2*g := ⟨_, rfl⟩
  have g0 : 0 ≤ G0 := by subst k0 e0 e1; linarith [c0]
  obtain ⟨G1, k1⟩ : ∃ y : ℝ, y = -2*g + u + 2 := ⟨_, rfl⟩
  have g1 : 0 ≤ G1 := by subst k1 e0 e1; linarith [c1]
  have q_x : x = u + 4 := by subst e0 e1; ring
  have q_h : h = -g + u + 4 := by subst e0 e1; ring
  have key : (0 : ℝ) ≤
      2 * g^2 * G0 * (4*g - 1)^2 + 109 * g * u * G1 * G1 + u^2 * G1 * G1 * (4*g - 1)^2 +
      (5/2) * u^3 * (4*g - 1)^2 + (1/2) * u^2 * G0 * G1 * (4*g - 1)^2 + 25 * g * G0 * (4*g - 1)^2 +
      21 * G1 * G1 * (4*g - 1)^2 + 7 * u^2 * G0 * (4*g - 1)^2 + (25/4) * u * G0 * G1 * (4*g - 1)^2 +
      15 * G1 * (4*g - 1)^2 + 23 * G1 * G1 + 397 * g * G1 * G1 + 88 * G1 + (223/3) * u * G1 * G1 +
      (3/2) * g^2 * u * G0 * (4*g - 1)^2 + (5935/6) * u + (95/6) * g * u^2 + 5 * u^4 +
      (1/6) * g^2 * u + 3 * g^3 * u + 16 * g^5 * u + (2933/12) * u^2 + 2 * g^2 * u^2 + g +
      48 * g^4 * u + 1130 + (1/6) * g * u + (56/3) * u^3 + 12 * g * u^4 := by
    positivity
  refine key.trans_eq ?_
  rw [q_x, q_h]
  subst k0 k1
  unfold Phi
  ring

theorem H1_C4 {x h b : ℝ}
    (h0 : 0 ≤ -h + x)
    (h1 : 0 ≤ b - x - 2)
    (h2 : 0 ≤ -b + 2*h - 1)
    : 0 ≤ (4*h*((2*h-x)*(x-1)))*(2*h-b)-(2*h-1)*x*(2*Phi h x b-b) := by
  obtain ⟨g, e0⟩ : ∃ y : ℝ, y = -h + x := ⟨_, rfl⟩
  obtain ⟨v, e1⟩ : ∃ y : ℝ, y = b - x - 2 := ⟨_, rfl⟩
  obtain ⟨w, e2⟩ : ∃ y : ℝ, y = -b + 2*h - 1 := ⟨_, rfl⟩
  rw [← e0] at h0
  rw [← e1] at h1
  rw [← e2] at h2
  have q_x : x = 2*g + v + w + 3 := by subst e0 e1 e2; ring
  have q_h : h = g + v + w + 3 := by subst e0 e1 e2; ring
  have q_b : b = 2*g + 2*v + w + 5 := by subst e0 e1 e2; ring
  have key : (0 : ℝ) ≤
      57 + 40 * w + 7 * w^2 + 133 * v + 81 * v * w + 12 * v * w^2 + 104 * v^2 + 46 * v^2 * w +
      4 * v^2 * w^2 + 34 * v^3 + 8 * v^3 * w + 4 * v^4 + 110 * g + 68 * g * w + 10 * g * w^2 +
      208 * g * v + 94 * g * v * w + 8 * g * v * w^2 + 116 * g * v^2 + 28 * g * v^2 * w +
      20 * g * v^3 + 112 * g^2 + 60 * g^2 * w + 8 * g^2 * w^2 + 144 * g^2 * v + 40 * g^2 * v * w +
      40 * g^2 * v^2 + 72 * g^3 + 24 * g^3 * w + 40 * g^3 * v + 16 * g^4 := by
    positivity
  refine key.trans_eq ?_
  rw [q_x, q_h, q_b]
  unfold Phi
  ring

end Bound44
