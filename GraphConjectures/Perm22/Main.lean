import GraphConjectures.Perm22.Closed

/-!
# The recurrence of Kauers and Koutschan for the number of permutations with `π (i + 2) ≠ π i + 2`
-/

namespace Perm22

/-- The coefficient of `a n`. -/
def p0 (n : ℚ) : ℚ :=
  16 * n ^ 11 + 640 * n ^ 10 + 10332 * n ^ 9 + 84992 * n ^ 8 + 364242 * n ^ 7 + 680983 * n ^ 6 - 111530 * n ^ 5 - 1855253 * n ^ 4 - 824875 * n ^ 3 + 1387742 * n ^ 2 + 262711 * n

/-- The coefficient of `a (n + 1)`. -/
def p1 (n : ℚ) : ℚ :=
  16 * n ^ 11 + 720 * n ^ 10 + 13756 * n ^ 9 + 144684 * n ^ 8 + 903534 * n ^ 7 + 3326393 * n ^ 6 + 6459004 * n ^ 5 + 3536494 * n ^ 4 - 7414683 * n ^ 3 - 9705192 * n ^ 2 - 1050844 * n

/-- The coefficient of `a (n + 2)`. -/
def p2 (n : ℚ) : ℚ :=
  -16 * n ^ 11 - 720 * n ^ 10 - 13660 * n ^ 9 - 142300 * n ^ 8 - 890050 * n ^ 7 - 3442049 * n ^ 6 - 8216995 * n ^ 5 - 12034116 * n ^ 4 - 11544227 * n ^ 3 - 8507169 * n ^ 2 - 2212342 * n + 3492344

/-- The coefficient of `a (n + 3)`. -/
def p3 (n : ℚ) : ℚ :=
  -16 * n ^ 11 - 784 * n ^ 10 - 16828 * n ^ 9 - 207980 * n ^ 8 - 1631510 * n ^ 7 - 8398637 * n ^ 6 - 28077270 * n ^ 5 - 57059306 * n ^ 4 - 57004661 * n ^ 3 + 825228 * n ^ 2 + 45323852 * n + 19817984

/-- The coefficient of `a (n + 4)`. -/
def p4 (n : ℚ) : ℚ :=
  -48 * n ^ 10 - 2176 * n ^ 9 - 41332 * n ^ 8 - 427656 * n ^ 7 - 2629562 * n ^ 6 - 9855085 * n ^ 5 - 22162455 * n ^ 4 - 27689586 * n ^ 3 - 13772613 * n ^ 2 + 6680237 * n + 9586160

/-- The coefficient of `a (n + 5)`. -/
def p5 (n : ℚ) : ℚ :=
  -64 * n ^ 10 - 3008 * n ^ 9 - 60400 * n ^ 8 - 674256 * n ^ 7 - 4549208 * n ^ 6 - 18784740 * n ^ 5 - 45161616 * n ^ 4 - 52385912 * n ^ 3 - 2924668 * n ^ 2 + 44710768 * n + 22192864

/-- The coefficient of `a (n + 6)`. -/
def p6 (n : ℚ) : ℚ :=
  -64 * n ^ 8 - 1792 * n ^ 7 - 19856 * n ^ 6 - 122032 * n ^ 5 - 517688 * n ^ 4 - 1594200 * n ^ 3 - 2937392 * n ^ 2 - 2032472 * n + 557152

/-- The coefficient of `a (n + 7)`. -/
def p7 (n : ℚ) : ℚ :=
  -64 * n ^ 9 - 2624 * n ^ 8 - 44528 * n ^ 7 - 402736 * n ^ 6 - 2073752 * n ^ 5 - 5938996 * n ^ 4 - 8059160 * n ^ 3 - 1191064 * n ^ 2 + 7105324 * n + 3786960

/-- The coefficient of `a (n + 8)`. -/
def p8 (n : ℚ) : ℚ :=
  64 * n ^ 8 + 2176 * n ^ 7 + 29616 * n ^ 6 + 203584 * n ^ 5 + 728648 * n ^ 4 + 1213772 * n ^ 3 + 414196 * n ^ 2 - 943004 * n - 598208

theorem Ph_two (N : ℕ) : Ph (2 * (N + 1)) = Ph (2 * N) + f (2 * N + 1) + f (2 * N + 2) := by
  rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Ph_succ, Ph_succ]

/-- One step of the system that `Ge N`, `Go N`, `f N`, `f (2N)` and `Ph (2N)` satisfy. -/
theorem system (N : ℕ) : (f (N + 1) : ℚ) = 1 - (N + 1) * f N ∧
    (f (2 * (N + 1)) : ℚ) = 1 - (2 * N + 2) * (1 - (2 * N + 1) * f (2 * N)) ∧
    Ph (2 * (N + 1)) = Ph (2 * N) + (1 - (2 * N + 1) * f (2 * N)) + (1 - (2 * N + 2) * (1 - (2 * N + 1) * f (2 * N))) ∧
    Ge (N + 1) = -(N + 1) * Ge N - (1 - (2 * N + 1) * f (2 * N)) - Ph (2 * N) / 2 + f N / 2 ∧
    Go (N + 1) = -(N + 3 / 2) * Go N - (1 - (2 * N + 2) * (1 - (2 * N + 1) * f (2 * N)))
      - (Ph (2 * N) + (1 - (2 * N + 1) * f (2 * N))) / 2 := by
  have h1 : (f (2 * N + 1) : ℚ) = 1 - (2 * N + 1) * f (2 * N) := by rw [f_succ]; push_cast; ring
  have h2 : (f (2 * N + 2) : ℚ) = 1 - (2 * N + 2) * (1 - (2 * N + 1) * f (2 * N)) := by
    rw [show 2 * N + 2 = 2 * N + 1 + 1 by ring, f_succ, h1]; push_cast; ring
  refine ⟨f_succ N, h2, ?_, ?_, ?_⟩
  · rw [Ph_two, h1, h2]
  · rw [Ge_succ, h1]
  · rw [Go_succ, Ph_succ, h1, h2]

/-- The left hand side of the recurrence. -/
def lhs (a : ℕ → ℚ) (n : ℕ) : ℚ :=
  p0 n * a n + p1 n * a (n + 1) + p2 n * a (n + 2) + p3 n * a (n + 3) + p4 n * a (n + 4) + p5 n * a (n + 5) + p6 n * a (n + 6)
    + p7 n * a (n + 7) + p8 n * a (n + 8)

theorem lhs_even (N : ℕ) : lhs (fun n => count n) (2 * N + 4) = 0 := by
  have c0 := count_even N
  have c1 := count_odd N
  have c2 := count_even (N + 1)
  have c3 := count_odd (N + 1)
  have c4 := count_even (N + 2)
  have c5 := count_odd (N + 2)
  have c6 := count_even (N + 3)
  have c7 := count_odd (N + 3)
  have c8 := count_even (N + 4)
  obtain ⟨u1, v1, w1, x1, y1⟩ := system N
  obtain ⟨u2, v2, w2, x2, y2⟩ := system (N + 1)
  obtain ⟨u3, v3, w3, x3, y3⟩ := system (N + 2)
  obtain ⟨u4, v4, w4, x4, y4⟩ := system (N + 3)
  obtain ⟨u5, v5, w5, x5, y5⟩ := system (N + 4)
  obtain ⟨u6, v6, w6, x6, y6⟩ := system (N + 5)
  simp only [lhs]
  simp only [Nat.mul_add, Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul] at *
  rw [c0, c1, c2, c3, c4, c5, c6, c7, c8]
  push_cast at *
  generalize (N : ℚ) = x at *
  generalize Ge N = g0 at *
  generalize Go N = o0 at *
  generalize (f N : ℚ) = f0 at *
  generalize (f (2 * N) : ℚ) = h0 at *
  generalize Ph (2 * N) = q0 at *
  rw [x6, y6, u6, x5, y5, u5, v5, w5, x4, y4, u4, v4, w4, x3, y3, u3, v3, w3, x2, y2, u2, v2, w2, x1, y1, u1, v1, w1]
  simp only [p0, p1, p2, p3, p4, p5, p6, p7, p8]
  ring

theorem lhs_odd (N : ℕ) : lhs (fun n => count n) (2 * N + 5) = 0 := by
  have c0 := count_odd N
  have c1 := count_even (N + 1)
  have c2 := count_odd (N + 1)
  have c3 := count_even (N + 2)
  have c4 := count_odd (N + 2)
  have c5 := count_even (N + 3)
  have c6 := count_odd (N + 3)
  have c7 := count_even (N + 4)
  have c8 := count_odd (N + 4)
  obtain ⟨u1, v1, w1, x1, y1⟩ := system N
  obtain ⟨u2, v2, w2, x2, y2⟩ := system (N + 1)
  obtain ⟨u3, v3, w3, x3, y3⟩ := system (N + 2)
  obtain ⟨u4, v4, w4, x4, y4⟩ := system (N + 3)
  obtain ⟨u5, v5, w5, x5, y5⟩ := system (N + 4)
  obtain ⟨u6, v6, w6, x6, y6⟩ := system (N + 5)
  obtain ⟨u7, -, -, x7, -⟩ := system (N + 6)
  simp only [lhs]
  simp only [Nat.mul_add, Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul] at *
  rw [c0, c1, c2, c3, c4, c5, c6, c7, c8]
  push_cast at *
  generalize (N : ℚ) = x at *
  generalize Ge N = g0 at *
  generalize Go N = o0 at *
  generalize (f N : ℚ) = f0 at *
  generalize (f (2 * N) : ℚ) = h0 at *
  generalize Ph (2 * N) = q0 at *
  rw [x7, u7, x6, y6, u6, v6, w6, x5, y5, u5, v5, w5, x4, y4, u4, v4, w4, x3, y3, u3, v3, w3, x2, y2, u2, v2, w2, x1, y1, u1, v1, w1]
  simp only [p0, p1, p2, p3, p4, p5, p6, p7, p8]
  ring

theorem count_small : count 0 = 1 ∧ count 1 = 1 ∧ count 2 = 2 ∧ count 3 = 5 := by decide +kernel

theorem count_values : (count 4 : ℚ) = 18 ∧ (count 5 : ℚ) = 75 ∧ (count 6 : ℚ) = 410 ∧ (count 7 : ℚ) = 2729 ∧ (count 8 : ℚ) = 20906 ∧
    (count 9 : ℚ) = 181499 ∧ (count 10 : ℚ) = 1763490 ∧ (count 11 : ℚ) = 18943701 := by
  refine ⟨(count_even 0).trans ?_, (count_odd 0).trans ?_, (count_even 1).trans ?_, (count_odd 1).trans ?_, (count_even 2).trans ?_,
    (count_odd 2).trans ?_, (count_even 3).trans ?_, (count_odd 3).trans ?_⟩ <;>
  norm_num [Ge, Go, f, Finset.sum_range_succ]

theorem lhs_eq_zero (n : ℕ) : lhs (fun n => count n) n = 0 := by
  rcases Nat.lt_or_ge n 4 with h | h
  · obtain ⟨a0, a1, a2, a3⟩ := count_small
    obtain ⟨a4, a5, a6, a7, a8, a9, a10, a11⟩ := count_values
    interval_cases n <;> simp only [lhs, Nat.reduceAdd, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11] <;>
      norm_num [p0, p1, p2, p3, p4, p5, p6, p7, p8]
  · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ m by omega)
      rw [show 2 * (2 + N) = 2 * N + 4 by ring]; exact lhs_even N
    · obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ m by omega)
      rw [show 2 * (2 + N) + 1 = 2 * N + 5 by ring]; exact lhs_odd N

end Perm22
