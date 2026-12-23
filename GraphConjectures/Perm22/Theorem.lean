import GraphConjectures.Perm22.Main

/-!
# Challenge 1 of Spahn and Zeilberger

`count n` is the number of permutations `π` of `{0, …, n-1}` such that `π (i + 2) ≠ π i + 2` for all `i` (OEIS A189281).  Kauers and Koutschan
guessed that this sequence satisfies a linear recurrence of order 8 with polynomial coefficients of degree 11 ("Guessing with little
data", 2022, Conjecture 10), and Spahn and Zeilberger asked for a proof (2023, Challenge 1).

The first proof is by C. Davis (November 2026, repository `1337isnot1337/solved-conjectures`), with a Lean formalization.  The proof in this
folder was found independently.  It gives the same closed formula by another route: insertion of the largest value instead of
inclusion-exclusion, and the product formula for the polynomials `s_m` instead of Schur functions.
-/

namespace Perm22

/-- The numbers `f j` are the numbers of derangements up to sign. -/
theorem f_eq (j : ℕ) : f j = (-1) ^ j * numDerangements j := by
  induction j with
  | zero => simp [f]
  | succ j ih =>
    have h : ((-1 : ℤ) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; simp
    rw [f, ih, numDerangements_succ, pow_succ]
    linear_combination -h

/-- **The recurrence of Kauers and Koutschan.** -/
theorem recurrence (n : ℕ) :
    ((16 * n ^ 11 + 640 * n ^ 10 + 10332 * n ^ 9 + 84992 * n ^ 8 + 364242 * n ^ 7 + 680983 * n ^ 6 - 111530 * n ^ 5 - 1855253 * n ^ 4 - 824875 * n ^ 3 + 1387742 * n ^ 2 + 262711 * n) * count n +
      (16 * n ^ 11 + 720 * n ^ 10 + 13756 * n ^ 9 + 144684 * n ^ 8 + 903534 * n ^ 7 + 3326393 * n ^ 6 + 6459004 * n ^ 5 + 3536494 * n ^ 4 - 7414683 * n ^ 3 - 9705192 * n ^ 2 - 1050844 * n) * count (n + 1) +
      (-16 * n ^ 11 - 720 * n ^ 10 - 13660 * n ^ 9 - 142300 * n ^ 8 - 890050 * n ^ 7 - 3442049 * n ^ 6 - 8216995 * n ^ 5 - 12034116 * n ^ 4 - 11544227 * n ^ 3 - 8507169 * n ^ 2 - 2212342 * n + 3492344) * count (n + 2) +
      (-16 * n ^ 11 - 784 * n ^ 10 - 16828 * n ^ 9 - 207980 * n ^ 8 - 1631510 * n ^ 7 - 8398637 * n ^ 6 - 28077270 * n ^ 5 - 57059306 * n ^ 4 - 57004661 * n ^ 3 + 825228 * n ^ 2 + 45323852 * n + 19817984) * count (n + 3) +
      (-48 * n ^ 10 - 2176 * n ^ 9 - 41332 * n ^ 8 - 427656 * n ^ 7 - 2629562 * n ^ 6 - 9855085 * n ^ 5 - 22162455 * n ^ 4 - 27689586 * n ^ 3 - 13772613 * n ^ 2 + 6680237 * n + 9586160) * count (n + 4) +
      (-64 * n ^ 10 - 3008 * n ^ 9 - 60400 * n ^ 8 - 674256 * n ^ 7 - 4549208 * n ^ 6 - 18784740 * n ^ 5 - 45161616 * n ^ 4 - 52385912 * n ^ 3 - 2924668 * n ^ 2 + 44710768 * n + 22192864) * count (n + 5) +
      (-64 * n ^ 8 - 1792 * n ^ 7 - 19856 * n ^ 6 - 122032 * n ^ 5 - 517688 * n ^ 4 - 1594200 * n ^ 3 - 2937392 * n ^ 2 - 2032472 * n + 557152) * count (n + 6) +
      (-64 * n ^ 9 - 2624 * n ^ 8 - 44528 * n ^ 7 - 402736 * n ^ 6 - 2073752 * n ^ 5 - 5938996 * n ^ 4 - 8059160 * n ^ 3 - 1191064 * n ^ 2 + 7105324 * n + 3786960) * count (n + 7) +
      (64 * n ^ 8 + 2176 * n ^ 7 + 29616 * n ^ 6 + 203584 * n ^ 5 + 728648 * n ^ 4 + 1213772 * n ^ 3 + 414196 * n ^ 2 - 943004 * n - 598208) * count (n + 8) : ℤ) = 0 := by
  have h := lhs_eq_zero n
  simp only [lhs, p0, p1, p2, p3, p4, p5, p6, p7, p8] at h
  exact_mod_cast h

end Perm22

#print axioms Perm22.recurrence
#print axioms Perm22.count_even
#print axioms Perm22.count_odd
