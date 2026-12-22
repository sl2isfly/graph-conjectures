import GraphConjectures.Bound46.Core

namespace Bound46

open Finset SimpleGraph

theorem exists_box {q : ℝ} (h1 : (3584 : ℝ) / 1024 < q) (h2 : q ≤ (8192 : ℝ) / 1024) :
    ∃ t ∈ boxes, ((t.1 : ℤ) : ℝ) / 1024 < q ∧ q ≤ ((t.2.1 : ℤ) : ℝ) / 1024 := by
  rcases le_or_gt q (4096 / 1024) with h | h
  · exact ⟨(3584, 4096, 86), by simp [boxes], by push_cast; linarith, by push_cast; linarith⟩
  clear h1; rename' h => h1
  rcases le_or_gt q (4509 / 1024) with h | h
  · exact ⟨(4096, 4509, 75), by simp [boxes], by push_cast; linarith, by push_cast; linarith⟩
  clear h1; rename' h => h1
  rcases le_or_gt q (4556 / 1024) with h | h
  · exact ⟨(4509, 4556, 0), by simp [boxes], by push_cast; linarith, by push_cast; linarith⟩
  clear h1; rename' h => h1
  rcases le_or_gt q (4749 / 1024) with h | h
  · exact ⟨(4556, 4749, 56), by simp [boxes], by push_cast; linarith, by push_cast; linarith⟩
  clear h1; rename' h => h1
  rcases le_or_gt q (4916 / 1024) with h | h
  · exact ⟨(4749, 4916, 0), by simp [boxes], by push_cast; linarith, by push_cast; linarith⟩
  clear h1; rename' h => h1
  rcases le_or_gt q (5119 / 1024) with h | h
  · exact ⟨(4916, 5119, 66), by simp [boxes], by push_cast; linarith, by push_cast; linarith⟩
  clear h1; rename' h => h1
  rcases le_or_gt q (5192 / 1024) with h | h
  · exact ⟨(5119, 5192, 61), by simp [boxes], by push_cast; linarith, by push_cast; linarith⟩
  clear h1; rename' h => h1
  rcases le_or_gt q (5370 / 1024) with h | h
  · exact ⟨(5192, 5370, 70), by simp [boxes], by push_cast; linarith, by push_cast; linarith⟩
  clear h1; rename' h => h1
  rcases le_or_gt q (5474 / 1024) with h | h
  · exact ⟨(5370, 5474, 0), by simp [boxes], by push_cast; linarith, by push_cast; linarith⟩
  clear h1; rename' h => h1
  rcases le_or_gt q (5719 / 1024) with h | h
  · exact ⟨(5474, 5719, 68), by simp [boxes], by push_cast; linarith, by push_cast; linarith⟩
  clear h1; rename' h => h1
  rcases le_or_gt q (5933 / 1024) with h | h
  · exact ⟨(5719, 5933, 73), by simp [boxes], by push_cast; linarith, by push_cast; linarith⟩
  clear h1; rename' h => h1
  rcases le_or_gt q (6092 / 1024) with h | h
  · exact ⟨(5933, 6092, 49), by simp [boxes], by push_cast; linarith, by push_cast; linarith⟩
  clear h1; rename' h => h1
  rcases le_or_gt q (6144 / 1024) with h | h
  · exact ⟨(6092, 6144, 17), by simp [boxes], by push_cast; linarith, by push_cast; linarith⟩
  clear h1; rename' h => h1
  rcases le_or_gt q (6392 / 1024) with h | h
  · exact ⟨(6144, 6392, 50), by simp [boxes], by push_cast; linarith, by push_cast; linarith⟩
  clear h1; rename' h => h1
  rcases le_or_gt q (6582 / 1024) with h | h
  · exact ⟨(6392, 6582, 32), by simp [boxes], by push_cast; linarith, by push_cast; linarith⟩
  clear h1; rename' h => h1
  rcases le_or_gt q (6791 / 1024) with h | h
  · exact ⟨(6582, 6791, 19), by simp [boxes], by push_cast; linarith, by push_cast; linarith⟩
  clear h1; rename' h => h1
  rcases le_or_gt q (6988 / 1024) with h | h
  · exact ⟨(6791, 6988, 40), by simp [boxes], by push_cast; linarith, by push_cast; linarith⟩
  clear h1; rename' h => h1
  rcases le_or_gt q (7188 / 1024) with h | h
  · exact ⟨(6988, 7188, 56), by simp [boxes], by push_cast; linarith, by push_cast; linarith⟩
  clear h1; rename' h => h1
  rcases le_or_gt q (7384 / 1024) with h | h
  · exact ⟨(7188, 7384, 44), by simp [boxes], by push_cast; linarith, by push_cast; linarith⟩
  clear h1; rename' h => h1
  rcases le_or_gt q (7578 / 1024) with h | h
  · exact ⟨(7384, 7578, 49), by simp [boxes], by push_cast; linarith, by push_cast; linarith⟩
  clear h1; rename' h => h1
  rcases le_or_gt q (7788 / 1024) with h | h
  · exact ⟨(7578, 7788, 25), by simp [boxes], by push_cast; linarith, by push_cast; linarith⟩
  clear h1; rename' h => h1
  rcases le_or_gt q (8007 / 1024) with h | h
  · exact ⟨(7788, 8007, 44), by simp [boxes], by push_cast; linarith, by push_cast; linarith⟩
  clear h1; rename' h => h1
  rcases le_or_gt q (8103 / 1024) with h | h
  · exact ⟨(8007, 8103, 0), by simp [boxes], by push_cast; linarith, by push_cast; linarith⟩
  clear h1; rename' h => h1
  exact ⟨(8103, 8192, 0), by simp [boxes], by push_cast; linarith, by push_cast; linarith⟩

theorem exists_boxX {q : ℝ} {x : ℤ} (hx5 : 5 ≤ x) (hx13 : x ≤ 13) (h8 : 8 < q) (hxq : (x : ℝ) + 1 ≤ q)
    (hB : q * (q - x) < 8 * x) :
    ∃ t ∈ boxesX, t.1 = x ∧ ((t.2.1 : ℤ) : ℝ) / 1024 < q ∧ q ≤ ((t.2.2 : ℤ) : ℝ) / 1024 := by
  interval_cases x
  · have h1 : (8192 : ℝ) / 1024 < q := by push_cast at hxq; linarith
    have h2 : q ≤ (9736 : ℝ) / 1024 := by
      by_contra hcon
      push Not at hcon
      push_cast at hB
      nlinarith
    rcases le_or_gt q (8547 / 1024) with h | h
    · exact ⟨(5, 8192, 8547), by simp [boxesX], by simp, by push_cast; linarith, by push_cast; linarith⟩
    clear h1; rename' h => h1
    rcases le_or_gt q (8818 / 1024) with h | h
    · exact ⟨(5, 8547, 8818), by simp [boxesX], by simp, by push_cast; linarith, by push_cast; linarith⟩
    clear h1; rename' h => h1
    rcases le_or_gt q (9081 / 1024) with h | h
    · exact ⟨(5, 8818, 9081), by simp [boxesX], by simp, by push_cast; linarith, by push_cast; linarith⟩
    clear h1; rename' h => h1
    rcases le_or_gt q (9247 / 1024) with h | h
    · exact ⟨(5, 9081, 9247), by simp [boxesX], by simp, by push_cast; linarith, by push_cast; linarith⟩
    clear h1; rename' h => h1
    rcases le_or_gt q (9441 / 1024) with h | h
    · exact ⟨(5, 9247, 9441), by simp [boxesX], by simp, by push_cast; linarith, by push_cast; linarith⟩
    clear h1; rename' h => h1
    exact ⟨(5, 9441, 9736), by simp [boxesX], by simp, by push_cast; linarith, by push_cast; linarith⟩
  · have h1 : (8192 : ℝ) / 1024 < q := by push_cast at hxq; linarith
    have h2 : q ≤ (10944 : ℝ) / 1024 := by
      by_contra hcon
      push Not at hcon
      push_cast at hB
      nlinarith
    rcases le_or_gt q (8993 / 1024) with h | h
    · exact ⟨(6, 8192, 8993), by simp [boxesX], by simp, by push_cast; linarith, by push_cast; linarith⟩
    clear h1; rename' h => h1
    rcases le_or_gt q (9623 / 1024) with h | h
    · exact ⟨(6, 8993, 9623), by simp [boxesX], by simp, by push_cast; linarith, by push_cast; linarith⟩
    clear h1; rename' h => h1
    rcases le_or_gt q (10194 / 1024) with h | h
    · exact ⟨(6, 9623, 10194), by simp [boxesX], by simp, by push_cast; linarith, by push_cast; linarith⟩
    clear h1; rename' h => h1
    rcases le_or_gt q (10590 / 1024) with h | h
    · exact ⟨(6, 10194, 10590), by simp [boxesX], by simp, by push_cast; linarith, by push_cast; linarith⟩
    clear h1; rename' h => h1
    exact ⟨(6, 10590, 10944), by simp [boxesX], by simp, by push_cast; linarith, by push_cast; linarith⟩
  · have h1 : (8192 : ℝ) / 1024 < q := by push_cast at hxq; linarith
    have h2 : q ≤ (12309 : ℝ) / 1024 := by
      by_contra hcon
      push Not at hcon
      push_cast at hB
      nlinarith
    rcases le_or_gt q (10105 / 1024) with h | h
    · exact ⟨(7, 8192, 10105), by simp [boxesX], by simp, by push_cast; linarith, by push_cast; linarith⟩
    clear h1; rename' h => h1
    rcases le_or_gt q (11062 / 1024) with h | h
    · exact ⟨(7, 10105, 11062), by simp [boxesX], by simp, by push_cast; linarith, by push_cast; linarith⟩
    clear h1; rename' h => h1
    rcases le_or_gt q (11781 / 1024) with h | h
    · exact ⟨(7, 11062, 11781), by simp [boxesX], by simp, by push_cast; linarith, by push_cast; linarith⟩
    clear h1; rename' h => h1
    exact ⟨(7, 11781, 12309), by simp [boxesX], by simp, by push_cast; linarith, by push_cast; linarith⟩
  · have h1 : (8704 : ℝ) / 1024 < q := by push_cast at hxq; linarith
    have h2 : q ≤ (13552 : ℝ) / 1024 := by
      by_contra hcon
      push Not at hcon
      push_cast at hB
      nlinarith
    rcases le_or_gt q (11415 / 1024) with h | h
    · exact ⟨(8, 8704, 11415), by simp [boxesX], by simp, by push_cast; linarith, by push_cast; linarith⟩
    clear h1; rename' h => h1
    rcases le_or_gt q (12713 / 1024) with h | h
    · exact ⟨(8, 11415, 12713), by simp [boxesX], by simp, by push_cast; linarith, by push_cast; linarith⟩
    clear h1; rename' h => h1
    exact ⟨(8, 12713, 13552), by simp [boxesX], by simp, by push_cast; linarith, by push_cast; linarith⟩
  · have h1 : (9728 : ℝ) / 1024 < q := by push_cast at hxq; linarith
    have h2 : q ≤ (15280 : ℝ) / 1024 := by
      by_contra hcon
      push Not at hcon
      push_cast at hB
      nlinarith
    rcases le_or_gt q (12865 / 1024) with h | h
    · exact ⟨(9, 9728, 12865), by simp [boxesX], by simp, by push_cast; linarith, by push_cast; linarith⟩
    clear h1; rename' h => h1
    rcases le_or_gt q (14400 / 1024) with h | h
    · exact ⟨(9, 12865, 14400), by simp [boxesX], by simp, by push_cast; linarith, by push_cast; linarith⟩
    clear h1; rename' h => h1
    exact ⟨(9, 14400, 15280), by simp [boxesX], by simp, by push_cast; linarith, by push_cast; linarith⟩
  · have h1 : (10752 : ℝ) / 1024 < q := by push_cast at hxq; linarith
    have h2 : q ≤ (16113 : ℝ) / 1024 := by
      by_contra hcon
      push Not at hcon
      push_cast at hB
      nlinarith
    rcases le_or_gt q (14387 / 1024) with h | h
    · exact ⟨(10, 10752, 14387), by simp [boxesX], by simp, by push_cast; linarith, by push_cast; linarith⟩
    clear h1; rename' h => h1
    exact ⟨(10, 14387, 16113), by simp [boxesX], by simp, by push_cast; linarith, by push_cast; linarith⟩
  · have h1 : (11776 : ℝ) / 1024 < q := by push_cast at hxq; linarith
    have h2 : q ≤ (17722 : ℝ) / 1024 := by
      by_contra hcon
      push Not at hcon
      push_cast at hB
      nlinarith
    rcases le_or_gt q (15808 / 1024) with h | h
    · exact ⟨(11, 11776, 15808), by simp [boxesX], by simp, by push_cast; linarith, by push_cast; linarith⟩
    clear h1; rename' h => h1
    exact ⟨(11, 15808, 17722), by simp [boxesX], by simp, by push_cast; linarith, by push_cast; linarith⟩
  · have h1 : (12800 : ℝ) / 1024 < q := by push_cast at hxq; linarith
    have h2 : q ≤ (19309 : ℝ) / 1024 := by
      by_contra hcon
      push Not at hcon
      push_cast at hB
      nlinarith
    rcases le_or_gt q (17279 / 1024) with h | h
    · exact ⟨(12, 12800, 17279), by simp [boxesX], by simp, by push_cast; linarith, by push_cast; linarith⟩
    clear h1; rename' h => h1
    exact ⟨(12, 17279, 19309), by simp [boxesX], by simp, by push_cast; linarith, by push_cast; linarith⟩
  · have h1 : (13824 : ℝ) / 1024 < q := by push_cast at hxq; linarith
    have h2 : q ≤ (20898 : ℝ) / 1024 := by
      by_contra hcon
      push Not at hcon
      push_cast at hB
      nlinarith
    rcases le_or_gt q (18707 / 1024) with h | h
    · exact ⟨(13, 13824, 18707), by simp [boxesX], by simp, by push_cast; linarith, by push_cast; linarith⟩
    clear h1; rename' h => h1
    exact ⟨(13, 18707, 20898), by simp [boxesX], by simp, by push_cast; linarith, by push_cast; linarith⟩

end Bound46
