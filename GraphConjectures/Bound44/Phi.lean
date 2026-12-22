import Mathlib

namespace Bound44

/-- With `q = 2h`: the condition `2 + √(2((a-1)² + (b-1)² + m m' - a b)) < q` for an edge with degrees
`a`, `b` and average neighbour degrees `m`, `m'` reads `m m' < Phi h a b`. -/
def Phi (h a b : ℝ) : ℝ := 2 * (h - 1) ^ 2 - (a - 1) ^ 2 - (b - 1) ^ 2 + a * b

end Bound44
