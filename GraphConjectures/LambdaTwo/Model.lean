import GraphConjectures.LambdaTwo.Checker

/-!
# The polynomials behind the real inequalities

Every polynomial is written down twice, for the checker and for real numbers.
-/

namespace LambdaTwo

open SOS

/-- `G = N e - e² - (l+1)² - c₁` with `N = 2 t e` and `c₁ = 1/9 + 2ν(N - e - l - 1 + 1/3) - ν²(N - 3)`. -/
def GX (nu t e l : Ex) : Ex :=
  2 * t * e * e - e * e - (l + 1) * (l + 1) -
    (.q 1 9 + 2 * nu * (2 * t * e - e - l - 1 + .q 1 3) - nu * nu * (2 * t * e - 3))

@[inherit_doc GX]
noncomputable def GR (nu t e l : ℝ) : ℝ :=
  2 * t * e * e - e * e - (l + 1) * (l + 1) -
    (1 / 9 + 2 * nu * (2 * t * e - e - l - 1 + 1 / 3) - nu * nu * (2 * t * e - 3))

/-- The polynomial that has to be nonnegative; `K = (a₁ t e - a₀ l) / l`. -/
def PX (s2 s1 a1 a0 q wl ai nu t e l : Ex) : Ex :=
  4 * e * e * e * l * (l + 2) * (s2 * (q * (wl - 1) - l) + s1 * t * (e - 1)) -
    GX nu t e l * (2 * s1 * e * e * l * l + 4 * e * l * (a1 * t * e - a0 * l) +
      2 * (a1 * t * e - a0 * l) * (a1 * t * e - a0 * l) + 2 * e * l * l - q * s2 * ai * e * l * l)

@[inherit_doc PX]
noncomputable def PR (s2 s1 a1 a0 q wl ai nu t e l : ℝ) : ℝ :=
  4 * e * e * e * l * (l + 2) * (s2 * (q * (wl - 1) - l) + s1 * t * (e - 1)) -
    GR nu t e l * (2 * s1 * e * e * l * l + 4 * e * l * (a1 * t * e - a0 * l) +
      2 * (a1 * t * e - a0 * l) * (a1 * t * e - a0 * l) + 2 * e * l * l - q * s2 * ai * e * l * l)

/-- The polynomial of the sparse region; `a` is the largest eigenvalue minus `t`, and `N = l t`. -/
def QX (a l t : Ex) : Ex :=
  (l * (a * a + 2 * a * t + l * l + (a + l - .q 1 4 * (l * t - 3) + .q 4 9)) - l * t * (l + 2)) * (l + 2 * a + 2 * t) +
    9 * (l * t) * (a + t) * (l + 2) - 2 * (a + t) * (l + .q 17 12) * (l + 2) * (l + 2 * a + 2 * t)

@[inherit_doc QX]
noncomputable def QR (a l t : ℝ) : ℝ :=
  (l * (a * a + 2 * a * t + l * l + (a + l - 1 / 4 * (l * t - 3) + 4 / 9)) - l * t * (l + 2)) * (l + 2 * a + 2 * t) +
    9 * (l * t) * (a + t) * (l + 2) - 2 * (a + t) * (l + 17 / 12) * (l + 2) * (l + 2 * a + 2 * t)

variable (x y z : ℝ)

theorem ev_QX (a l t : Ex) : ev x y z (QX a l t) = QR (ev x y z a) (ev x y z l) (ev x y z t) := by
  simp [QX, QR]

theorem ev_GX (nu t e l : Ex) :
    ev x y z (GX nu t e l) = GR (ev x y z nu) (ev x y z t) (ev x y z e) (ev x y z l) := by
  simp [GX, GR]

theorem ev_PX (s2 s1 a1 a0 q wl ai nu t e l : Ex) :
    ev x y z (PX s2 s1 a1 a0 q wl ai nu t e l) =
      PR (ev x y z s2) (ev x y z s1) (ev x y z a1) (ev x y z a0) (ev x y z q) (ev x y z wl) (ev x y z ai)
        (ev x y z nu) (ev x y z t) (ev x y z e) (ev x y z l) := by
  simp [PX, PR, ev_GX]

end LambdaTwo
