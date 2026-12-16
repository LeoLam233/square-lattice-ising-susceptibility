import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Basic.Real.Basic

/-!
# The four-node condensation identity on the Ising spectral curve

This is an elementary algebraic replacement for the four-point restriction of
the elliptic Pfaffian. Angles enter only through their half-angle coordinates.
All equalities are polynomial after clearing the six denominators; in
particular π can be included and the signed zero mode need not be removed.
-/
namespace LinIsing.UISDC.RealSpin.FormFactor
noncomputable section

structure Point where
  s : ℝ   -- sin(θ/2)
  c : ℝ   -- cos(θ/2)
  r : ℝ   -- exp(-γ), signed at zero
  w : ℝ   -- √(2√B r)

variable (a b c d : Point)

def diff := a.s * b.c - a.c * b.s
def den := 1 - a.r * b.r
def kernel := a.w * b.w * diff a b / den a b
def Δ := a.w^2 * b.w^2 * (a.s^2 * b.c^2 - a.c^2 * b.s^2)
def Q := (b.r - a.r) * den a b

structure Dispersion (S G : ℝ) (a : Point) : Prop where
  norm : a.s^2 + a.c^2 = 1
  wt : a.w^2 = 2 * S * a.r
  rel : 1 + a.r^2 = 2 * a.r * (G - S^2 * (a.c^2 - a.s^2))

theorem diff_antisymm : diff b a = -diff a b := by unfold diff; ring

theorem kernel_antisymm : kernel b a = -kernel a b := by
  have e : den b a = den a b := by unfold den; ring
  rw [kernel, kernel, diff_antisymm, e]
  ring

theorem spectral {S G : ℝ} (ha : Dispersion S G a) (hb : Dispersion S G b) :
    Δ a b = Q a b := by
  have h : a.s^2 * b.c^2 - a.c^2 * b.s^2 = a.s^2 - b.s^2 := by
    linear_combination a.s^2 * hb.norm - b.s^2 * ha.norm
  unfold Δ Q den
  rw [ha.wt, hb.wt, h]
  linear_combination -b.r * ha.rel + a.r * hb.rel +
    2 * a.r * b.r * S^2 * ha.norm - 2 * a.r * b.r * S^2 * hb.norm

def six (u : Point → Point → ℝ) :=
    -u a b * u c d * (a.s*b.s*c.c*d.c + a.c*b.c*c.s*d.s)
    + u a c * u b d * (a.s*b.c*c.s*d.c + a.c*b.s*c.c*d.s)
    - u a d * u b c * (a.s*b.c*c.c*d.s + a.c*b.s*c.s*d.c)

set_option maxHeartbeats 2000000 in
theorem vandermonde :
    six a b c d Δ = a.w^2 * b.w^2 * c.w^2 * d.w^2 *
      (diff a b * diff a c * diff a d * diff b c * diff b d * diff c d) := by
  unfold six Δ diff
  ring

set_option maxHeartbeats 2000000 in
theorem paired :
    diff a b * diff c d * den a c * den a d * den b c * den b d -
    diff a c * diff b d * den a b * den a d * den b c * den c d +
    diff a d * diff b c * den a b * den a c * den b d * den c d =
    six a b c d Q := by
  unfold six diff Q den
  ring

set_option maxHeartbeats 2000000 in
theorem condense {S G : ℝ} (ha : Dispersion S G a) (hb : Dispersion S G b)
    (hc : Dispersion S G c) (hd : Dispersion S G d)
    (hab : den a b ≠ 0) (hac : den a c ≠ 0) (had : den a d ≠ 0)
    (hbc : den b c ≠ 0) (hbd : den b d ≠ 0) (hcd : den c d ≠ 0) :
    kernel a b * kernel c d - kernel a c * kernel b d + kernel a d * kernel b c =
      kernel a b * kernel a c * kernel a d * kernel b c * kernel b d * kernel c d := by
  have e : six a b c d Q = six a b c d Δ := by
    unfold six
    rw [spectral _ _ ha hb, spectral _ _ ha hc, spectral _ _ ha hd,
      spectral _ _ hb hc, spectral _ _ hb hd, spectral _ _ hc hd]
  have h := ((paired a b c d).trans e).trans (vandermonde a b c d)
  unfold kernel
  field_simp
  linear_combination a.w * b.w * c.w * d.w * h

end
end LinIsing.UISDC.RealSpin.FormFactor
