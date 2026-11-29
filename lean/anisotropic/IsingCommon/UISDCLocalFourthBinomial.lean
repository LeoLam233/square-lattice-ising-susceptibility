import IsingCommon.UISDCLocalFourthBallFlux
import Mathlib.Analysis.Complex.TaylorSeries

/-! Exact real binomial series for arbitrary (including half-integer)
positive exponent, used with p=n/2 in the angular exponential bound. -/
namespace LinIsing.UISDC.Fourth
noncomputable section
open Complex Set Metric Filter
open scoped Topology BigOperators

def rising (p : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => rising p n*(p+n)

theorem rising_nonneg {p : ℝ} (hp : 0≤p) (n : ℕ) : 0≤rising p n := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih => exact mul_nonneg ih (by positivity)

def binomialAnalytic (p : ℝ) (z : ℂ) : ℂ := (1-z)^(-(p:ℂ))

theorem right_half_disk {z : ℂ} (hz : z∈ball (0:ℂ) 1) : (1-z)∈slitPlane := by
  left
  have h := z.re_le_norm.trans_lt (by simpa only [Metric.mem_ball,dist_zero_right] using hz)
  simpa only [Complex.sub_re,Complex.one_re,sub_pos] using h

theorem binomial_differentiates (p : ℝ) {z : ℂ} (hz : z∈ball (0:ℂ) 1) :
    HasDerivAt (binomialAnalytic p) ((p:ℂ)*binomialAnalytic (p+1) z) z := by
  have hbase : HasDerivAt (fun y : ℂ => 1-y) (-1) z := by
    simpa only [zero_sub,id_eq] using (hasDerivAt_const z (1:ℂ)).fun_sub (hasDerivAt_id z)
  have h := hbase.cpow_const (c:=-(p:ℂ)) (right_half_disk hz)
  apply h.congr_deriv
  unfold binomialAnalytic
  push_cast
  rw [show -(p:ℂ)-1= -((p:ℂ)+1) by ring]
  ring

theorem binomial_iterated (p : ℝ) (n : ℕ) {z : ℂ} (hz : z∈ball (0:ℂ) 1) :
    iteratedDeriv n (binomialAnalytic p) z=(rising p n:ℂ)*binomialAnalytic (p+n) z := by
  induction n generalizing z with
  | zero => simp [rising]
  | succ n ih =>
    have he : iteratedDeriv n (binomialAnalytic p) =ᶠ[𝓝 z]
        (fun w => (rising p n:ℂ)*binomialAnalytic (p+n) w) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) (fun _ h => ih h)
    rw [iteratedDeriv_succ,he.deriv_eq,((binomial_differentiates (p+n) hz).const_mul (rising p n:ℂ)).deriv]
    simp only [rising,Nat.cast_succ,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_natCast]
    rw [←add_assoc,mul_assoc]

theorem binomial_series (p : ℝ) {t : ℝ} (ht : 0≤t) (ht' : t<1) :
    HasSum (fun q : ℕ => rising p q*t^q/(q.factorial:ℝ)) ((1-t)^(-p)) := by
  have h0 : (0:ℂ)∈ball (0:ℂ) 1 := mem_ball_self one_pos
  have hz : (t:ℂ)∈ball (0:ℂ) 1 := by simpa [Metric.mem_ball,abs_of_nonneg ht] using ht'
  have ha : DifferentiableOn ℂ (binomialAnalytic p) (ball (0:ℂ) 1) := fun z h => (binomial_differentiates p h).differentiableAt.differentiableWithinAt
  have h := Complex.hasSum_taylorSeries_on_ball ha hz
  have hh : HasSum (fun q : ℕ => ((rising p q*t^q/(q.factorial:ℝ) : ℝ):ℂ)) (((1-t)^(-p):ℝ):ℂ) := by
    convert h using 1
    · funext q
      rw [binomial_iterated p q h0]
      simp only [binomialAnalytic,sub_zero,Complex.one_cpow,mul_one,smul_eq_mul,
        Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast]
      ring
    · unfold binomialAnalytic
      rw [Complex.ofReal_cpow (by linarith : 0≤1-t)]
      push_cast
      rfl
  exact Complex.hasSum_ofReal.mp hh

end
end LinIsing.UISDC.Fourth
