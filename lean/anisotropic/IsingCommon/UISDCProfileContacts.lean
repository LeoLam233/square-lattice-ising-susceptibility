import IsingCommon.UISDCProfiles
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! The signed real-analytic profile contact on every prescribed positive
anisotropy. An actual first-tip witness excludes an identically zero profile. -/
noncomputable section
namespace LinIsing.UISDC.Lines
open Set Filter Function Real Targets Profiles
open scoped Topology

def height (r : ℝ) := π/(2*max 1 r)
def signedP (r b : ℝ) := invFun (profileP r) (cos b)
def signedQ (r b : ℝ) := invFun (profileQ r) (cos (r*b))
def contact (r b : ℝ) := signedP r b ^ 2-signedQ r b ^ 2

theorem profile_analytic (a b x : ℝ) : AnalyticAt ℝ (profile a b) x := by
  have lc (c : ℝ) : AnalyticAt ℝ (fun t : ℝ=>c*t) x := analyticAt_const.mul analyticAt_id
  have hs := Real.analyticAt_sinh.comp (lc b)
  have hc := Real.analyticAt_cosh.comp (lc b)
  have hn := (Real.cosh_pos (b*x)).ne'
  have hh := (Real.analyticAt_cosh.comp (lc a)).mul (hs.div hc hn)
  change AnalyticAt ℝ (fun u=>cosh (a*u)*tanh (b*u)) x
  simpa only [Real.tanh_eq_sinh_div_cosh,Function.comp_def,Pi.mul_def,Pi.div_def] using hh

theorem inverse_analytic {a b : ℝ} (ha : 0<a) (hb : 0<b) (y : ℝ) :
    AnalyticAt ℝ (invFun (profile a b)) y := by
  obtain ⟨x,rfl⟩ := profile_surjective ha hb y
  have h := analyticAt_comp_iff_of_deriv_ne_zero (g:=invFun (profile a b))
      (profile_analytic a b x) (profile_deriv_pos ha hb x).ne'
  apply h.mp
  rw [Function.invFun_comp (profile_strictMono ha hb).injective]
  exact analyticAt_id

theorem inverse_P_analytic {r : ℝ} (hr : 0<r) (b : ℝ) : AnalyticAt ℝ (invFun (profileP r)) b := by
  have e : profileP r=profile 1 r := by funext x;simp [profileP,profile]
  rw [e]
  exact inverse_analytic zero_lt_one hr b

theorem inverse_Q_analytic {r : ℝ} (hr : 0<r) (b : ℝ) : AnalyticAt ℝ (invFun (profileQ r)) b := by
  have e : profileQ r=profile r 1 := by funext x;simp [profileQ,profile]
  rw [e]
  exact inverse_analytic hr zero_lt_one b

theorem signed_profiles_analytic {r : ℝ} (hr : 0<r) (b : ℝ) :
    AnalyticAt ℝ (signedP r) b ∧ AnalyticAt ℝ (signedQ r) b ∧ AnalyticAt ℝ (contact r) b := by
  have hP : AnalyticAt ℝ (signedP r) b := (inverse_P_analytic hr _).comp Real.analyticAt_cos
  have hQ : AnalyticAt ℝ (signedQ r) b :=
    (inverse_Q_analytic hr _).comp (Real.analyticAt_cos.comp (analyticAt_const.mul analyticAt_id))
  exact ⟨hP,hQ,(hP.pow 2).sub (hQ.pow 2)⟩

theorem inverse_at_zero {f : ℝ→ℝ} (hf : StrictMono f) (hz : f 0=0) : invFun f 0=0 :=
  by simpa only [hz] using Function.leftInverse_invFun hf.injective 0

theorem inverse_pos {f : ℝ→ℝ} (hf : StrictMono f) (hs : Surjective f) (hz : f 0=0)
    {y : ℝ} (hy : 0 < y) : (0 : ℝ) < (invFun f y : ℝ) := by
  apply hf.lt_iff_lt.mp
  rw [hz,Function.rightInverse_invFun hs y]
  exact hy

theorem first_tip_not_contact {r : ℝ} (hr : 0<r) (hne : r≠1) : contact r (height r)≠0 := by
  obtain ⟨pmono,ps⟩ := profileP_bijection hr
  obtain ⟨qmono,qs⟩ := profileQ_bijection hr
  have pzero : profileP r 0=0 := by simp [profileP]
  have qzero : profileQ r 0=0 := by simp [profileQ]
  have πp := Real.pi_pos
  rcases lt_or_gt_of_ne hne with h|h
  · have hheight : height r=π/2 := by simp [height,max_eq_left h.le]
    have hcos : 0<cos (r*(π/2)) := cos_pos_of_mem_Ioo ⟨by nlinarith,by nlinarith⟩
    have hq := inverse_pos qmono qs qzero hcos
    rw [contact,signedP,signedQ,hheight,Real.cos_pi_div_two,inverse_at_zero pmono pzero]
    simpa only [zero_pow (by decide : 2≠0),zero_sub,neg_ne_zero] using pow_ne_zero 2 hq.ne'
  · have hprod : r*height r=π/2 := by rw [height,max_eq_right h.le];field_simp
    have hh : 0<height r := by unfold height;positivity
    have hl : height r<π/2 := by nlinarith [mul_lt_mul_of_pos_right h hh]
    have hc : 0<cos (height r) := cos_pos_of_mem_Ioo ⟨by linarith,hl⟩
    have hp := inverse_pos pmono ps pzero hc
    rw [contact,signedP,signedQ,hprod,Real.cos_pi_div_two,inverse_at_zero qmono qzero,zero_pow (by decide : 2≠0),sub_zero]
    exact pow_ne_zero 2 hp.ne'

theorem locally_isolated_contacts {r : ℝ} (hr : 0<r) (hne : r≠1) (b : ℝ) :
    ∀ᶠ x in 𝓝[≠] b, contact r x≠0 := by
  by_contra h
  have hs : ∃ᶠ x in 𝓝[≠] b,contact r x=0 := by simpa only [Filter.not_eventually,not_not] using h
  have ha : AnalyticOnNhd ℝ (contact r) univ := fun x _ => (signed_profiles_analytic hr x).2.2
  have he := ha.eq_of_frequently_eq (g:=fun _=>0) (fun _ _=>analyticAt_const) hs
  exact first_tip_not_contact hr hne (congrFun he (height r))
end LinIsing.UISDC.Lines
