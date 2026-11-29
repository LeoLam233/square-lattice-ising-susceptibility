import IsingCommon.ISOOrigin

/-! The actual susceptibility prefactors and their physical exponential
coordinates are regular units at every nonaxis point of the unit circle. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric
open scoped Topology

def offUnitAxes (z : ℂ) : Prop := ‖z‖=1 ∧ z^4≠1

theorem unit_re_lt_one {z : ℂ} (hz : ‖z‖=1) (hne : z≠1) : z.re<1 := by
  have h := (Complex.re_le_norm z).trans_eq hz
  refine lt_of_le_of_ne h ?_
  intro he
  have hi : z.im=0 := Complex.abs_re_eq_norm.mp (by rw [he,abs_one,hz])
  exact hne (Complex.ext he hi)

theorem off_axes_inv {z : ℂ} (hz : offUnitAxes z) : offUnitAxes z⁻¹ := by
  refine ⟨by rw [norm_inv,hz.1,inv_one],?_⟩
  intro h
  apply hz.2
  have h' := congrArg (fun y : ℂ => y⁻¹) h
  simpa only [inv_pow,inv_inv,inv_one] using h'

theorem off_axes_im {z : ℂ} (hz : offUnitAxes z) : z.im≠0 := by
  intro hi
  have h : z=(z.re:ℂ) := Complex.ext rfl hi
  have hr : |z.re|=1 := (Complex.abs_re_eq_norm.mpr hi).trans hz.1
  rcases abs_eq (show (0:ℝ)≤1 by norm_num) |>.mp hr with hp|hp
  · apply hz.2; rw [h,hp]; norm_num
  · apply hz.2; rw [h,hp]; norm_num

theorem off_axes_ne_zero {z : ℂ} (hz : offUnitAxes z) : z≠0 := by
  intro h; exact (off_axes_im hz) (by simp [h])

theorem fourth_unit_at {z : ℂ} (hz : offUnitAxes z) :
    AnalyticAt ℂ (fun s : ℂ => (1-s^4)^(4⁻¹:ℂ)) z ∧ (1-z^4)^(4⁻¹:ℂ)≠0 := by
  have hr := unit_re_lt_one (z:=z^4) (by rw [norm_pow,hz.1,one_pow]) hz.2
  have hp : 1-z^4∈Complex.slitPlane := Or.inl (by rw [Complex.sub_re,Complex.one_re]; linarith)
  exact ⟨(analyticAt_const.sub (analyticAt_id.pow 4)).cpow analyticAt_const hp,Complex.cpow_ne_zero_iff.mpr (Or.inl (sub_ne_zero.mpr hz.2.symm))⟩

theorem physical_prefactor_unit (p : Phase) {z : ℂ} (hz : offUnitAxes z) : AnalyticAt ℂ (prefactor p) z ∧ prefactor p z≠0 := by
  cases p with
  | high => exact ⟨(fourth_unit_at hz).1.div analyticAt_id (off_axes_ne_zero hz),div_ne_zero (fourth_unit_at hz).2 (off_axes_ne_zero hz)⟩
  | low => exact ⟨(fourth_unit_at (off_axes_inv hz)).1.comp (f:=fun w : ℂ => w⁻¹) (analyticAt_id.inv (off_axes_ne_zero hz)),(fourth_unit_at (off_axes_inv hz)).2⟩

def betaRadical (s : ℂ) : ℂ := (1+s^2)^(2⁻¹:ℂ)
def highExponential (s : ℂ) : ℂ := s+betaRadical s

theorem beta_radical_squared (s : ℂ) : (betaRadical s)^2=1+s^2 := by
  simpa only [betaRadical,Nat.cast_ofNat] using Complex.cpow_nat_inv_pow (1+s^2) (n:=2) (by decide)

theorem beta_radical_analytic {z : ℂ} (hz : offUnitAxes z) : AnalyticAt ℂ betaRadical z := by
  have hn : -(z^2)≠1 := by
    intro h; apply hz.2
    have he : z^2=-1 := by linear_combination -h
    calc z^4=(z^2)^2 := by ring
         _=1 := by rw [he]; norm_num
  have hr := unit_re_lt_one (z:=-(z^2)) (by rw [norm_neg,norm_pow,hz.1,one_pow]) hn
  have hp : 1+z^2∈Complex.slitPlane := Or.inl (by rw [Complex.add_re,Complex.one_re]; rw [Complex.neg_re] at hr; linarith)
  exact (analyticAt_const.add (analyticAt_id.pow 2)).cpow analyticAt_const hp

theorem beta_exponential_equation {z r : ℂ} (h : r^2=1+z^2) : (z+r)^2-2*z*(z+r)-1=0 := by
  linear_combination h

theorem high_exp_equation (z : ℂ) : highExponential z^2-2*z*highExponential z-1=0 :=
  beta_exponential_equation (beta_radical_squared z)

theorem low_exp_equation {z : ℂ} (h : z≠0) : lowExponential z^2-2*z*lowExponential z-1=0 := by
  apply beta_exponential_equation (r:=z*betaRadical z⁻¹)
  rw [mul_pow,beta_radical_squared]
  field_simp
  ring

theorem nonreal_exponential_data {z w : ℂ} (hi : z.im≠0) (he : w^2-2*z*w-1=0) :
    w≠0 ∧ w≠1 ∧ w∈Complex.slitPlane := by
  have hne : w≠0 := by intro h; rw [h] at he; norm_num at he
  have htr : w-w⁻¹=2*z := by
    apply (mul_left_inj' hne).mp
    field_simp [hne] at *
    linear_combination he
  have him : w.im≠0 := by
    intro h
    apply hi
    have ha := congrArg Complex.im htr
    simp [Complex.inv_im,Complex.mul_im,h] at ha
    linarith
  exact ⟨hne,fun h => him (by simp [h]),Or.inr him⟩

theorem physical_beta_exponentials {z : ℂ} (hz : offUnitAxes z) :
    (AnalyticAt ℂ highExponential z ∧ highExponential z≠0 ∧ highExponential z≠1 ∧ highExponential z∈Complex.slitPlane) ∧
    (AnalyticAt ℂ lowExponential z ∧ lowExponential z≠0 ∧ lowExponential z≠1 ∧ lowExponential z∈Complex.slitPlane) := by
  refine ⟨⟨analyticAt_id.add (beta_radical_analytic hz),nonreal_exponential_data (off_axes_im hz) (high_exp_equation z)⟩,?_⟩
  have ha : AnalyticAt ℂ (fun w : ℂ => betaRadical w⁻¹) z :=
    (beta_radical_analytic (off_axes_inv hz)).comp (f:=fun w : ℂ => w⁻¹) (analyticAt_id.inv (off_axes_ne_zero hz))
  refine ⟨analyticAt_id.add (analyticAt_id.mul ha),?_⟩
  exact nonreal_exponential_data (off_axes_im hz) (low_exp_equation (off_axes_ne_zero hz))

theorem high_beta_unit {J : ℝ} (hJ : 0<J) {z : ℂ} (hz : offUnitAxes z) :
    AnalyticAt ℂ (highBeta J) z ∧ highBeta J z≠0 := by
  obtain ⟨ha,h0,h1,hsl⟩ := (physical_beta_exponentials hz).1
  have hJ' : (2:ℂ)*(J:ℂ)≠0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hJ.ne')
  have hn : Complex.log (highExponential z)≠0 := by
    intro h; apply h1; rw [←Complex.exp_log h0,h,Complex.exp_zero]
  exact ⟨(ha.clog hsl).div analyticAt_const hJ',div_ne_zero hn hJ'⟩

end
end LinIsing.ISO
