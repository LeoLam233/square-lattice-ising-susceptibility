import IsingCommon.ExactLowerSide
import IsingCommon.ISOTemperatureUnits

/-! The actual radial point s* and the orientation of the energy change. -/
namespace LinIsing.ISO.Sharp.Five
noncomputable section
open Complex Filter Set MeasureTheory Metric Asymptotics
open BoundaryJets.Appendix BoundaryJets.RadialContinuation
open IsingBulk.AnisoF002.NegativeHT.Angular
open LinIsing.UISDC.Radial.Chart
open scoped BigOperators Topology Real
variable {n m : ℕ} {x q : ℝ} {σ : Sign}
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate

def sStar : ℂ := (-1-I*(Real.sqrt 15:ℂ))/4
def sRadial (z : ℂ) := (1-z)*sStar
def φ (z : ℂ) := -energy (sRadial z)-1/2
def ξ (z : ℂ) := 1+(2*energy (sRadial z))⁻¹
def BStar : ℂ := prefactor .high sStar * (coefficient:ℂ) * (-I*(Real.sqrt 15:ℂ))^11

theorem star_re : sStar.re= -1/4 := by norm_num [sStar,div_re]
theorem star_im : sStar.im= -Real.sqrt 15/4 := by norm_num [sStar,div_im]

theorem star_norm : ‖sStar‖=1 := by
  have e : ‖sStar‖^2=1 := by
    rw [←normSq_eq_norm_sq,normSq_apply,star_re,star_im]
    nlinarith [Real.sq_sqrt (show (0:ℝ)≤15 by norm_num)]
  nlinarith [norm_nonneg sStar]

theorem star_ne : sStar≠0 := norm_ne_zero_iff.mp (star_norm.trans_ne one_ne_zero)

theorem star_energy : energy sStar= -1/2 := by
  rw [energy,Complex.inv_eq_conj star_norm]
  apply Complex.ext <;> norm_num [star_re,div_re,div_im]

theorem star_diff : sStar-sStar⁻¹= -I*(Real.sqrt 15:ℂ)/2 := by
  rw [Complex.inv_eq_conj star_norm]
  apply Complex.ext <;> norm_num [star_im,div_re,div_im]
  ring

theorem star_square : sStar^2=(-7+I*(Real.sqrt 15:ℂ))/8 := by
  have hs : (Real.sqrt 15:ℂ)^2=15 := by exact_mod_cast Real.sq_sqrt (show (0:ℝ)≤15 by norm_num)
  unfold sStar
  linear_combination ((Real.sqrt 15:ℂ)^2/16)*I_sq - hs/16

theorem star_fourth : sStar^4=(17-7*I*(Real.sqrt 15:ℂ))/32 := by
  have hs : (Real.sqrt 15:ℂ)^2=15 := by exact_mod_cast Real.sq_sqrt (show (0:ℝ)≤15 by norm_num)
  rw [show 4=2*2 by rfl,pow_mul,star_square]
  linear_combination ((Real.sqrt 15:ℂ)^2/64)*I_sq - hs/64

theorem star_off : offUnitAxes sStar := by
  refine ⟨star_norm,?_⟩
  rw [star_fourth]
  intro h
  have := congrArg Complex.re h
  norm_num [div_re] at this

theorem s_zero : sRadial 0=sStar := by simp [sRadial]
theorem s_analytic : AnalyticAt ℂ sRadial 0 :=
  (analyticAt_const.sub analyticAt_id).mul analyticAt_const
theorem s_deriv : HasDerivAt sRadial (-sStar) 0 := by
  simpa only [neg_one_mul,sRadial] using! (((hasDerivAt_id' (0:ℂ)).const_sub 1).mul_const sStar)

theorem φ_zero : φ 0=0 := by rw [φ,s_zero,star_energy];ring

theorem φ_analytic : AnalyticAt ℂ φ 0 :=
  (s_analytic.add (s_analytic.inv (by rw [s_zero];exact star_ne))).neg.sub analyticAt_const

theorem φ_deriv : deriv φ 0= -I*(Real.sqrt 15:ℂ)/2 := by
  have hn : sRadial 0≠0 := by rw [s_zero];exact star_ne
  have e := ((s_deriv.add (s_deriv.inv hn)).neg.sub_const ((1:ℂ)/2)).deriv
  rw [s_zero] at e
  rw [←star_diff]
  apply e.trans
  have h := star_ne
  field_simp
  ring

theorem φ_negative : (deriv φ 0).im<0 := by
  rw [φ_deriv]
  norm_num [div_im]
  linarith [Real.sqrt_pos_of_pos (show (0:ℝ)<15 by norm_num)]

theorem φ_ne : deriv φ 0≠0 := by
  intro h
  have := φ_negative
  rw [h,zero_im] at this
  exact lt_irrefl _ this

theorem φ_tendsto : Tendsto φ (𝓝[rightRay] 0) (𝓝[lowerHalf] 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · simpa only [φ_zero] using φ_analytic.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s:=rightRay))
  have h0 : dslope φ 0 0∈lowerHalf := by rw [dslope_same];exact φ_negative
  have h := (analyticAt_scalar_dslope φ_analytic).continuousAt.tendsto.eventually
    (lower_open.mem_nhds h0)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds h] with z hz hu
  change (φ z).im<0
  rw [scalar_dslope_decomposition φ z,φ_zero,zero_add,Complex.mul_im,hz.2,zero_mul,add_zero]
  exact mul_neg_of_pos_of_neg hz.1 hu

end
end LinIsing.ISO.Sharp.Five

