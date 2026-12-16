import IsingCommon.ExactRadial

/-! Reflection in the conventional Nickel pair, four equal contributions,
and the signs of both physical changes of variable. -/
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


theorem nickel_angles :
    let q := 2*π/5
    let ψ := 4*π/5
    Real.sin q^2*Real.cos ψ+Real.sin ψ^2*Real.cos q =
      (Real.cos q+Real.cos ψ)*(1-Real.cos q*Real.cos ψ) ∧
    (Real.cos q+Real.cos ψ)*(1-Real.cos q*Real.cos ψ) = -5/8 := by
  dsimp only
  constructor
  · rw [Real.sin_sq,Real.sin_sq]
    ring
  rw [show 2*π/5=π-b by unfold b;ring,show 4*π/5=π-a by unfold a;ring,
    Real.cos_pi_sub,Real.cos_pi_sub,neg_mul_neg,mul_comm (Real.cos b),angle_product]
  linarith [angle_sum]

theorem polar_point {θ : ℝ} (h : 2*Real.cos θ= -1/2) (h0 : 0<θ) (hπ : θ<π) :
    Real.sin θ=Real.sqrt 15/4 ∧ sStar=Complex.exp (-(θ:ℂ)*I) := by
  have hs : Real.sin θ=Real.sqrt 15/4 := by
    have e := Real.sin_sq_add_cos_sq θ
    rw [show Real.cos θ= -1/4 by linarith] at e
    nlinarith [Real.sin_pos_of_pos_of_lt_pi h0 hπ,Real.sqrt_nonneg 15,
      Real.sq_sqrt (show (0:ℝ)≤15 by norm_num)]
  refine ⟨hs,?_⟩
  rw [←ofReal_neg]
  apply Complex.ext
  · rw [star_re,exp_ofReal_mul_I_re,Real.cos_neg];linarith
  · rw [star_im,exp_ofReal_mul_I_im,Real.sin_neg,hs];ring

theorem nickel_four {θ : ℝ} (h : 2*Real.cos θ= -1/2) (h0 : 0<θ) (hπ : θ<π) :
    radialCoeff/4 =
    (5*I*(Real.sin θ:ℂ))^11 * (P 5:ℂ) /
      ((Real.sqrt 5:ℂ)*(π:ℂ)^2*(Real.Gamma 12:ℂ)*(5/8:ℂ)^12) := by
  rw [←radial_each,(polar_point h h0 hπ).1,radialCoeff]
  push_cast
  ring

theorem taylor_one {f : ℂ → ℂ} (ha : AnalyticAt ℂ f 0) :
    (fun t : ℝ=> f t-f 0-deriv f 0*(t:ℂ)) =O[𝓝[>] 0] (fun t=>t^2) := by
  let q:=dslope f 0
  let r:=dslope q 0
  have ht := (analyticAt_scalar_dslope (analyticAt_scalar_dslope ha)).continuousAt.tendsto.comp
    (right_tendsto.mono_right nhdsWithin_le_nhds)
  obtain ⟨C,hC⟩ := isBigO_iff.mp (ht.isBigO_one ℝ)
  apply IsBigO.of_bound C
  filter_upwards [hC] with t h
  have e : f t-f 0-deriv f 0*(t:ℂ)= r t*(t:ℂ)^2 := by
    rw [scalar_dslope_decomposition f t,scalar_dslope_decomposition (dslope f 0) t,dslope_same]
    dsimp [r,q]
    ring
  rw [e,norm_mul,norm_pow,norm_real,←norm_pow]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simpa only [norm_one,mul_one] using! h

theorem ξ_change : ξ 0=0 ∧ AnalyticAt ℂ ξ 0 ∧ deriv ξ 0= -I*(Real.sqrt 15:ℂ) := by
  have e : ξ=fun z=>1-(1+2*φ z)⁻¹ := by
    funext z
    rw [ξ,φ,show 1+2*(-energy (sRadial z)-1/2) = -(2*energy (sRadial z)) by ring,inv_neg]
    ring
  rw [e]
  have hn : 1+2*φ 0≠0 := by rw [φ_zero];norm_num
  refine ⟨by norm_num [φ_zero],
    analyticAt_const.sub ((analyticAt_const.add (analyticAt_const.mul φ_analytic)).inv hn),?_⟩
  have he := ((((φ_analytic.differentiableAt.hasDerivAt.const_mul 2).const_add 1).inv hn).const_sub 1).deriv
  rw [φ_zero,φ_deriv] at he
  apply he.trans
  ring

theorem radial_changes {θ : ℝ} (h : 2*Real.cos θ= -1/2) (h0 : 0<θ) (hπ : θ<π) :
    ((fun t : ℝ=>energy (sRadial t)+1/2-2*I*(Real.sin θ:ℂ)*(t:ℂ))
      =O[𝓝[>] 0] (fun t=>t^2)) ∧
    ((fun t : ℝ=>ξ t+4*I*(Real.sin θ:ℂ)*(t:ℂ))
      =O[𝓝[>] 0] (fun t=>t^2)) := by
  rw [(polar_point h h0 hπ).1]
  constructor
  · apply (taylor_one φ_analytic).neg_left.congr'
    · filter_upwards with t
      rw [φ_zero,φ_deriv,φ];push_cast;ring
    · rfl
  · apply (taylor_one ξ_change.2.1).congr'
    · filter_upwards with t
      rw [ξ_change.1,ξ_change.2.2];push_cast;ring
    · rfl

end
end LinIsing.ISO.Sharp.Five

