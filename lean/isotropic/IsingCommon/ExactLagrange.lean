import IsingCommon.ExactEuler

/-! The Taylor coefficient identity in Appendix B, specialized at the end
to the actual analytic high-temperature susceptibility. -/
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

variable {Y : ℂ→ℂ}

theorem s_derivative : HasDerivAt toS 2 0 := by
  have h:=((hasDerivAt_id' (0:ℂ)).const_mul 2).div
    (((hasDerivAt_id' (0:ℂ)).pow 2).const_sub 1) (by norm_num)
  convert! h using 1
  norm_num

theorem R_step (Y : ℂ→ℂ) (n : ℕ) :
    R (n+1) (Y ∘ toS) =ᶠ[𝓝 0] fun z=>R (n+1) (fun _=>Y 0) z +
      2*(z*R n (dslope Y 0 ∘ toS) z) := by
  filter_upwards [(v_an 0).continuousAt.tendsto.eventually
    (eventually_ne_nhds (show V 0≠0 by simp [V]))] with z hz
  unfold R
  simp only [Function.comp_apply]
  rw [scalar_dslope_decomposition Y (toS z),pow_succ]
  change (Y 0+2*z/V z*dslope Y 0 (toS z)) * _ * _=_
  field_simp
  ring

theorem slope_jet (h : AnalyticAt ℂ Y 0) (n : ℕ) :
    iteratedDeriv (n+1) Y 0=((n+1:ℕ):ℂ)*iteratedDeriv n (dslope Y 0) 0 := by
  have he : Y=ᶠ[𝓝 0] fun z=>Y 0+z*dslope Y 0 z := Eventually.of_forall (scalar_dslope_decomposition Y)
  rw [he.iteratedDeriv_eq _,iteratedDeriv_const_add (Nat.succ_pos _),prod_z
    (analyticAt_scalar_dslope h)]

theorem lagrange_R (n : ℕ) (h : AnalyticAt ℂ Y 0) :
    iteratedDeriv (n+1) (R n (Y ∘ toS)) 0=2^(n+1)*iteratedDeriv (n+1) Y 0 := by
  induction n generalizing Y with
  | zero =>
    rw [←weight_jet (h.comp_of_eq s_an toS_zero)]
    have he := (h.differentiableAt.hasDerivAt.comp_of_eq 0 s_derivative toS_zero.symm).deriv
    simp only [iteratedDeriv_zero,weighted,he,V,iteratedDeriv_succ,zero_pow (by decide : 2≠0)]
    norm_num
    ring
  | succ n ih =>
    have hd := analyticAt_scalar_dslope h
    have hr := R_an (hd.comp_of_eq s_an toS_zero) n
    have hc := R_an (analyticAt_const (v:=Y 0)) (n+1)
    rw [(R_step Y n).iteratedDeriv_eq _,
      iteratedDeriv_fun_add (f:=R (n+1) (fun _=>Y 0))
        (g:=fun z=>2*(z*R n (dslope Y 0 ∘ toS) z)) hc.contDiffAt
        (analyticAt_const.mul (analyticAt_id.mul hr)).contDiffAt,constant_R,
      iteratedDeriv_const_mul_field,prod_z hr,ih hd,slope_jet h,pow_succ _ (n+1)]
    ring

def coeff (F : ℂ→ℂ) (m : ℕ) := iteratedDeriv m F 0/(m.factorial:ℂ)

theorem finite_reversion (h : AnalyticAt ℂ Y 0) (hm : 1≤m) :
    coeff Y m=1/((m:ℂ)*2^m)*coeff
      (fun v=>deriv (Y ∘ toS) v*(1-v^2)^m) (m-1) := by
  obtain _|n := m
  · omega
  rw [coeff,coeff,Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul]
  change _=1/(_*_) * (iteratedDeriv n (weighted n (Y ∘ toS)) 0 / _)
  rw [weight_jet (h.comp_of_eq s_an toS_zero),lagrange_R n h]
  field_simp

theorem lagrange (hm : 1≤m) :
    coeff (reduced .high) m=1/((m:ℂ)*2^m)*coeff
      (fun v=>deriv (fun w=>reduced .high (2*w/(1-w^2))) v*(1-v^2)^m) (m-1) :=
  finite_reversion (physical_domains.1 .high 0 (by simp [complexDomain])) hm

end
end LinIsing.ISO.Sharp.Five

