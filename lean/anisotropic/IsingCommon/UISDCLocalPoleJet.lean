import IsingCommon.UISDCLocalSelectedKernel
import IsingCommon.UISDCLocalIntegratedCoefficient

/-! On a positive Cauchy circle inside the actual nearest pole, the
coefficient of the principal part is negative. Cauchy's larger c/n
circle bounds the analytic remainder at the optimal n^j scale. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators Interval

def scalarJet (f : ℂ→ℂ) (j : ℕ) := iteratedDeriv j f 0/(j.factorial:ℂ)

theorem bounded_disk_coefficient {f : ℂ→ℂ} {r M : ℝ} (hr : 0<r) (ha : AnalyticOnNhd ℂ f (closedBall 0 r))
    (hb : ∀ z∈closedBall 0 r,‖f z‖≤M) (j : ℕ) : ‖scalarJet f j‖≤r⁻¹^j*M := by
  have hcl : DiffContOnCl ℂ f (ball 0 r) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hr.ne']
    exact ha.differentiableOn
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (f:=f) (c:=0) j hr (C:=M)
    hcl
    (fun z hz=>hb z (sphere_subset_closedBall hz))
  have hpos : (0:ℝ)<j.factorial := by exact_mod_cast j.factorial_pos
  rw [scalarJet,norm_div,Complex.norm_natCast]
  apply (div_le_div_of_nonneg_right h hpos.le).trans_eq
  rw [inv_pow];field_simp

theorem moving_pole_taylor_bound {G H : ℂ→ℂ} {T : ℂ} {r M : ℝ} (hr : 0<r) (hT : T≠0)
    (hs : kernelSplitAt G H T r M) (j : ℕ) :
    let P := (-(2*H T/deriv G T))/T^(j+1)
    ‖scalarJet (cothWeight G H) j-P‖≤r⁻¹^j*M ∧
      ∀ δ>0,δ<‖T‖ → ((2*(Real.pi:ℂ)*I)⁻¹)*(∮ z in C(0,δ),(1/z^(j+1))*((2*H T/deriv G T)/(z-T)))=P := by
  obtain ⟨V,hV,hM,he⟩ := hs
  let R := 2*H T/deriv G T
  let p := fun z : ℂ=>R/(z-T)
  have hp : AnalyticAt ℂ p 0 := analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hT.symm)
  have h₀ := mem_closedBall_self (x:=(0:ℂ)) hr.le
  have hg : cothWeight G H=ᶠ[𝓝 0] fun z=>p z+V z := by
    filter_upwards [closedBall_mem_nhds (0:ℂ) hr,eventually_ne_nhds hT.symm] with z hz hne
    exact he z hz hne
  have H₀ : scalarJet (cothWeight G H) j= -R/T^(j+1)+scalarJet V j := by
    rw [scalarJet,hg.iteratedDeriv_eq j,iteratedDeriv_fun_add hp.contDiffAt (hV 0 h₀).contDiffAt,add_div]
    rw [show iteratedDeriv j p 0/(j.factorial:ℂ)= -R/T^(j+1) from pole_taylor_coefficient R hT j]
    rfl
  refine ⟨?_,fun _ h₁ h₂=>oriented_pole_coefficient R h₁ h₂ j⟩
  change ‖scalarJet (cothWeight G H) j-(-R/T^(j+1))‖≤_
  rw [H₀]
  simpa only [add_sub_cancel_left] using bounded_disk_coefficient hr hV hM j

end
end LinIsing.UISDC.Negative
