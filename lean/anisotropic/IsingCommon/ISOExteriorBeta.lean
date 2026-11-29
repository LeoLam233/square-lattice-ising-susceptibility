import IsingCommon.ISOTemperatureUnits
import Mathlib.Analysis.Calculus.MeanValue

/-! Every logarithm on the physical exterior square-root sheet extends
as a nonvanishing analytic germ at each nonaxis boundary point. In the
reciprocal coordinate the small exterior cap is the intersection of
two convex open disks, so the logarithm difference is one constant. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric
open scoped Topology

theorem exterior_beta_unit_germ {J : ℝ} (hJ : 0<J) {s : ℂ} (hs : offUnitAxes s)
    {U : Set ℂ} (hU : IsOpen U) (hsU : s∈U) {β : ℂ → ℂ}
    (hβ : exteriorBetaBranch J (U∩complexDomain .low) β) :
    ∃ b : ℂ → ℂ,AnalyticAt ℂ b s ∧ b s≠0 ∧ b=ᶠ[𝓝[complexDomain .low] s] β := by
  let d : ℂ := 2*(J:ℂ)
  have hd : d≠0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hJ.ne')
  let w₀ := s⁻¹
  have hw₀ : w₀≠0 := inv_ne_zero (off_axes_ne_zero hs)
  have hw : w₀⁻¹=s := inv_inv _
  obtain ⟨hL,hL₀,hL₁,hLs⟩ := (physical_beta_exponentials hs).2
  let G := fun z => Complex.log (lowExponential z)
  have hG : AnalyticAt ℂ G s := hL.clog hLs
  have hinv : Tendsto (fun w : ℂ => w⁻¹) (𝓝 w₀) (𝓝 s) := hw ▸ (continuousAt_inv₀ hw₀).tendsto
  have hgood : ∀ᶠ w : ℂ in 𝓝 w₀,w≠0 ∧ w⁻¹∈U ∧ AnalyticAt ℂ G w⁻¹ ∧ lowExponential w⁻¹≠0 := by
    filter_upwards [eventually_ne_nhds hw₀,hinv.eventually (hU.mem_nhds hsU),hinv.eventually hG.eventually_analyticAt,
      hinv.eventually (hL.continuousAt.eventually_ne hL₀)] with w h0 hu ha hb
    exact ⟨h0,hu,ha,hb⟩
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hgood
  let V := ball w₀ r ∩ ball (0:ℂ) 1
  have ho : IsOpen V := isOpen_ball.inter isOpen_ball
  have hc : IsPreconnected V := ((convex_ball w₀ r).inter (convex_ball (0:ℂ) 1)).isPreconnected
  let Δ := fun w : ℂ => d*β w⁻¹-G w⁻¹
  have hmem {w : ℂ} (hwV : w∈V) : w⁻¹∈U∩complexDomain .low := by
    obtain ⟨h0,hu,_,_⟩ := hball hwV.1
    have hw' : ‖w‖<1 := by simpa only [mem_ball,dist_zero_right] using hwV.2
    exact ⟨hu,show 1<‖w⁻¹‖ by rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr h0)).mpr hw'⟩
  have hA (w : ℂ) (hwV : w∈V) : AnalyticAt ℂ Δ w := by
    obtain ⟨h0,_,hg,_⟩ := hball hwV.1
    have hi : AnalyticAt ℂ (fun w : ℂ => w⁻¹) w := analyticAt_id.inv h0
    exact (analyticAt_const.mul ((hβ.1 _ (hmem hwV)).comp hi)).sub (hg.comp hi)
  have he (w : ℂ) (hwV : w∈V) : Complex.exp (Δ w)=1 := by
    have h0 := (hball hwV.1).2.2.2
    simp only [Δ,G,Complex.exp_sub,show Complex.exp (d*β w⁻¹)=lowExponential w⁻¹ from hβ.2 _ (hmem hwV),Complex.exp_log h0,div_self h0]
  have hD : EqOn (deriv Δ) (fun _ => (0:ℂ)) V := by
    intro w hwV
    have hh : (fun u => Complex.exp (Δ u))=ᶠ[𝓝 w] (fun _ => (1:ℂ)) :=
      Filter.eventually_of_mem (ho.mem_nhds hwV) (fun u hu => he u hu)
    have hg := ((Complex.hasDerivAt_exp (Δ w)).comp w (hA w hwV).differentiableAt.hasDerivAt).deriv
    have he' := hh.deriv_eq
    change deriv (Complex.exp ∘ Δ) w=_ at he'
    rw [hg,deriv_const] at he'
    exact (mul_eq_zero.mp he').resolve_left (Complex.exp_ne_zero _)
  obtain ⟨C,hC⟩ := ho.exists_is_const_of_deriv_eq_zero hc (fun w hwV => (hA w hwV).differentiableAt.differentiableWithinAt) hD
  have hwcl : w₀∈closure (ball (0:ℂ) 1) := by
    rw [closure_ball _ one_ne_zero,mem_closedBall,dist_zero_right,norm_inv,hs.1,inv_one]
  obtain ⟨w,hwV⟩ := mem_closure_iff.mp hwcl (ball w₀ r) isOpen_ball (mem_ball_self hr)
  have hC₁ : Complex.exp C=1 := by rw [←hC w hwV]; exact he w hwV
  let b := fun z => (G z+C)/d
  refine ⟨b,(hG.add analyticAt_const).div analyticAt_const hd,?_,?_⟩
  · intro h
    have h0 : G s+C=0 := (div_eq_zero_iff.mp h).resolve_right hd
    have he' : Complex.exp (G s+C)=lowExponential s := by rw [Complex.exp_add,hC₁,mul_one,Complex.exp_log hL₀]
    exact hL₁ (by simpa only [h0,Complex.exp_zero] using he'.symm)
  · have hsinv : Tendsto (fun z : ℂ => z⁻¹) (𝓝 s) (𝓝 w₀) := (continuousAt_inv₀ (off_axes_ne_zero hs)).tendsto
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hsinv.eventually (ball_mem_nhds _ hr)),self_mem_nhdsWithin
      (s:=complexDomain .low)] with z hz hlow
    have hv : z⁻¹∈V := ⟨hz,by rw [mem_ball,dist_zero_right,norm_inv]; exact inv_lt_one_of_one_lt₀ (show 1<‖z‖ from hlow)⟩
    have h := hC z⁻¹ hv
    change d*β (z⁻¹)⁻¹-G (z⁻¹)⁻¹=C at h
    rw [inv_inv] at h
    change (G z+C)/d=β z
    apply (div_eq_iff hd).mpr; linear_combination -h

end
end LinIsing.ISO
