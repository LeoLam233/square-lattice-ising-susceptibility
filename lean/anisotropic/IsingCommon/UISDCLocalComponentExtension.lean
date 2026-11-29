import IsingCommon.UISDCLocalPhysicalJetSum
import IsingCommon.UISDCLocalPoleJet
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.Convex

/-! A componentwise continuation at the zero of the physical edge
coordinate contains the inward ray as an actual germ. The same analytic
function controls every normalized boundary derivative. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open scoped Topology

theorem regular_side_extension {h f : ℂ→ℂ} (ha : AnalyticAt ℂ h 0)
    (hzero : h 0=0) (hreg : deriv h 0≠0) {r : ℝ} (hr : 0<r)
    (ext : ExtendsOnComponent f {z | ‖z‖<r ∧ 0<(h z).im} 0) :
    ∃ g : ℂ→ℂ, AnalyticAt ℂ g 0 ∧
      ∀ᶠ z in 𝓝 (0:ℂ),0<(h z).im → g=ᶠ[𝓝 z] f := by
  obtain ⟨U,hU,h0,g,hg,z₀,hz₀,hcl,heq⟩ := ext
  let D := {z : ℂ | ‖z‖<r ∧ 0<(h z).im}
  let H := ha.hasStrictDerivAt
  let φ := H.localInverse _ _ _ hreg
  have hφ : AnalyticAt ℂ φ 0 := hzero ▸ ha.analyticAt_localInverse hreg
  have hleft : ∀ᶠ z in 𝓝 (0:ℂ),φ (h z)=z := H.eventually_left_inverse hreg
  have hright : ∀ᶠ z in 𝓝 (0:ℂ),h (φ z)=z := hzero ▸ H.eventually_right_inverse hreg
  have hφ₀ : φ 0=0 := by simpa only [hzero] using hleft.self_of_nhds
  have φnear : Tendsto φ (𝓝 (0:ℂ)) (𝓝 0) := by simpa only [hφ₀] using hφ.continuousAt.tendsto
  have φU := φnear.eventually (hU.mem_nhds h0)
  have φr := φnear.eventually (ball_mem_nhds (0:ℂ) hr)
  obtain ⟨e,he,hball⟩ := Metric.mem_nhds_iff.mp (hφ.eventually_analyticAt.and (hright.and (φU.and φr)))
  let S := ball (0:ℂ) e ∩ {z : ℂ | 0<z.im}
  let V := φ '' S
  have hpre : IsPreconnected S := ((convex_ball (0:ℂ) e).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hV : IsPreconnected V := hpre.image φ (fun z hz=>(hball hz.1).1.continuousAt.continuousWithinAt)
  have hVU : V⊆D∩U := by
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨_,hR,hU',hr'⟩ := hball hw.1
    exact ⟨⟨mem_ball_zero_iff.mp hr',by rw [hR];exact hw.2⟩,hU'⟩
  have hnear : Tendsto h (𝓝 (0:ℂ)) (𝓝 0) := by simpa only [hzero] using ha.continuousAt.tendsto
  obtain ⟨d,hd,hsmall⟩ := Metric.mem_nhds_iff.mp ((hnear.eventually (ball_mem_nhds _ he)).and (hleft.and ha.eventually_analyticAt))
  have hVsmall (z : ℂ) (hz : z∈ball 0 d) (hh : 0<(h z).im) : z∈V :=
    ⟨h z,⟨(hsmall hz).1,hh⟩,(hsmall hz).2.1⟩
  obtain ⟨x,hx,hCx⟩ := (mem_closure_iff_nhds.mp hcl) _ (ball_mem_nhds _ hd)
  have hxD : x∈D∩U := connectedComponentIn_subset (D∩U) z₀ hCx
  have hVC := hV.subset_connectedComponentIn (hVsmall x hx hxD.1.2) hVU
  rw [←connectedComponentIn_eq hCx] at hVC
  refine ⟨g,hg.analyticAt (hU.mem_nhds h0),?_⟩
  filter_upwards [ball_mem_nhds (0:ℂ) hd] with z hz hhz
  have hhz' : ∀ᶠ w in 𝓝 z,0<(h w).im :=
    (Complex.continuous_im.continuousAt.comp (hsmall hz).2.2.continuousAt).eventually (lt_mem_nhds hhz)
  filter_upwards [isOpen_ball.mem_nhds hz,hhz'] with w hw hhw
  exact heq (hVC (hVsmall w hw hhw))

theorem physical_component_jet_bound {s : ℕ} {F : Family s} (hF : Admissible F)
    {η : Fin s→ℂ} (hη : η∈parameterSet F) {r : ℝ} (hr : 0<r)
    (ext : ExtendsOnComponent (full F η) (inwardDomain F η r) 0) :
    ∃ R>0,∃ M>0,∀ j : ℕ, ‖boundaryJet F η j‖≤R⁻¹^j*M := by
  let B := fun t : ℂ=>F.chart t η
  let h := fun t : ℂ=>B t*t
  have haB := admissible_chart_analytic hF hη
  have hh : AnalyticAt ℂ h 0 := haB.mul analyticAt_id
  have hzero : h 0=0 := mul_zero _
  have hreg : deriv h 0≠0 := by
    have H := haB.differentiableAt.hasDerivAt.fun_mul (hasDerivAt_id' (0:ℂ))
    have hder : deriv h 0=B 0 := by simpa only [h,B,mul_zero,mul_one,zero_add] using H.deriv
    rw [hder];exact Complex.slitPlane_ne_zero (admissible_chart_slit hF hη)
  obtain ⟨g,hg,hside⟩ := regular_side_extension hh hzero hreg hr ext
  let ray := fun e : ℝ=>-(e:ℂ)
  have hray : Tendsto ray (𝓝[>] (0:ℝ)) (𝓝 (0:ℂ)) := by
    have H := (Complex.continuous_ofReal.neg.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    change Tendsto ray (𝓝[>] (0:ℝ)) (𝓝 (-((0:ℝ):ℂ))) at H
    simpa only [Complex.ofReal_zero,neg_zero] using H
  obtain ⟨_,_,_,_,_,_,_,_,_,b,hb,hmargin⟩ := hF
  have hB₀ : (B 0).im<0 := (hmargin η hη).trans_lt (neg_lt_zero.mpr hb)
  have hBneg := ((Complex.continuous_im.continuousAt.comp haB.continuousAt).eventually (gt_mem_nhds hB₀))
  have hagree : ∀ᶠ e in 𝓝[>] (0:ℝ),g=ᶠ[𝓝 (ray e)] full F η := by
    filter_upwards [hray.eventually hside,hray.eventually hBneg,self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with e he hB hepos
    apply he
    change 0<(B (ray e)*(-(e:ℂ))).im
    rw [Complex.mul_im,Complex.neg_im,Complex.neg_re,Complex.ofReal_im,Complex.ofReal_re,neg_zero,mul_zero,zero_add]
    exact mul_pos_of_neg_of_neg hB (neg_lt_zero.mpr hepos)
  have hjet (j : ℕ) : boundaryJet F η j=scalarJet g j := by
    have hcont : ContinuousAt (iteratedDeriv j g) 0 := by
      simpa only [iteratedDeriv_eq_iterate] using (hg.iterated_deriv j).continuousAt
    have hlim := (hcont.tendsto.comp hray).div_const (j.factorial:ℂ)
    have hfull : Tendsto (jetAtRadius F η j) (𝓝[>] (0:ℝ)) (𝓝 (scalarJet g j)) := hlim.congr' (by
      filter_upwards [hagree] with e he
      exact congrArg (fun z : ℂ=>z/(j.factorial:ℂ)) (he.iteratedDeriv_eq j))
    exact hfull.limUnder_eq
  let M := ‖g 0‖+1
  have hM : 0<M := by dsimp only [M];positivity
  have hbnd := hg.continuousAt.norm.eventually (gt_mem_nhds (show ‖g 0‖<M by dsimp only [M];linarith))
  obtain ⟨a,ha,hball⟩ := Metric.mem_nhds_iff.mp (hg.eventually_analyticAt.and hbnd)
  let R := a/2
  have hR : 0<R := half_pos ha
  have hsub : closedBall (0:ℂ) R⊆ball 0 a := closedBall_subset_ball (half_lt_self ha)
  refine ⟨R,hR,M,hM,?_⟩
  intro j
  rw [hjet]
  exact bounded_disk_coefficient hR (fun _ hz=>(hball (hsub hz)).1)
    (fun _ hz=>(hball (hsub hz)).2.le) j

end
end LinIsing.UISDC.Negative
