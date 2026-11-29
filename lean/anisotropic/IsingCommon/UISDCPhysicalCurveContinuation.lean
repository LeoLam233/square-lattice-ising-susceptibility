import IsingCommon.UISDCFullEdgeResonance
import IsingCommon.UISDCPhysicalOrientedFamily
import IsingCommon.UISDCPhysicalParitySums
import IsingCommon.UISDCFlatPhysicalSide

/-! Pull an arbitrary accumulating-component continuation through the
actual inverse edge coordinate. Its intersection with a small upper
half disk is connected, and the physical multiplier is a unit. -/
namespace LinIsing.UISDC.PhysicalBoundary
noncomputable section
open Set Filter Metric Complex Negative Negative.Transport Targets Noncollinear
open scoped Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

theorem pullback_upper_extension {t₀ : ℂ} {b : ℝ} {D : Set ℂ} {h U f g : ℂ→ℂ}
    (hh : AnalyticAt ℂ h t₀) (hb : h t₀=(b:ℂ)) (hd : deriv h t₀≠0)
    (hU : AnalyticAt ℂ U t₀) (hU₀ : U t₀≠0)
    (hside : ∀ᶠ t in 𝓝 t₀,t∈D ↔ 0<(h t).im)
    (hobs : ∀ᶠ t in 𝓝 t₀,t∈D → f t=U t*g (h t))
    (ext : Extends D f t₀) : Collar.upperLocalHolomorphic g b := by
  obtain ⟨V,hV,htV,Q,hQ,v,_,hcl,hmatch⟩:=ext
  let H:=hh.hasStrictDerivAt
  let φ:=H.localInverse _ _ _ hd
  have hφ : AnalyticAt ℂ φ (b:ℂ):=hb ▸ hh.analyticAt_localInverse hd
  have hl : ∀ᶠ t in 𝓝 t₀,φ (h t)=t:=H.eventually_left_inverse hd
  have hr : ∀ᶠ w in 𝓝 (b:ℂ),h (φ w)=w:=hb ▸ H.eventually_right_inverse hd
  have hφ₀ : φ b=t₀:=by simpa only [hb] using hl.self_of_nhds
  have ht : Tendsto φ (𝓝 (b:ℂ)) (𝓝 t₀):=hφ₀ ▸ hφ.continuousAt.tendsto
  have hrep : AnalyticAt ℂ (fun w=>Q (φ w)/U (φ w)) (b:ℂ) :=
    ((hQ.analyticAt (hV.mem_nhds htV)).comp_of_eq hφ hφ₀).div (hU.comp_of_eq hφ hφ₀) (hφ₀ ▸ hU₀)
  have htV' : ∀ᶠ t in 𝓝 t₀,t∈V:=hV.mem_nhds htV
  obtain ⟨r,hr₀,E⟩:=Metric.mem_nhds_iff.mp (hrep.eventually_analyticAt.and
    (hφ.eventually_analyticAt.and (hr.and (ht.eventually (htV'.and (hside.and (hobs.and (hU.continuousAt.eventually_ne hU₀))))))))
  let W:=ball (b:ℂ) r ∩ {w : ℂ | 0<w.im}
  let T:=φ '' W
  have hW : IsPreconnected W:=((convex_ball (b:ℂ) r).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hT : IsPreconnected T:=hW.image φ (fun z hz=>(E hz.1).2.1.continuousAt.continuousWithinAt)
  have hTV : T⊆D∩V := by
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨_,_,hR,hV',hs,_,_⟩:=E hw.1
    exact ⟨hs.mpr (hR.symm ▸ hw.2),hV'⟩
  have hhn : Tendsto h (𝓝 t₀) (𝓝 (b:ℂ)):=hb ▸ hh.continuousAt.tendsto
  have hloc : ∀ᶠ t in 𝓝 t₀,t∈D → t∈T := by
    filter_upwards [hhn.eventually (ball_mem_nhds _ hr₀),hl,hside] with t hw he hs htD
    exact ⟨h t,⟨hw,hs.mp htD⟩,he⟩
  obtain ⟨x,hx,hc⟩:=mem_closure_iff_nhds.mp hcl {t | t∈D → t∈T} hloc
  have hc' := connectedComponentIn_subset (D∩V) v hc
  have hsubset:=hT.subset_connectedComponentIn (hx hc'.1) hTV
  rw [←connectedComponentIn_eq hc] at hsubset
  refine ⟨ball (b:ℂ) r,isOpen_ball,mem_ball_self hr₀,_,fun z hz=>(E hz).1.differentiableAt.differentiableWithinAt,?_⟩
  intro w hw
  obtain ⟨_,_,hR,_,hs,ho,hn⟩:=E hw.1
  have hD:=hs.mpr (hR.symm ▸ hw.2)
  have hq:=hmatch (hsubset (mem_image_of_mem φ hw))
  change Q (φ w)/U (φ w)=g w
  rw [hq,ho hD,hR]
  field_simp

theorem physical_low_unit {K : Coupling} (hK : K∈frontier domainL) (hp : p K^2≠1) :
    AnalyticAt ℂ (globalPrefix .low) K ∧ globalPrefix .low K≠0 := by
  have hpcont : Continuous p:=continuous_iff_continuousAt.mpr fun z=>(Branches.product_analytic z).continuousAt
  have hclosed : IsClosed {q : Coupling | 1≤‖p q‖}:=isClosed_le continuous_const hpcont.norm
  have hn : 1≤‖p K‖:=closure_minimal (fun q hq=>(physical_moduli.2 q hq).le) hclosed (frontier_subset_closure hK)
  have h₀ : p K≠0:=norm_pos_iff.mp (zero_lt_one.trans_le hn)
  let v:=((p K)^2)⁻¹
  have hnr : ‖v‖≤1:=by rw [show v=(p K^2)⁻¹ from rfl,norm_inv,norm_pow];exact inv_le_one_of_one_le₀ (one_le_pow₀ hn)
  have hv : v≠1:=fun hv=>hp (inv_eq_one.mp hv)
  have hsl : 1-v∈Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_cases hi : (1-v).im=0
    · left
      have hre : 0≤(1-v).re:=by rw [sub_re,one_re,sub_nonneg];exact (re_le_norm _).trans hnr
      apply lt_of_le_of_ne hre
      intro he
      exact hv (sub_eq_zero.mp (Complex.ext (by simpa using he.symm) (by simpa using hi) : 1-v=0)).symm
    · exact Or.inr hi
  have ha := (analyticAt_const.sub (((Branches.product_analytic K).pow 2).inv (pow_ne_zero 2 h₀))).cpow (analyticAt_const (v:=(1/4:ℂ))) hsl
  exact ⟨ha,Complex.cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero hsl))⟩

theorem angular_factor_unit {phase : Phase} {K : Coupling} (hK : K∈frontier (phaseDomain phase))
    (hS : S K≠0) (hp : p K^2≠1) (hB : (Frontier.ratioB K).im≠0) (sheet : ℤ) :
    AnalyticAt ℂ (angularFactor phase sheet) K ∧ angularFactor phase sheet K≠0 := by
  cases phase with
  | high =>
    obtain ⟨h₁,h₂,_⟩:=physical_high_unit hK hS hp (Complex.mem_slitPlane_iff.mpr (Or.inr hB)) sheet
    exact ⟨h₁,h₂⟩
  | low => exact physical_low_unit hK hp

end
end LinIsing.UISDC.PhysicalBoundary
