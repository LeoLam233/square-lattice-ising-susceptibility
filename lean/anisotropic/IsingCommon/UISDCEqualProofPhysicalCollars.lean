import IsingCommon.UISDCEqualProofCollarCoordinates
import IsingCommon.UISDCEqualHolomorphicSeries
import IsingCommon.ISOObservableJets

/-! UISDC 1630–1657 and 2701–2738. Invert the true diagonal dispersion
on the right half of the physical s circle, then lift the very same
energy half disk into the central physical sinh strip. -/
namespace LinIsing.UISDC.Radial.Chart
noncomputable section
open Set Filter Complex Metric ISO EqualRatio Targets
open scoped Topology BigOperators
set_option maxHeartbeats 1000000

theorem central_physical_point (high : Bool) {x : ℝ} (hx : 0<x) (hx' : x<2) :
    ∃ s : ℂ,offUnitAxes s ∧ energy s=(x:ℂ) ∧ 0<s.re ∧
      (if high then s.im<0 else 0<s.im) := by
  let θ:=Real.arccos (x/2)
  have h₀ : 0<θ:=Real.arccos_pos.mpr (by linarith)
  have hπ : θ<Real.pi:=Real.arccos_lt_pi.mpr (by linarith)
  have hsin:=Real.sin_pos_of_pos_of_lt_pi h₀ hπ
  have hcos : Real.cos θ=x/2:=Real.cos_arccos (by linarith) (by linarith)
  let a:=if high then -θ else θ
  let s:=exp ((a:ℂ)*I)
  have hs : ‖s‖=1:=norm_exp_ofReal_mul_I _
  have hre : s.re=x/2 := by
    change (exp ((a:ℂ)*I)).re=_
    rw [exp_ofReal_mul_I_re]
    cases high <;> simp [a,hcos]
  have he : energy s=(x:ℂ) := by
    rw [energy_on_unit hs,hre];push_cast;ring
  refine ⟨s,inverse_off_axes_from_energy hx hx' hs he,he,by linarith,?_⟩
  have him : s.im=Real.sin a:=exp_ofReal_mul_I_im _
  cases high <;> simp [him,a,hsin]

theorem physical_energy_coordinate (high : Bool) {x : ℝ} (hx : 0<x) (hx' : x<2) :
    ∃ ψ : ℂ→ℂ,AnalyticAt ℂ ψ 0 ∧ offUnitAxes (ψ 0) ∧ 0<(ψ 0).re ∧
      (∀ᶠ z in 𝓝 (0:ℂ),energy (ψ z)=(x:ℂ)+z) ∧
      ∀ᶠ z in 𝓝 (0:ℂ),ψ z∈complexDomain (physicalPhase high) ↔ 0<z.im := by
  obtain ⟨s,hs,he,hr,hi⟩:=central_physical_point high hx hx'
  obtain ⟨φ,hφ,h₀,hinv,_⟩:=inverse_energy_chart hs
  rw [he] at hφ h₀ hinv
  let U:=fun z : ℂ => (x:ℂ)+z
  have hU : AnalyticAt ℂ U 0:=analyticAt_const.add analyticAt_id
  have hU₀ : U 0=(x:ℂ):=add_zero _
  let ψ:=φ ∘ U
  have hψ : AnalyticAt ℂ ψ 0:=hφ.comp_of_eq hU hU₀
  have hψ₀ : ψ 0=s:=by change φ (U 0)=s;rw [hU₀,h₀]
  have H:= (show Tendsto U (𝓝 0) (𝓝 (x:ℂ)) from hU₀ ▸ hU.continuousAt.tendsto).eventually hinv
  refine ⟨ψ,hψ,hψ₀.symm ▸ hs,hψ₀.symm ▸ hr,H,?_⟩
  have hI : ContinuousAt (fun z => (ψ z).im) 0:=continuous_im.continuousAt.comp hψ.continuousAt
  cases h : high with
  | true =>
    have hneg : (ψ 0).im<0:=by simpa [hψ₀,h] using hi
    filter_upwards [H,hI (Iio_mem_nhds hneg)] with z hz hζ
    change (ψ z).im<0 at hζ
    have hh:= (energy_im_sign (s:=ψ z) hζ.ne).1.symm
    rw [show energy (ψ z)=(x:ℂ)+z from hz] at hh
    simpa only [physicalPhase,ite_true,complexDomain,mem_ofPred_eq,add_im,ofReal_im,zero_add,
      mul_neg_iff,hζ,hζ.not_gt,and_true,and_false,or_false] using hh
  | false =>
    have hpos : 0<(ψ 0).im:=by simpa [hψ₀,h] using hi
    filter_upwards [H,hI (Ioi_mem_nhds hpos)] with z hz hζ
    change 0<(ψ z).im at hζ
    have hh:= (energy_im_sign (s:=ψ z) hζ.ne').2.symm
    rw [show energy (ψ z)=(x:ℂ)+z from hz] at hh
    simpa only [physicalPhase,Bool.false_eq_true,ite_false,complexDomain,mem_ofPred_eq,add_im,ofReal_im,
      zero_add,mul_pos_iff,hζ,hζ.not_gt,and_true,and_false,or_false] using hh

theorem lift_central_sinh {s : ℂ} (hs : offUnitAxes s) (hr : 0<s.re) :
    ∃ t : ℂ,Complex.sinh t=s ∧ 0<t.re ∧ |t.im|<Real.pi/2 ∧
      ∃ φ : ℂ→ℂ,AnalyticAt ℂ φ s ∧ φ s=t ∧ ∀ᶠ u in 𝓝 s,Complex.sinh (φ u)=u := by
  let v:=highExponential s
  have he : v^2-2*s*v-1=0:=high_exp_equation s
  have hn : v≠0:=(physical_beta_exponentials hs).1.2.1
  have hv : v-v⁻¹=2*s:=by field_simp [hn];linear_combination he
  have ht : v.re-v.re/(Complex.normSq v)=2*s.re := by
    simpa [Complex.sub_re,Complex.inv_re,Complex.mul_re] using congrArg Complex.re hv
  obtain ⟨w,hw,htr⟩:∃ w : ℂ,0<w.re ∧ w-w⁻¹=2*s := by
    rcases lt_trichotomy 0 v.re with h|h|h
    · exact ⟨v,h,hv⟩
    · rw [←h,zero_div,sub_zero] at ht;linarith
    · refine ⟨-v⁻¹,?_,?_⟩
      · rw [Complex.neg_re,Complex.inv_re]
        exact neg_pos.mpr (div_neg_of_neg_of_pos h (Complex.normSq_pos.mpr hn))
      · simpa [inv_neg,sub_eq_add_neg,add_comm] using hv
  have hw₀ : w≠0:=fun h => hw.ne' (by simp [h])
  let t:=Complex.log w
  have hst : Complex.sinh t=s:=by
    rw [Complex.sinh,show exp t=w from exp_log hw₀,exp_neg,show exp t=w from exp_log hw₀,htr]
    ring
  have harg : |t.im|<Real.pi/2:=by simpa only [t,Complex.log_im] using Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
  have hrw : 0<w.re*(1-(Complex.normSq w)⁻¹):=by
    have hh:=congrArg Complex.re htr
    simp only [Complex.sub_re,Complex.inv_re,Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero] at hh
    rw [show w.re*(1-(Complex.normSq w)⁻¹)=w.re-w.re/Complex.normSq w by ring]
    linarith
  have hc : 0<1-(Complex.normSq w)⁻¹:=pos_of_mul_pos_right hrw hw.le
  have hnw : 1<‖w‖:=by
    have H : 1<Complex.normSq w:=(inv_lt_one₀ (Complex.normSq_pos.mpr hw₀)).mp (by linarith)
    rw [Complex.normSq_eq_norm_sq] at H
    exact (one_lt_sq_iff₀ (norm_nonneg w)).mp H
  have hd : Complex.cosh t≠0:=by
    intro hz
    have hh:=Complex.cosh_sq t
    rw [hz,hst,zero_pow (by decide),eq_comm] at hh
    apply hs.2
    have hh' : s^2= -1:=by linear_combination hh
    calc s^4=(s^2)^2:=by ring
         _=1:=by rw [hh'];norm_num
  have hA : AnalyticAt ℂ Complex.sinh t:=Complex.analyticAt_sinh
  have hd' : deriv Complex.sinh t≠0:=by simpa only [Complex.deriv_sinh] using hd
  let hS:=hA.hasStrictDerivAt
  let φ:=hS.localInverse _ _ _ hd'
  refine ⟨t,hst,by simpa only [t,Complex.log_re] using Real.log_pos hnw,harg,φ,?_,?_,?_⟩
  · rw [←hst];exact hA.analyticAt_localInverse hd'
  · rw [←hst];exact (hS.eventually_left_inverse hd').self_of_nhds
  · rw [←hst];exact hS.eventually_right_inverse hd'

theorem phase_bool (phase : LinIsing.UISDC.Phase) : physicalPhase (decide (phase=.high))=shortPhase phase := by
  cases phase <;> rfl

theorem equal_scalar_open (p : ISO.Phase) : IsOpen (complexDomain p) := by
  cases p
  · exact isOpen_lt continuous_norm continuous_const
  · exact isOpen_lt continuous_const continuous_norm

theorem physical_scalar_local (phase : LinIsing.UISDC.Phase) {s : ℂ}
    (hd : s∈complexDomain (shortPhase phase)) (hs : s≠0) :
    isoReduced phase=ᶠ[𝓝 s] (fun w => prefactor (shortPhase phase) w*fullEnergy (shortPhase phase) .plus (energy w)) := by
  filter_upwards [(equal_scalar_open _).mem_nhds hd,eventually_ne_nhds hs] with w hw hn
  exact (normalized_angular_identity phase hw).trans (by simp [ISO.reduced,hn])

theorem manuscript_equal_s_jets (phase : LinIsing.UISDC.Phase) (r : ℕ) :
    Quantitative.circleArcJets (isoReduced phase) (if phase=.high then disk else exterior) r := by
  let high:=decide (phase=.high)
  let p:=shortPhase phase
  obtain ⟨x,hx,ρ,hρ,hj⟩:=manuscript_regular_energy_disk high false r (a:=1/2) (b:=3/2) (by norm_num) (by norm_num) (by norm_num)
  have hx' : 0<x:=by linarith [hx.1]
  have hx'' : x<2:=by linarith [hx.2]
  obtain ⟨ψ,hψ,hs,_,hInv,hside⟩:=physical_energy_coordinate high hx' hx''
  have hdef : physicalPhase high=p:=phase_bool phase
  rw [hdef] at hj hside
  have hD : (if phase=.high then disk else exterior)=complexDomain p:=by cases phase <;> rfl
  rw [hD]
  apply energy_chart_transport (p:=p) (σ:=.plus) (coord:=energy) (pref:=prefactor p) (ψ:=ψ) hρ hj hψ
    (energy_derivative_nonzero hs).1 (physical_prefactor_unit p hs).1 hInv hside
  filter_upwards [hside,hψ.continuousAt.tendsto.eventually (eventually_ne_nhds (off_axes_ne_zero hs))] with z hz hn
  exact fun hi => physical_scalar_local phase (hz.mpr hi) hn

theorem equal_line_open (phase : LinIsing.UISDC.Phase) : IsOpen (sliceRegion phase 1) := by
  cases phase with
  | high => exact Lines.high_region_open one_pos
  | low =>
    have he : sliceRegion .low 1={t : ℂ | 0<t.re} ∩ {t : ℂ | 1<‖Complex.sinh t‖}:=
      Set.ext fun t => (norm_domains t).2
    rw [he]
    exact (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_const continuous_sinh.norm)

theorem central_sinh_side (phase : LinIsing.UISDC.Phase) {t : ℂ} (hr : 0<t.re) (hi : |t.im|<Real.pi/2) :
    t∈sliceRegion phase 1 ↔ Complex.sinh t∈complexDomain (shortPhase phase) := by
  cases phase with
  | high =>
    change _ ↔ ‖Complex.sinh t‖<1
    simpa only [hi,true_and] using (norm_domains t).1
  | low =>
    change _ ↔ 1<‖Complex.sinh t‖
    simpa only [hr,true_and] using (norm_domains t).2

theorem equal_physical_jets (phase : LinIsing.UISDC.Phase) (field : Bool) (J : ℝ) (r : ℕ) :
    Quantitative.circleArcJets
      (if field then energySusceptibility phase 1 J else lineSusceptibility phase 1) (sliceRegion phase 1) r := by
  let high:=decide (phase=.high)
  let p:=shortPhase phase
  obtain ⟨x,hx,ρ,hρ,hj⟩:=manuscript_regular_energy_disk high false r (a:=1/2) (b:=3/2) (by norm_num) (by norm_num) (by norm_num)
  have hx' : 0<x:=by linarith [hx.1]
  have hx'' : x<2:=by linarith [hx.2]
  obtain ⟨s,hs,hs₀,hr,hE,hsD⟩:=physical_energy_coordinate high hx' hx''
  obtain ⟨t₀,ht₀,htp,hti,φ,hφ,hφ₀,hInv⟩:=lift_central_sinh hs₀ hr
  let ψ:=φ ∘ s
  have hψ : AnalyticAt ℂ ψ 0:=hφ.comp hs
  have hψ₀ : ψ 0=t₀:=hφ₀
  have hST : ∀ᶠ z in 𝓝 (0:ℂ),Complex.sinh (ψ z)=s z:=hs.continuousAt.tendsto.eventually hInv
  have hRD : ∀ᶠ z in 𝓝 (0:ℂ),0<(ψ z).re :=
    (continuous_re.continuousAt.comp hψ.continuousAt) (Ioi_mem_nhds (by change 0<(ψ 0).re;rw [hψ₀];exact htp))
  have hID : ∀ᶠ z in 𝓝 (0:ℂ),|(ψ z).im|<Real.pi/2 :=
    (continuous_im.abs.continuousAt.comp hψ.continuousAt) (Iio_mem_nhds (by change |(ψ 0).im|<Real.pi/2;rw [hψ₀];exact hti))
  have hdef : physicalPhase high=p:=phase_bool phase
  rw [hdef] at hj hsD
  let W:=energy ∘ Complex.sinh
  let A:=fun t : ℂ => (if field then t/(2*(J:ℂ)) else 1)*prefactor p (Complex.sinh t)
  have he₀ : Complex.sinh (ψ 0)=s 0:=hST.self_of_nhds
  have hW : AnalyticAt ℂ W (ψ 0):=(energy_derivative_nonzero hs₀).1.comp_of_eq Complex.analyticAt_sinh he₀
  have hpref : AnalyticAt ℂ (fun t => prefactor p (Complex.sinh t)) (ψ 0):=
    (physical_prefactor_unit p hs₀).1.comp_of_eq Complex.analyticAt_sinh he₀
  have hA : AnalyticAt ℂ A (ψ 0):=by
    apply AnalyticAt.fun_mul _ hpref
    cases field
    · exact analyticAt_const
    · exact analyticAt_id.div_const
  have hWE : ∀ᶠ z in 𝓝 (0:ℂ),W (ψ z)=(x:ℂ)+z :=
    (hST.and hE).mono (fun z hz => (congrArg energy hz.1).trans hz.2)
  have hSide : ∀ᶠ z in 𝓝 (0:ℂ),ψ z∈sliceRegion phase 1 ↔ 0<z.im := by
    filter_upwards [hST,hRD,hID,hsD] with z hst hrd hid hsd
    rw [central_sinh_side phase hrd hid,hst]
    exact hsd
  apply energy_chart_transport (p:=p) (σ:=.plus) (ψ:=ψ) (pref:=A) (coord:=W) hρ hj hψ hW hA hWE hSide
  have hsne : ∀ᶠ z in 𝓝 (0:ℂ),s z≠0:=hs.continuousAt.tendsto.eventually (eventually_ne_nhds (off_axes_ne_zero hs₀))
  filter_upwards [hSide,hST,hsD,hsne] with z hSideZ hst hsd hn
  intro hi
  have ht:=hSideZ.mpr hi
  have hscalar:=physical_scalar_local phase (hsd.mpr hi) hn
  rw [←hst] at hscalar
  filter_upwards [(equal_line_open phase).mem_nhds ht,continuous_sinh.continuousAt.tendsto.eventually hscalar] with w hw hs'
  cases field with
  | false =>
    change lineSusceptibility phase 1 w=(1*prefactor p (Complex.sinh w))*fullEnergy p .plus (energy (Complex.sinh w))
    rw [one_mul,(physical_equal_forms phase).2.1 w hw]
    exact hs'
  | true =>
    change energySusceptibility phase 1 J w=(w/(2*(J:ℂ))*prefactor p (Complex.sinh w))*fullEnergy p .plus (energy (Complex.sinh w))
    rw [(physical_equal_forms phase).2.2 J w hw,hs']
    ring

theorem manuscript_equal_temperature_jets (phase : LinIsing.UISDC.Phase) (r : ℕ) :
    Quantitative.circleArcJets (lineSusceptibility phase 1) (sliceRegion phase 1) r ∧
    ∀ J : ℝ, 0<J → Quantitative.circleArcJets (energySusceptibility phase 1 J) (sliceRegion phase 1) r :=
  ⟨equal_physical_jets phase false 1 r,fun J _ => equal_physical_jets phase true J r⟩

end
end LinIsing.UISDC.Radial.Chart
