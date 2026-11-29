import IsingCommon.UISDCEqualProofScalarBoundary
import Mathlib.Topology.Algebra.Module.Cardinality

/-! UISDC 1645–1657, 1969–1994, 2690–2738. Transfer the natural boundary
through the actual physical sinh sheets. Regular profiles avoid the tips
and the discrete cos-zero contacts; density closes both. -/
namespace LinIsing.UISDC.Radial.Chart
noncomputable section
open Set Filter Complex Metric ISO EqualRatio Targets Lines
open scoped Topology
set_option maxHeartbeats 1100000

def regularEqualTemperatures (p : LinIsing.UISDC.Phase) :=
  {t∈frontier (sliceRegion p 1) | if p=.high then |t.im|<Real.pi/2 else Real.cos t.im≠0}

theorem regular_equal_dense (p : LinIsing.UISDC.Phase) :
    frontier (sliceRegion p 1)⊆closure (regularEqualTemperatures p) := by
  intro t ht
  cases p with
  | high =>
    obtain ⟨hb,ha⟩:=(high_slice_frontier one_pos t).mp ht
    let s : ℝ:=if 0≤t.re then 1 else -1
    have hs : |s|=1:=by dsimp [s];split <;> norm_num
    have he : highBoundaryPoint 1 s t.im=t:=by
      apply Complex.ext
      · change s*highProfile 1 t.im=t.re
        rw [←ha];dsimp [s];split <;> rename_i h
        · simp [abs_of_nonneg h]
        · simp [abs_of_neg (lt_of_not_ge h)]
      · rfl
    have cf : Continuous (highBoundaryPoint 1 s):=Complex.equivRealProdCLM.symm.continuous.comp
      ((continuous_const.mul (profiles_continuous one_pos).1).prodMk continuous_id)
    have hh : height 1=Real.pi/2:=by simp [height]
    have hm : MapsTo (highBoundaryPoint 1 s) (Ioo (-(height 1)) (height 1)) (regularEqualTemperatures .high):=by
      intro b h
      exact ⟨high_graph_frontier_interior one_pos (abs_lt.mpr h) hs,by change |b|<Real.pi/2;rw [←hh];exact abs_lt.mpr h⟩
    rw [←he]
    apply hm.closure cf
    rw [closure_Ioo (by rw [hh];linarith [Real.pi_pos] : -(height 1)≠height 1)]
    exact abs_le.mp hb
  | low =>
    let S:={b : ℝ | Real.cos b=0}
    have hc : S.Countable:=(countable_range (fun k : ℤ => (2*(k:ℝ)+1)*Real.pi/2)).mono (by
      intro b hb
      obtain ⟨k,hk⟩:=Real.cos_eq_zero_iff.mp hb
      exact ⟨k,hk.symm⟩)
    have hG:=hc.dense_compl ℝ
    have cf : Continuous (lowBoundaryPoint 1):=Complex.equivRealProdCLM.symm.continuous.comp
      ((profiles_continuous one_pos).2.prodMk continuous_id)
    have hm : MapsTo (lowBoundaryPoint 1) Sᶜ (regularEqualTemperatures .low):=by
      intro b hb
      exact ⟨(low_slice_frontier one_pos _).mpr rfl,hb⟩
    have he : lowBoundaryPoint 1 t.im=t:=Complex.ext ((low_slice_frontier one_pos t).mp ht).symm rfl
    exact he ▸ hm.closure cf (hG t.im)

theorem chart_at_regular_temperature {p : LinIsing.UISDC.Phase} {t : ℂ} (ht : t∈regularEqualTemperatures p) :
    let s:=Complex.sinh t
    s∈frontier (scalarDomain p) ∧ t≠0 ∧ deriv Complex.sinh t≠0 ∧
    ∀ᶠ v in 𝓝 t,v∈sliceRegion p 1 ↔ Complex.sinh v∈scalarDomain p := by
  intro s
  have hb:=ht.1
  have hregular:=ht.2
  have h : ‖s‖=1 ∧ Real.cos t.im≠0 ∧
      ∀ᶠ v in 𝓝 t,v∈sliceRegion p 1 ↔ Complex.sinh v∈scalarDomain p := by
    cases p
    · have hi : |t.im|<Real.pi/2:=hregular
      refine ⟨high_frontier_norm hb,(Real.cos_pos_of_mem_Ioo (abs_lt.mp hi)).ne',?_⟩
      filter_upwards [(continuous_abs.comp continuous_im).continuousAt (Iio_mem_nhds hi)] with v hv
      exact ((norm_domains v).1.trans (and_iff_right hv))
    · have hcos : Real.cos t.im≠0:=hregular
      have ht' : t.re=Real.arsinh |Real.cos t.im|:=((low_slice_frontier one_pos t).mp hb).trans (equal_profiles t.im).2
      have hr : 0<t.re:=ht' ▸ Real.arsinh_pos_iff.mpr (abs_pos.mpr hcos)
      have hv:=norm_vs_cos t
      rw [ht',Real.sinh_arsinh,abs_abs] at hv
      refine ⟨by dsimp [s];nlinarith only [hv,norm_nonneg (Complex.sinh t)],hcos,?_⟩
      filter_upwards [continuous_re.continuousAt (Ioi_mem_nhds hr)] with v hv
      exact ((norm_domains v).2.trans (and_iff_right hv))
  have hne : t≠0:=by intro hz;have hh:=h.1;simp [s,hz] at hh
  refine ⟨by rw [scalar_frontier];exact h.1,hne,?_,h.2.2⟩
  rw [Complex.deriv_sinh]
  intro hzero
  have he : exp t+exp (-t)=0:=(div_eq_zero_iff.mp hzero).resolve_right (by norm_num)
  have hr:=congrArg Complex.re he
  simp only [add_re,Complex.exp_re,neg_re,neg_im,Real.cos_neg,zero_re] at hr
  exact (mul_ne_zero (add_pos (Real.exp_pos t.re) (Real.exp_pos (-t.re))).ne' h.2.1) (by linear_combination hr)

theorem regular_temperature_obstruction {p : LinIsing.UISDC.Phase} {t : ℂ} (ht : t∈regularEqualTemperatures p)
    (field : Bool) {J : ℝ} (hJ : 0<J) :
    ¬Extends (sliceRegion p 1) (if field then energySusceptibility p 1 J else lineSusceptibility p 1) t := by
  intro he
  let s:=Complex.sinh t
  obtain ⟨hs,ht₀,hd,hside⟩:=chart_at_regular_temperature ht
  obtain ⟨V,hV,htV,G,hG,hEq⟩:=Components.extension_full_side (Components.slice_components one_pos p) ht.1 he
  have hA : AnalyticAt ℂ Complex.sinh t:=Complex.analyticAt_sinh
  let H:=hA.hasStrictDerivAt
  let φ:=H.localInverse _ _ _ hd
  have hφ : AnalyticAt ℂ φ s:=hA.analyticAt_localInverse hd
  have hφ₀ : φ s=t:=(H.eventually_left_inverse hd).self_of_nhds
  have hright : ∀ᶠ v in 𝓝 s,Complex.sinh (φ v)=v:=H.eventually_right_inverse hd
  have hnear : Tendsto φ (𝓝 s) (𝓝 t):=hφ₀ ▸ hφ.continuousAt.tendsto
  let F:=fun w : ℂ => if field then 2*(J:ℂ)/φ w*G (φ w) else G (φ w)
  have hGA : AnalyticAt ℂ (G ∘ φ) s:=(hG.analyticAt (hV.mem_nhds htV)).comp_of_eq hφ hφ₀
  have hFA : AnalyticAt ℂ F s:=by
    have hφne : φ s≠0:=hφ₀ ▸ ht₀
    cases field
    · exact hGA
    · exact (analyticAt_const.div hφ hφne).mul hGA
  have hmem : ∀ᶠ v in 𝓝 t,v∈V:=hV.mem_nhds htV
  have hm:=hFA.eventually_analyticAt.and (hright.and
    (hnear.eventually (hmem.and (hside.and (eventually_ne_nhds ht₀)))))
  obtain ⟨ρ,hρ,hball⟩:=Metric.mem_nhds_iff.mp hm
  apply manuscript_equal_scalar_boundary p s hs
  apply Components.component_extension_of_full_side (scalar_inward_component p) hs isOpen_ball (mem_ball_self hρ)
    (g:=F) (fun z hz => (hball hz).1.differentiableAt.differentiableWithinAt)
  rintro z ⟨hz,hzB⟩
  obtain ⟨_,hinv,hV',hside',hφne⟩:=hball hzB
  have hv:=hside'.mpr (by rwa [hinv])
  have hval:=hEq ⟨hv,hV'⟩
  have hj : (J:ℂ)≠0:=ofReal_ne_zero.mpr hJ.ne'
  cases field
  · simp only [Bool.false_eq_true,ite_false] at hval
    exact hval.trans (by rw [(physical_equal_forms p).2.1 _ hv,hinv])
  · simp only [ite_true] at hval
    change 2*(J:ℂ)/φ z*G (φ z)=_
    rw [hval,(physical_equal_forms p).2.2 J _ hv,hinv]
    field_simp

theorem manuscript_equal_temperature_boundary (p : LinIsing.UISDC.Phase) :
    naturalBoundary (sliceRegion p 1) (lineSusceptibility p 1) ∧
    ∀ J : ℝ,0<J → naturalBoundary (sliceRegion p 1) (energySusceptibility p 1 J) := by
  constructor
  · exact Components.slice_dense_obstructions one_pos p (fun _ h => h.1) (regular_equal_dense p)
      (fun _ h => regular_temperature_obstruction h false (J:=1) one_pos)
  · intro J hJ
    exact Components.slice_dense_obstructions one_pos p (fun _ h => h.1) (regular_equal_dense p)
      (fun _ h => regular_temperature_obstruction h true hJ)

end
end LinIsing.UISDC.Radial.Chart
