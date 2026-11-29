import IsingCommon.UISDCEqualProofLocatedCollar
import IsingCommon.UISDCEqualProofScalarBoundary
import IsingCommon.UISDCSepProofPhysicalCollar
import IsingCommon.UISDCEqualProofEnergySeed

/-! UISDC 2800–2814. Continue the physical real inverse-temperature
branch on the connected positive-real-side corridor and apply the
long manuscript separant criterion in s itself. -/
namespace LinIsing.UISDC.SeparantProof
noncomputable section
open Set Filter Complex Metric ISO Targets EqualRatio Radial.Chart
open scoped Topology
set_option maxHeartbeats 1200000

def scalarCorridor (p : LinIsing.UISDC.Phase) := scalarDomain p∩{z : ℂ | 0<z.re}

def scalarEnergy (p : LinIsing.UISDC.Phase) (J : ℝ) (s : ℂ) := highBeta J s*isoReduced p s

theorem corridor_open (p : LinIsing.UISDC.Phase) : IsOpen (scalarCorridor p) :=
  (equal_scalar_open (shortPhase p)).inter (isOpen_lt continuous_const continuous_re)

theorem corridor_connected (p : LinIsing.UISDC.Phase) : IsConnected (scalarCorridor p) := by
  have he : scalarCorridor .high=ball (0:ℂ) 1∩{z : ℂ|0<z.re}:=by ext z;simp [scalarCorridor,scalarDomain,shortPhase,complexDomain]
  have hH : IsConnected (scalarCorridor .high):=by
    rw [he]
    apply ((convex_ball (0:ℂ) 1).inter (convex_halfSpace_re_gt 0)).isConnected
    refine ⟨1/2,?_⟩;norm_num
  cases p
  · exact hH
  · have hI (z : ℂ) (h : 0<z.re) : 0<(z⁻¹).re:=by
      rw [Complex.inv_re];exact div_pos h (normSq_pos.mpr (fun hz => by simp [hz] at h))
    have map : (fun z : ℂ=>z⁻¹) '' scalarCorridor .high=scalarCorridor .low:=by
      ext z
      constructor
      · rintro ⟨w,⟨hw,hr⟩,rfl⟩
        refine ⟨?_,hI w hr⟩
        change 1<‖w⁻¹‖
        rw [norm_inv]
        exact (one_lt_inv₀ (norm_pos_iff.mpr (fun hz => by simp [hz] at hr))).mpr hw
      · rintro ⟨hz,hr⟩
        refine ⟨z⁻¹,⟨?_,hI z hr⟩,inv_inv _⟩
        change ‖z⁻¹‖<1
        rw [norm_inv]
        exact (inv_lt_one₀ (zero_lt_one.trans hz)).mpr hz
    rw [←map]
    exact hH.image _ (fun z hz => (continuousAt_inv₀ (fun h => by have hr:=hz.2;simp [h] at hr)).continuousWithinAt)

theorem energy_field_corridor_analytic (p : LinIsing.UISDC.Phase) (J : ℝ) :
    AnalyticOnNhd ℂ (scalarEnergy p J) (scalarCorridor p) :=
  fun z hz => (high_beta_analytic_right J hz.2).mul ((physical_equal_forms p).1 z hz.1)

theorem corridor_field_collars (p : LinIsing.UISDC.Phase) {J : ℝ} (hJ : 0<J) (r : ℕ) :
    denseObstructionCollar (scalarCorridor p) (scalarEnergy p J) r := by
  let high:=decide (p=.high)
  let P:=shortPhase p
  obtain ⟨x,hx,ρ,hρ,hj⟩:=manuscript_regular_energy_disk high false r (a:=1/2) (b:=3/2) (by norm_num) (by norm_num) (by norm_num)
  have hx' : 0<x:=by linarith [hx.1]
  have hx'' : x<2:=by linarith [hx.2]
  obtain ⟨ψ,hψ,hs,hr,hInv,hside⟩:=physical_energy_coordinate high hx' hx''
  have hp : physicalPhase high=P:=phase_bool p
  rw [hp] at hj hside
  let W:={z : ℂ | 0<z.re}∩{z : ℂ | z^4≠1}
  have hW : IsOpen W:=(isOpen_lt continuous_const continuous_re).inter (isOpen_ne_fun (continuous_id.pow 4) continuous_const)
  have hw : ψ 0∈W:=⟨hr,hs.2⟩
  have hWin:=(hψ.continuousAt.tendsto.eventually (hW.mem_nhds hw))
  let A:=fun z => highBeta J z*prefactor P z
  have hA : AnalyticAt ℂ A (ψ 0):=(high_beta_unit hJ hs).1.mul (physical_prefactor_unit P hs).1
  have hd : ∀ᶠ z in 𝓝 (0:ℂ),ψ z∈scalarCorridor p ↔ 0<z.im := by
    filter_upwards [hWin,hside] with z hw hz
    exact ⟨fun h => hz.mp h.1,fun h => ⟨hz.mpr h,hw.1⟩⟩
  have hf : ∀ᶠ z in 𝓝 (0:ℂ),0<z.im → scalarEnergy p J=ᶠ[𝓝 (ψ z)]
      (fun s => A s*fullEnergy P .plus (energy s)) := by
    filter_upwards [hside,hWin] with z hd hW hz
    have hn : ψ z≠0:=fun h => by have hr:=hW.1;change 0<(ψ z).re at hr;simp [h] at hr
    filter_upwards [physical_scalar_local p (hd.mpr hz) hn] with w hw
    simp only [scalarEnergy,A,P,hw,mul_assoc]
  obtain ⟨a,ha,hmap,hAn,hInj,hD,hV,hupper,hfront,hj'⟩:=
    energy_chart_transport_into hW (p:=P) (σ:=.plus) (f:=scalarEnergy p J) (coord:=energy) (pref:=A)
      hρ hj hψ (energy_derivative_nonzero hs).1 hA hInv hd hf hw
  let U:=ball (0:ℂ) a
  let V:=ψ '' U
  have hvW : V⊆W:=by rintro _ ⟨z,hz,rfl⟩;exact hmap hz
  have hP : ψ '' upperHalf U=scalarDomain p∩V:=by
    rw [hupper]
    exact Set.ext fun w => ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(hvW h.2).1⟩,h.2⟩⟩
  refine ⟨a,ha,ψ,hAn,hInj,hD,?_,⟨V,hV,hfront⟩,hj',?_⟩
  · rw [hupper];exact inter_subset_left
  · intro q hq
    apply subset_closure
    refine ⟨hq,?_⟩
    obtain ⟨hc,hqV⟩:=hfront ▸ hq
    have hqW:=hvW hqV
    have ht : q∈frontier (scalarDomain p) := by
      have hh : q∈frontier (scalarDomain p∩{z : ℂ|0<z.re})∩{z : ℂ|0<z.re}:=⟨hc,hqW.1⟩
      rw [frontier_inter_open_inter (isOpen_lt continuous_const continuous_re)] at hh
      exact hh.1
    have hunit : offUnitAxes q:=⟨by have H:=ht;rw [scalar_frontier] at H;exact H,hqW.2⟩
    intro hE
    rw [hP] at hE
    have hfull:=extension_of_open_restriction hV hqV hE
    obtain ⟨T,hT,hqT,G,hG,hEq⟩:=Components.extension_full_side (scalar_inward_component p) ht hfull
    obtain ⟨hβ,hβ₀⟩:=high_beta_unit hJ hunit
    have hF:=(hG.analyticAt (hT.mem_nhds hqT)).div hβ hβ₀
    have hmem : ∀ᶠ z in 𝓝 q,z∈T:=hT.mem_nhds hqT
    obtain ⟨e,he,hB⟩:=Metric.mem_nhds_iff.mp (hF.eventually_analyticAt.and
      (hmem.and (hβ.continuousAt.eventually_ne hβ₀)))
    apply manuscript_equal_scalar_boundary p q ht
    apply Components.component_extension_of_full_side (scalar_inward_component p) ht isOpen_ball (mem_ball_self he)
      (g:=fun z => G z/highBeta J z) (fun _ hz => (hB hz).1.differentiableAt.differentiableWithinAt)
    rintro z ⟨hz,hm⟩
    change G z/highBeta J z=isoReduced p z
    rw [hEq ⟨hz,(hB hm).2.1⟩,scalarEnergy,mul_div_cancel_left₀ _ (hB hm).2.2]

theorem manuscript_positive_s_energy_germ {p : LinIsing.UISDC.Phase} {J s : ℝ} (hJ : 0<J)
    (hs : s∈realInterval (shortPhase p)) :
    differentialTranscendentalAt (scalarEnergy p J) (s:ℂ) ∧ ¬ISO.hasRationalGermRelation (scalarEnergy p J) (s:ℂ) ∧
      scalarEnergy p J (s:ℂ)=energySusceptibility p 1 J (Real.arsinh s:ℝ) := by
  obtain ⟨hs₀,hdom,_⟩:=diagonal_interval hs
  have hC : (s:ℂ)∈scalarCorridor p:=⟨hdom,hs₀⟩
  have hA:=(energy_field_corridor_analytic p J).differentiableOn
  have hJ' : ∀ r : ℕ,denseObstructionCollar (scalarCorridor p) (scalarEnergy p J) r:=corridor_field_collars p hJ
  refine ⟨manuscript_separant _ _ (corridor_open p) (corridor_connected p) hA hJ' _ hC,
    manuscript_separant_rational (corridor_open p) (corridor_connected p) hA hJ' hC,?_⟩
  have he : Complex.sinh (Real.arsinh s:ℝ)=(s:ℂ):=by rw [←ofReal_sinh,Real.sinh_arsinh]
  have hr : 0<Real.arsinh s:=Real.arsinh_pos_iff.mpr hs₀
  have ht : (Real.arsinh s:ℂ)∈sliceRegion p 1:=by
    rw [central_sinh_side p hr (by simp;linarith [Real.pi_pos]),he];exact hdom
  rw [(physical_equal_forms p).2.2 J _ ht,he,scalarEnergy,highBeta_real_physical J hs₀]
  simp [realBeta]

end
end LinIsing.UISDC.SeparantProof
