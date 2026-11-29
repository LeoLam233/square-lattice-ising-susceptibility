import IsingCommon.UISDCSelectedCurves
import IsingCommon.UISDCUnequalPhysicalJets
import IsingCommon.UISDCEqualProofTemperatureBoundary

/-! The obstruction on every specified positive slope, keeping the
temperature fixed while the prime phases approach its entire frontier. -/
namespace LinIsing.UISDC.PhysicalBoundary
noncomputable section
open Set Filter Metric Complex Targets RegularFace Lines
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

theorem selected_line_obstructions {ratio : ℝ} (hr : 0<ratio) (phase : Phase) {t : ℂ}
    (ht : t∈selectedLinePoints phase ratio 0) :
    ¬Extends (sliceRegion phase ratio) (lineSusceptibility phase ratio) t ∧
    ∀ J : ℝ,0<J→¬Extends (sliceRegion phase ratio) (energySusceptibility phase ratio J) t := by
  obtain ⟨ht,sw,e,q,k,he,_,hq,ho,hk,hk',hrep⟩:=ht
  let K:=orientedLine ratio sw t
  have hK:=((orient_frontier sw phase _).mpr
    ((show Continuous (slice ratio) from continuous_iff_continuousAt.mpr fun w=>(slice_analytic ratio w).continuousAt).frontier_preimage_subset _
      ((Profiles.exact_pullbacks hr phase).symm ▸ ht.1)))
  obtain ⟨hS,hT,harea,hp⟩:=structure_of_regular (FixedJets.orient_regular sw ht.2)
  have hB : (Frontier.ratioB K).im≠0:=by
    change (conj (S K)*T K).im≠0 at harea;rw [physical_area K hS] at harea;exact right_ne_zero_of_mul harea
  have hkp : 2*k<q:=by have :=hq.two_le;omega
  obtain ⟨h₀,hπ⟩:=Noncollinear.prime_angle_range hq.pos hk hkp
  let b:=Real.cos (2*Real.pi*k/q)
  have hb : b∈Ioo (-1:ℝ) 1:=⟨by simpa only [Real.cos_pi] using Real.cos_lt_cos_of_nonneg_of_le_pi h₀.le le_rfl hπ,
      by simpa only [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi (le_rfl : (0:ℝ)≤0) hπ.le h₀⟩
  have ⟨hval,_,_,hd⟩:=physical_line_strict hr sw hS he (abs_lt.mpr hb) hrep
  let neg:Bool:=decide (e= -1)
  have hec : Angular.kernelSign neg=(e:ℂ):=by
    have hi : e=1 ∨ e= -1:=by rcases abs_choice e with a|a <;> [left;right] <;> linarith
    rcases hi with rfl|rfl <;> norm_num [neg,Angular.kernelSign]
  have hcoord : (fun z=>Frontier.ratioC (orientedLine ratio sw z)-Angular.kernelSign neg*Frontier.ratioB (orientedLine ratio sw z))=
      physicalLineEdge ratio sw e:=by rw [hec];rfl
  have hv0 : (fun z=>Frontier.ratioC (orientedLine ratio sw z)-Angular.kernelSign neg*Frontier.ratioB (orientedLine ratio sw z)) t=(Real.cos (2*Real.pi*k/q):ℂ):=by rw [hcoord];exact hval
  have hn:=unoriented_transverse_obstruction phase neg hq ho hk hkp (FixedJets.oriented_line_analytic ratio sw t)
    hK hS hp hB hv0
    (by rw [hcoord];exact hd)
  have hD : orientedLine ratio sw ⁻¹' phaseDomain phase=sliceRegion phase ratio:=Set.ext (fun _=>(original_line_side hr sw phase _).symm)
  rw [hD] at hn
  have hline : ¬Extends (sliceRegion phase ratio) (lineSusceptibility phase ratio) t :=
    fun H=>hn (extends_of_eqOn (fun z hz=>FixedJets.oriented_line_susceptibility hr sw phase hz) H)
  refine ⟨hline,?_⟩
  intro J hJ H
  have ht₀ : t≠0:=by
    rintro rfl
    apply hS
    cases sw <;> simp [orient,slice,S,z]
  have hu₀ : t/(2*(J:ℂ))≠0:=div_ne_zero ht₀ (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr hJ.ne'))
  obtain ⟨U,hU,htU,G,hG,hEq⟩:=Components.extension_full_side (Components.slice_components hr phase) ht.1 H
  have hunit : AnalyticAt ℂ (fun z : ℂ=>z/(2*(J:ℂ))) t:=analyticAt_id.div_const
  have hga:=(hG.analyticAt (hU.mem_nhds htU)).div hunit hu₀
  have hm : ∀ᶠ z in 𝓝 t,z∈U:=hU.mem_nhds htU
  obtain ⟨R,hR,hball⟩:=Metric.mem_nhds_iff.mp (hga.eventually_analyticAt.and (hm.and (hunit.continuousAt.eventually_ne hu₀)))
  apply hline
  apply Components.component_extension_of_full_side (Components.slice_components hr phase) ht.1 isOpen_ball (mem_ball_self hR)
    (g:=fun z=>G z/(z/(2*(J:ℂ)))) (fun _ hz=>(hball hz).1.differentiableAt.differentiableWithinAt)
  intro z hz
  change G z/(z/(2*(J:ℂ)))=lineSusceptibility phase ratio z
  rw [hEq ⟨hz.1,(hball hz.2).2.1⟩]
  exact mul_div_cancel_left₀ _ (hball hz.2).2.2

theorem manuscript_fixed_ratios : fixedRatioTarget := by
  intro ratio hr phase
  obtain ⟨hD,ha,hja⟩:=slice_interior hr phase
  refine ⟨hD,ha,?_,?_⟩
  · by_cases he : ratio=1
    · subst ratio;exact (Radial.Chart.manuscript_equal_temperature_boundary phase).1
    · exact Components.slice_dense_obstructions hr phase (fun _ h=>h.1.1) ((manuscript_prescribed_edges hr he phase).2.2 0)
        (fun _ h=>(selected_line_obstructions hr phase h).1)
  · intro J hJ
    refine ⟨hja J hJ,?_⟩
    by_cases he : ratio=1
    · subst ratio;exact (Radial.Chart.manuscript_equal_temperature_boundary phase).2 J hJ
    · exact Components.slice_dense_obstructions hr phase (fun _ h=>h.1.1) ((manuscript_prescribed_edges hr he phase).2.2 0)
        (fun _ h=>(selected_line_obstructions hr phase h).2 J hJ)

end
end LinIsing.UISDC.PhysicalBoundary
