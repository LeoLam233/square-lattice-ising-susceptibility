import IsingCommon.UISDCUnequalRegularArc
import IsingCommon.UISDCUnequalInverseCollar
import IsingCommon.UISDCPhysicalCurveContinuation

/-! Theorem 2.1(vi), lines 248–267, 1302–1308 and 2796–2801.
All positive unequal ratios are fixed before any point, particle cutoff
or chart is chosen. The full-lattice functions in both physical phases
and the original energy-field factor share a genuine finite-jet arc. -/
namespace LinIsing.UISDC.FixedJets
noncomputable section
open Set Filter Metric Complex RegularFace Targets Lines PhysicalBoundary Negative.Transport
open scoped Topology
set_option maxHeartbeats 850000

theorem phase_region_open {r : ℝ} (hr : 0<r) (phase : Phase) : IsOpen (sliceRegion phase r) := by
  cases phase with
  | high => exact high_region_open hr
  | low => exact isOpen_lt ((profiles_continuous hr).2.comp continuous_im) continuous_re

theorem oriented_line_analytic (r : ℝ) (sw : Bool) (t : ℂ) : AnalyticAt ℂ (orientedLine r sw) t := by
  cases sw with
  | false => exact slice_analytic r t
  | true => exact ((analyticAt_const.mul analyticAt_id).div_const).prod analyticAt_id.div_const

theorem oriented_line_susceptibility {r : ℝ} (hr : 0<r) (sw : Bool) (phase : Phase)
    {t : ℂ} (ht : t∈sliceRegion phase r) :
    lineSusceptibility phase r t=susceptibility phase (orientedLine r sw t) := by
  cases sw with
  | false => rfl
  | true => exact (EdgeSymmetry.swapped_susceptibility phase ((original_line_side hr false phase t).mp ht)).symm

theorem manuscript_unequal_temperature_jets {r : ℝ} (hr : 0<r) (hne : r≠1)
    (phase : Phase) (order : ℕ) :
    Quantitative.circleArcJets (lineSusceptibility phase r) (sliceRegion phase r) order ∧
    ∀ J : ℝ,0<J → Quantitative.circleArcJets (energySusceptibility phase r J) (sliceRegion phase r) order := by
  let m:=2*order+physicalIndexStart phase+2
  have hm : 2≤m:=by dsimp [m];omega
  have hbudget : 2*(order+1)<(m+2)^2-3 := by
    have hsq : (m+2)^2=m^2+4*m+4:=by ring
    dsimp [m] at *
    omega
  have hpar : (if m%2=1 then 1 else 2)=physicalIndexStart phase := by
    cases phase <;> simp [m,physicalIndexStart]
  obtain ⟨t₀,sw,e,b,he,hb,hgood,hrep,hfront,hS,hT,hp,hpos⟩:=upper_prescribed_edge hr hne phase m
  let c:=orientedLine r sw
  let h:=physicalLineEdge r sw e
  let B:=Frontier.ratioB∘c
  let u:=angularFactor phase 0∘c
  let neg:Bool:=decide (e= -1)
  have hes : e=1 ∨ e= -1 := by rcases abs_choice e with ht|ht <;> [left;right] <;> linarith
  have he' : (if neg then -1 else 1:ℝ)=e := by rcases hes with rfl|rfl <;> norm_num [neg]
  have hc:=oriented_line_analytic r sw t₀
  have ⟨hSa,hTa,hAa⟩:=physical_coordinate_analytics (c t₀)
  have hB : AnalyticAt ℂ B t₀:=(hTa.div hSa hS).comp hc
  have hh : AnalyticAt ℂ h t₀:=((hAa.div hSa hS).comp hc).sub (analyticAt_const.mul hB)
  have ⟨hval,_,_,hder⟩:=physical_line_strict hr sw hS he (abs_lt.mpr hb) hrep
  obtain ⟨F,hF,hneg,hsh,hbF,hηF,hfamily⟩:=oriented_curve_family neg 0 hb hB hh hval hder (he' ▸ hpos)
  let η : Fin 0→ℂ:=fun i=>Fin.elim0 i
  let g:=fun z=>Collar.mixedTail F (physicalIndexStart phase) z η
  obtain ⟨ρ,hρ,hjet⟩:=full_angular_jet_disk F hF (hηF η) hm hbudget hbF hgood
  rw [hpar] at hjet
  have hk : Angular.kernelSign F.negativeEndpoint=(e:ℂ) := by
    rw [hneg]
    change (if neg then -1 else 1 : ℂ)=_
    rw [←he']
    cases neg <;> norm_num
  have hBn : (Frontier.ratioB (c t₀)).im≠0:=right_ne_zero_of_mul (ne_of_gt hpos)
  obtain ⟨hun,hun₀⟩:=angular_factor_unit hfront hS hp hBn 0
  have hu : AnalyticAt ℂ u t₀:=hun.comp hc
  have hs : ∀ᶠ t in 𝓝 t₀,t∈sliceRegion phase r ↔ 0<(h t).im :=
    (physical_slice_frontier_chart hr sw hfront hS hp he (abs_lt.mpr hb) hBn hrep).mono
      fun t H=>H.1.trans (mul_pos_iff_of_pos_left hpos)
  have ho : ∀ᶠ t in 𝓝 t₀,t∈sliceRegion phase r → lineSusceptibility phase r t=u t*g (h t) := by
    filter_upwards [hfamily η,(hSa.comp hc).continuousAt.eventually_ne hS,
      (hTa.comp hc).continuousAt.eventually_ne hT] with t hchart hS' hT' ht
    rw [oriented_line_susceptibility hr sw phase ht]
    have heq : h t=Frontier.ratioC (c t)-Angular.kernelSign F.negativeEndpoint*Frontier.ratioB (c t) :=
      by rw [hk];rfl
    simpa only [hsh,u,g,c,Function.comp_apply] using actual_coupling_full_sum F η phase ((original_line_side hr sw phase t).mp ht)
      hS' hT' heq hchart
  have hD:=phase_region_open hr phase
  have hA:=(slice_interior hr phase).2.1.analyticOnNhd hD
  have transport := arc_from_physical_normalization (r:=order) hD hA hh hval hder hu hun₀ hs ho hρ
    (fun j hj=>hjet j (Nat.le_succ_of_le hj))
  constructor
  · simpa only [one_mul] using transport (fun _=>1) analyticAt_const
  · intro J _
    exact transport (fun t=>t/(2*(J:ℂ))) analyticAt_id.div_const

end
end LinIsing.UISDC.FixedJets
