import IsingCommon.ISOEndpointPhase

/-! At exterior angles the actual reciprocal-disk transfer root already
gives strictly positive damping. All five real parameters may vary. -/
namespace LinIsing.ISO

noncomputable section
open Set Metric Filter Complex
open scoped Topology

theorem physicalDamping_continuousAt {W : ℂ} (h : offSegment W) : ContinuousAt physicalDamping W := by
  have hD := (diskRoot_analytic_offSegment h).continuousAt
  have hn : ‖diskRoot W‖≠0 := norm_ne_zero_iff.mpr (dispersion_ne_zero (diskRoot_spec h).1)
  rw [funext damping_eq_log]; exact (hD.norm.log hn).neg

theorem exterior_spectral_gt_one {x r : ℝ} (hx : 0<x) (h2 : x<2) (h : endpointAngle x < |r|) (hp : |r|≤Real.pi) :
    1<x-Real.cos r := by
  have he := Real.cos_lt_cos_of_nonneg_of_le_pi (endpointAngle_range hx h2).1.le hp h
  rw [Real.cos_abs,show Real.cos (endpointAngle x)=x-1 from Real.cos_arccos (by linarith) (by linarith)] at he
  linarith

theorem exterior_phase_inequality {x r c : ℝ} (hx : 0<x) (h2 : x<2) (hc : |c|<endpointAngle x)
    (he : endpointAngle x < |r|) (hp : |r|≤Real.pi) :
    ∀ᶠ t : PhaseParameters in 𝓝 ((x,c,r),(0,0)),
      t.2.2+t.2.1*(t.1.2.2-t.1.2.1)^2 < phaseGraphDamping t := by
  let o : PhaseParameters := ((x,c,r),(0,0))
  have hWo : graphSpectral o=((x-Real.cos r : ℝ):ℂ) := by
    simp [graphSpectral,deformedSpectral,deformedAngle,o]
  have hgap := exterior_spectral_gt_one hx h2 he hp
  have hoff : offSegment (graphSpectral o) := Or.inr (by rw [hWo,Complex.ofReal_re,abs_of_pos (by linarith)]; exact hgap)
  have hD : ContinuousAt (fun t => physicalDamping (graphSpectral t)) o :=
    (physicalDamping_continuousAt hoff).comp' (graphSpectral_continuousAt o hx h2)
  have hS : ContinuousAt (fun t : PhaseParameters => phaseSlope t.1.1 t.1.2.1) o :=
    (phaseSlope_joint_continuousAt hx h2 hc).comp_of_eq (g:=fun u : ℝ × ℝ => phaseSlope u.1 u.2)
      (f:=fun t : PhaseParameters => (t.1.1,t.1.2.1)) (by fun_prop) rfl
  have hF : ContinuousAt (fun t : PhaseParameters => contourProfile t.1.1 t.1.2.2) o :=
    (contourProfile_joint_continuousAt hx h2).comp_of_eq (g:=fun u : ℝ × ℝ => contourProfile u.1 u.2)
      (f:=fun t : PhaseParameters => (t.1.1,t.1.2.2)) (by fun_prop) rfl
  have hG : ContinuousAt phaseGraphDamping o := by unfold phaseGraphDamping; fun_prop (disch := assumption)
  have hL : Continuous (fun t : PhaseParameters => t.2.2+t.2.1*(t.1.2.2-t.1.2.1)^2) := by fun_prop
  exact hL.continuousAt.eventually_lt hG (by simpa [phaseGraphDamping,o] using physicalDamping_pos hoff)

end
end LinIsing.ISO
