import IsingCommon.ISOContourProfile

/-! The full inequality (5) on actual open five-parameter neighborhoods
of each of the two branch endpoints, including both zero parameters.
The neighborhoods may vary in x and c together, for compact extraction. -/
namespace LinIsing.ISO

noncomputable section
open Set Metric Filter Complex
open scoped Topology BigOperators

abbrev PhaseParameters := (ℝ × ℝ × ℝ) × (ℝ × ℝ)

def graphSpectral (t : PhaseParameters) : ℂ :=
  deformedSpectral t.1.1 t.2.2 t.1.2.2 t.1.2.1 t.2.1

def phaseGraphDamping (t : PhaseParameters) : ℝ :=
  phaseSlope t.1.1 t.1.2.1 * t.2.1 * (contourProfile t.1.1 t.1.2.2-t.1.2.1) + physicalDamping (graphSpectral t)

theorem diskRoot_norm_le_one_all (W : ℂ) : ‖diskRoot W‖≤1 := by
  have hn : 0<‖quadraticRoot W‖ := norm_pos_iff.mpr (dispersion_ne_zero (quadraticRoot_solves W))
  unfold diskRoot
  split_ifs with h
  · exact h.le
  · rw [norm_inv]; exact (inv_le_one₀ hn).mpr (le_of_not_gt h)

theorem physicalDamping_nonneg (W : ℂ) : 0≤physicalDamping W := by
  rw [damping_eq_log]
  exact neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) (diskRoot_norm_le_one_all W))

theorem graphSpectral_continuousAt (t : PhaseParameters) (hx : 0<t.1.1) (h2 : t.1.1<2) :
    ContinuousAt graphSpectral t := by
  have hF := (contourProfile_joint_continuousAt (x:=t.1.1) (r:=t.1.2.2) hx h2).comp (f:=fun x : PhaseParameters => (x.1.1,x.1.2.2)) (by fun_prop)
  unfold graphSpectral deformedSpectral deformedAngle
  fun_prop (disch := assumption)

theorem phaseSlope_joint_continuousAt {x c : ℝ} (hx : 0<x) (h2 : x<2) (hc : |c|<endpointAngle x) :
    ContinuousAt (fun d : ℝ×ℝ => phaseSlope d.1 d.2) (x,c) := by
  have h := interior_phase hx h2 hc
  have hs := (Real.sin_pos_of_pos_of_lt_pi h.1 h.2.1).ne'
  unfold phaseSlope boundaryPhase
  fun_prop (disch := exact hs)

theorem endpoint_phase_inequality {x c : ℝ} (hx : 0<x) (h2 : x<2) (hc : |c|<endpointAngle x) (e : Sign) :
    let r := if e=.plus then endpointAngle x else -endpointAngle x
    ∀ᶠ t : PhaseParameters in 𝓝 ((x,c,r),(0,0)), 0≤t.2.1 → 0≤t.2.2 →
      t.2.2+t.2.1*(t.1.2.2-t.1.2.1)^2 ≤ phaseGraphDamping t := by
  let r := if e=.plus then endpointAngle x else -endpointAngle x
  let o : PhaseParameters := ((x,c,r),(0,0))
  let D := fun t : PhaseParameters => contourProfile t.1.1 t.1.2.2-t.1.2.1
  let P := fun t : PhaseParameters => Real.sin t.1.2.2 * D t
  let Q := fun t : PhaseParameters => (t.1.2.2-t.1.2.1)^2
  let V := fun t : PhaseParameters => phaseSlope t.1.1 t.1.2.1*D t
  let B := fun t : PhaseParameters => |V t|+Q t
  have hP : 0<P o := endpoint_profile_product hx h2 hc e
  let a := P o/2
  have ha : 0<a := half_pos hP
  have hF : ContinuousAt (fun t : PhaseParameters => contourProfile t.1.1 t.1.2.2) o :=
    (contourProfile_joint_continuousAt (x:=x) (r:=r) hx h2).comp_of_eq (g:=fun u : ℝ × ℝ => contourProfile u.1 u.2) (f:=fun t : PhaseParameters => (t.1.1,t.1.2.2))
      (by fun_prop : ContinuousAt (fun t : PhaseParameters => (t.1.1,t.1.2.2)) o) rfl
  have hD : ContinuousAt D o := hF.sub (by fun_prop : ContinuousAt (fun t : PhaseParameters => t.1.2.1) o)
  have hp : ContinuousAt P o := (by fun_prop : ContinuousAt (fun t : PhaseParameters => Real.sin t.1.2.2) o).mul hD
  have hQ : Continuous Q := by dsimp [Q]; fun_prop
  have hV : ContinuousAt V o := ((phaseSlope_joint_continuousAt hx h2 hc).comp_of_eq (g:=fun u : ℝ × ℝ => phaseSlope u.1 u.2) (f:=fun t : PhaseParameters => (t.1.1,t.1.2.1)) (by fun_prop : ContinuousAt (fun t : PhaseParameters => (t.1.1,t.1.2.1)) o) rfl).mul hD
  have hB := hV.abs.add hQ.continuousAt
  let K := |B o|+1
  have hK : 0<K := by dsimp [K]; positivity
  let M := 1+K/a
  have hM : 0<M := by dsimp [M]; positivity
  have hMa : K≤M*a := by dsimp [M]; field_simp [ha.ne']; nlinarith
  have hM1 : 1≤M := le_add_of_nonneg_right (div_nonneg hK.le ha.le)
  have hcosb : Real.cos (endpointAngle x)=x-1 := Real.cos_arccos (by linarith) (by linarith)
  have hcos : Real.cos r=x-1 := by cases e <;> simpa [r] using hcosb
  have hWo : graphSpectral o=1 := by dsimp [graphSpectral,deformedSpectral,deformedAngle,o]; simp [←Complex.ofReal_cos,hcos]
  obtain ⟨δ,hδ,hbound⟩ := endpoint_damping_dominates M hM
  have hnear : ∀ᶠ t in 𝓝 o, ‖graphSpectral t-1‖<δ :=
    ((graphSpectral_continuousAt o hx h2).sub continuousAt_const).norm.eventually_lt continuousAt_const (by simp [hWo,hδ])
  have hpn : ∀ᶠ t in 𝓝 o, a<P t := continuousAt_const.eventually_lt hp (by dsimp [a]; linarith)
  have hbn : ∀ᶠ t in 𝓝 o, B t<K := hB.eventually_lt continuousAt_const (by dsimp [B,K]; linarith [le_abs_self (B o)])
  filter_upwards [hnear,hpn,hbn] with t ht hpt hbt
  intro hv hy
  have hi : t.2.2+a*t.2.1≤(graphSpectral t).im := endpoint_im_lower hv ha hpt.le
  change t.2.2+t.2.1*Q t≤phaseSlope t.1.1 t.1.2.1*t.2.1*D t+physicalDamping (graphSpectral t)
  rw [show phaseSlope t.1.1 t.1.2.1*t.2.1*D t=V t*t.2.1 by dsimp [V]; ring]
  by_cases hh : 0<(graphSpectral t).im
  · have hG := hbound _ hh ht
    have hy' := mul_le_mul_of_nonneg_right hM1 hy
    have hv' := mul_le_mul_of_nonneg_right (show Q t-V t≤M*a by dsimp [B] at hbt; linarith [neg_le_abs (V t)]) hv
    nlinarith [mul_le_mul_of_nonneg_left hi hM.le]
  · have hzero : t.2.2+a*t.2.1=0 := le_antisymm (hi.trans (le_of_not_gt hh)) (add_nonneg hy (mul_nonneg ha.le hv))
    obtain ⟨hy0,hv'⟩ := (add_eq_zero_iff_of_nonneg hy (mul_nonneg ha.le hv)).mp hzero
    have hv0 := (mul_eq_zero.mp hv').resolve_left ha.ne'
    simpa [hy0,hv0] using physicalDamping_nonneg (graphSpectral t)

end
end LinIsing.ISO
