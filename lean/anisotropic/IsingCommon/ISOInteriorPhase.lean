import IsingCommon.ISOInteriorUniform

/-! The full graph inequality inside the oscillatory interval.
Both the real part of the spectral energy and the slope center may
move through neighborhoods of their chosen values. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric
open scoped Topology

def innerGraphDamping (t : PhaseParameters) : ℝ :=
  phaseSlope t.1.1 t.1.2.1*t.2.1*(contourProfile t.1.1 t.1.2.2-t.1.2.1)-
    (insidePhase (graphSpectral t)).im

theorem local_center_angle_concavity {x c r : ℝ} (hx : 0<x) (h2 : x<2)
    (hc : |c|<endpointAngle x) (hr : |r|<endpointAngle x) :
    ∃ a>0, ∀ᶠ t : PhaseParameters in 𝓝 ((x,c,r),(0,0)),
      0<t.1.1 ∧ t.1.1<2 ∧ |t.1.2.2|<endpointAngle t.1.1 ∧
      a*(t.1.2.2-t.1.2.1)^2≤(t.1.2.2-t.1.2.1)*(phaseSlope t.1.1 t.1.2.1-phaseSlope t.1.1 t.1.2.2) := by
  let o : PhaseParameters := ((x,c,r),(0,0))
  let d := (max |r| |c|+endpointAngle x)/2
  have hm : max |r| |c|<endpointAngle x := max_lt hr hc
  have hdr : |r|<d := by dsimp [d]; linarith [le_max_left |r| |c|]
  have hdc : |c|<d := by dsimp [d]; linarith [le_max_right |r| |c|]
  have hd : 0≤d := (abs_nonneg r).trans hdr.le
  have hdb : d<endpointAngle x := by dsimp [d]; linarith
  have hb : Continuous endpointAngle := by unfold endpointAngle; fun_prop
  have hX : ∀ᶠ X : ℝ in 𝓝 x, 0<X ∧ X<2 ∧ d<endpointAngle X := by
    filter_upwards [Ioo_mem_nhds hx h2,continuousAt_const.eventually_lt hb.continuousAt hdb] with X hX hB
    exact ⟨hX.1,hX.2,hB⟩
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hX
  let K := closedBall x (δ/2)
  have hK : ∀ X∈K,0<X ∧ X<2 ∧ d<endpointAngle X := fun X h => hball (closedBall_subset_ball (half_lt_self hδ) h)
  have hn : x∈K := mem_closedBall_self (half_pos hδ).le
  have hstrip (X : ℝ) (hX : X∈K) (z : ℝ) (hz : z∈Icc (-d) d) : |z|<endpointAngle X :=
    (abs_le.mpr hz).trans_lt (hK _ hX).2.2
  obtain ⟨a,ha,hl⟩ := interior_phase_linear_bound (K:=K) (l:=-d) (b:=d) (isCompact_closedBall _ _) ⟨x,hn⟩
    (by linarith) (fun X h => ⟨(hK X h).1,(hK X h).2.1⟩) hstrip
  have h1 : Tendsto (fun t : PhaseParameters => t.1.1) (𝓝 o) (𝓝 x) :=
    (continuous_fst.comp continuous_fst).continuousAt
  have hR : ∀ᶠ t : PhaseParameters in 𝓝 o, |t.1.2.2|<d :=
    (by fun_prop : ContinuousAt (fun t : PhaseParameters => |t.1.2.2|) o).eventually_lt continuousAt_const hdr
  have hC : ∀ᶠ t : PhaseParameters in 𝓝 o, |t.1.2.1|<d :=
    (by fun_prop : ContinuousAt (fun t : PhaseParameters => |t.1.2.1|) o).eventually_lt continuousAt_const hdc
  refine ⟨a,ha,?_⟩
  filter_upwards [h1.eventually (closedBall_mem_nhds x (half_pos hδ)),hR,hC] with t ht htr htc
  exact ⟨(hK _ ht).1,(hK _ ht).2.1,hstrip _ ht _ (abs_le.mp htr.le),hl _ ht _ (abs_le.mp htr.le) _ (abs_le.mp htc.le)⟩

theorem interior_phase_inequality {x c r : ℝ} (hx : 0<x) (h2 : x<2)
    (hc : |c|<endpointAngle x) (hr : |r|<endpointAngle x) :
    ∃ a>0, ∀ᶠ t : PhaseParameters in 𝓝 ((x,c,r),(0,0)), 0≤t.2.1 → 0≤t.2.2 →
      a*(t.2.2+t.2.1*(t.1.2.2-t.1.2.1)^2) ≤ innerGraphDamping t := by
  let o : PhaseParameters := ((x,c,r),(0,0))
  let H := fun t : PhaseParameters => t.2.1*(t.1.2.2-t.1.2.1)
  obtain ⟨a₁,ha₁,hlin⟩ := local_center_angle_concavity hx h2 hc hr
  obtain ⟨δ₁,hδ₁,M,hM,hcubic⟩ := local_vertical_cubic hx h2 hr
  obtain ⟨δ₂,hδ₂,b,hb,henergy⟩ := local_energy_damping hx h2 hr
  let δ := min δ₁ δ₂
  have hδ : 0<δ := lt_min hδ₁ hδ₂
  let a := min (a₁/2) b
  have ha : 0<a := lt_min (half_pos ha₁) hb
  have Cx : Continuous (fun t : PhaseParameters => |t.1.1-x|) := by fun_prop
  have Cr : Continuous (fun t : PhaseParameters => |t.1.2.2-r|) := by fun_prop
  have Ch : Continuous (fun t : PhaseParameters => |H t|) := by dsimp [H]; fun_prop
  have Cy : Continuous (fun t : PhaseParameters => t.2.2) := by fun_prop
  have CB : Continuous (fun t : PhaseParameters => M*(t.2.1*|H t|)) := by dsimp [H]; fun_prop
  have hX := Cx.continuousAt (x:=o) |>.eventually_lt (g:=fun _ => δ) continuousAt_const (by simpa [o] using hδ)
  have hR := Cr.continuousAt (x:=o) |>.eventually_lt (g:=fun _ => δ) continuousAt_const (by simpa [o] using hδ)
  have hH := Ch.continuousAt (x:=o) |>.eventually_lt (g:=fun _ => δ) continuousAt_const (by simpa [o,H] using hδ)
  have hY := Cy.continuousAt (x:=o) |>.eventually_lt (g:=fun _ => δ) continuousAt_const hδ
  have hB := CB.continuousAt (x:=o) |>.eventually_lt (g:=fun _ => a₁/2) continuousAt_const (by simpa [o,H] using half_pos ha₁)
  refine ⟨a,ha,?_⟩
  filter_upwards [hlin,hX,hR,hH,hY,hB] with t ht hlX hlR hlH hlY hlB
  intro hv hy
  obtain ⟨hx',h2',hr',hl⟩ := ht
  let X := t.1.1
  let C := t.1.2.1
  let R := t.1.2.2
  let v := t.2.1
  let y := t.2.2
  let d := R-C
  have hP : contourProfile X R=R := contourProfile_inner hr'.le
  have heq : graphSpectral t=(phaseComplexPoint X R y (H t)).1-cos (phaseComplexPoint X R y (H t)).2 := by
    change (X:ℂ)+(y:ℂ)*I-cos ((R:ℂ)+((v*(contourProfile X R-C):ℝ):ℂ)*I)=_
    rw [hP]; rfl
  have hf := hcubic X R (H t) hx' h2' hr' (hlX.trans_le (min_le_left _ _)) (hlR.trans_le (min_le_left _ _)) (hlH.trans_le (min_le_left _ _))
  have hE := henergy X R (H t) y (hlX.trans_le (min_le_right _ _)) (hlR.trans_le (min_le_right _ _)) (hlH.trans_le (min_le_right _ _)) hy (hlY.trans_le (min_le_right _ _))
  have hcoef : M*|H t|^3 ≤ (a₁/2)*(v*d^2) := by
    have hid : |H t|^3=(v*|H t|)*(v*d^2) := by change |v*d|^3=(v*|v*d|)*(v*d^2); rw [abs_mul,abs_of_nonneg hv,←sq_abs d]; ring
    rw [hid,←mul_assoc]
    exact mul_le_mul_of_nonneg_right hlB.le (mul_nonneg hv (sq_nonneg d))
  change a*(y+v*d^2)≤phaseSlope X C*v*(contourProfile X R-C)-(insidePhase (graphSpectral t)).im
  rw [hP,heq]
  change a*(y+v*d^2)≤phaseSlope X C*v*d-(liftedAngle (phaseComplexPoint X R y (H t))).im
  have hU := (le_abs_self _).trans hf
  have hL : a₁*d^2≤d*(phaseSlope X C-phaseSlope X R) := hl
  have hcY := mul_le_mul_of_nonneg_right (show a≤b from min_le_right _ _) hy
  have hcV := mul_le_mul_of_nonneg_right (show a≤a₁/2 from min_le_left _ _) (mul_nonneg hv (sq_nonneg d))
  change (liftedAngle (phaseComplexPoint X R 0 (H t))).im-v*d*phaseSlope X R≤M*|H t|^3 at hU
  nlinarith [mul_le_mul_of_nonneg_left hL hv]

end
end LinIsing.ISO
