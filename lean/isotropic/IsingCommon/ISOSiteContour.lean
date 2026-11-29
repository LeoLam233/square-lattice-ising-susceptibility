import IsingCommon.ISOAffineStokes

/-! Cancel the shared vertical edges of the three physical graph
pieces. The two end faces cancel by genuine 2π-periodicity. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology Interval

def outerProfileSlope (x : ℝ) : ℝ := -endpointAngle x/(Real.pi-endpointAngle x)
def profileSlope (x r : ℝ) : ℝ :=
  if r< -endpointAngle x then outerProfileSlope x else if r<endpointAngle x then 1 else outerProfileSlope x

def graphVelocity (x v r : ℝ) : ℂ := pieceX (profileSlope x r) v
def graphVerticalSide (F : ℂ → ℂ) (x c r v : ℝ) : ℂ :=
  ∫ t in 0..v, (I*((contourProfile x r-c:ℝ):ℂ))*F (deformedAngle x r c t)

theorem contourProfile_left_line {x r : ℝ} (hx : 0<x) (h2 : x<2) (hr : r≤ -endpointAngle x) :
    contourProfile x r=outerProfileSlope x*Real.pi+outerProfileSlope x*r := by
  have h := contourProfile_right (r:=-r) hx h2 (by linarith)
  rw [contourProfile_odd] at h
  dsimp [outerProfileSlope]; linear_combination -h

theorem contourProfile_right_line {x r : ℝ} (hx : 0<x) (h2 : x<2) (hr : endpointAngle x≤r) :
    contourProfile x r= -outerProfileSlope x*Real.pi+outerProfileSlope x*r := by
  rw [contourProfile_right hx h2 hr]; dsimp [outerProfileSlope]; ring

private theorem stokes_on_profile_piece {F : ℂ → ℂ} {α β x c l u v : ℝ} (hlu : l≤u) (hv : 0≤v)
    (hp : ∀ r∈Icc l u, contourProfile x r=α+β*r)
    (hF : ∀ r∈Icc l u, ∀ t∈Icc 0 v, AnalyticAt ℂ F (deformedAngle x r c t)) :
    (∫ r in l..u, pieceX β v*F (deformedAngle x r c v))-(∫ r in l..u, F (r:ℂ))=
      graphVerticalSide F x c u v-graphVerticalSide F x c l v := by
  have hP (r : ℝ) (hr : r∈Icc l u) (t : ℝ) : pieceAngle (α-c) β ((r:ℂ),(t:ℂ))=deformedAngle x r c t := by
    simp only [pieceAngle,pieceD,deformedAngle,hp r hr,ofReal_mul,ofReal_sub,ofReal_add]; ring
  have hS := affine_graph_stokes F (α-c) β l u v hlu hv (fun r hr t ht => hP r hr t ▸ hF r hr t ht)
  have hk : (∫ r in l..u, pieceX β v*F (pieceAngle (α-c) β ((r:ℂ),(v:ℂ))))=
      ∫ r in l..u, pieceX β v*F (deformedAngle x r c v) := by
    apply intervalIntegral.integral_congr
    intro r hr; dsimp only; rw [hP r (by simpa [uIcc_of_le hlu] using hr) v]
  have hs (r : ℝ) (hr : r∈Icc l u) :
      (∫ t in 0..v, pieceT (α-c) β r*F (pieceAngle (α-c) β ((r:ℂ),(t:ℂ))))=graphVerticalSide F x c r v := by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only; rw [hP r hr t]
    congr 1; simp only [pieceT,pieceD,hp r hr,ofReal_sub,ofReal_add,ofReal_mul]; ring
  rw [hk,hs u ⟨hlu,le_rfl⟩,hs l ⟨le_rfl,hlu⟩] at hS
  exact hS

theorem physical_graph_line_integral {F : ℂ → ℂ} {x c v : ℝ} (hx : 0<x) (h2 : x<2) (hv : 0≤v)
    (hF : ∀ r∈Icc (-Real.pi) Real.pi, ∀ t∈Icc 0 v, AnalyticAt ℂ F (deformedAngle x r c t))
    (hperiod : Function.Periodic F ((2*Real.pi:ℝ):ℂ)) :
    (∫ r in (-Real.pi)..Real.pi, graphVelocity x v r*F (deformedAngle x r c v))=∫ r in (-Real.pi)..Real.pi, F (r:ℂ) := by
  let b := endpointAngle x
  let m := outerProfileSlope x
  let L := -Real.pi
  let U := Real.pi
  let T := fun r : ℝ => graphVelocity x v r*F (deformedAngle x r c v)
  let F₀ := fun r : ℝ => F (r:ℂ)
  have hb : 0<b := (endpointAngle_range hx h2).1
  have hbπ : b<U := (endpointAngle_range hx h2).2
  have hL : L≤ -b := neg_le_neg hbπ.le
  have hM : -b≤b := by linarith
  have hlft : Icc L (-b) ⊆ Icc L U := Icc_subset_Icc le_rfl (by linarith)
  have hmid : Icc (-b) b ⊆ Icc L U := Icc_subset_Icc hL hbπ.le
  have hrgt : Icc b U ⊆ Icc L U := Icc_subset_Icc (hL.trans hM) le_rfl
  have hcG : Continuous (fun r : ℝ => deformedAngle x r c v) := continuous_iff_continuousAt.mpr fun r => by
    have hF' : ContinuousAt (contourProfile x) r :=
      (contourProfile_joint_continuousAt hx h2).comp_of_eq (g:=fun t : ℝ × ℝ => contourProfile t.1 t.2)
        (f:=fun r : ℝ => (x,r)) (by fun_prop) rfl
    unfold deformedAngle; fun_prop (disch := assumption)
  have hc : ContinuousOn (fun r : ℝ => F (deformedAngle x r c v)) (Icc L U) :=
    fun r h => ((hF r h v ⟨hv,le_rfl⟩).continuousAt.comp (f:=fun r : ℝ => deformedAngle x r c v) (hcG.continuousAt)).continuousWithinAt
  have hc₀ : ContinuousOn F₀ (Icc L U) := by
    intro r hr
    have hA : AnalyticAt ℂ F (r:ℂ) := by simpa [deformedAngle] using hF r hr 0 ⟨le_rfl,hv⟩
    exact (hA.continuousAt.comp continuous_ofReal.continuousAt).continuousWithinAt
  have piece {l u α β : ℝ} (hlu : l≤u) (hsub : Icc l u ⊆ Icc L U)
      (hprof : ∀ r∈Icc l u, contourProfile x r=α+β*r) (hvel : ∀ r∈Ioo l u, profileSlope x r=β) :
      IntervalIntegrable T volume l u ∧ IntervalIntegrable F₀ volume l u ∧
      (∫ r in l..u,T r)-(∫ r in l..u,F₀ r)=graphVerticalSide F x c u v-graphVerticalSide F x c l v := by
    have hSt := stokes_on_profile_piece hlu hv hprof (fun r hr => hF r (hsub hr))
    let G := fun r : ℝ => pieceX β v * F (deformedAngle x r c v)
    have hgr : EqOn G T (uIoo l u) := by
      rw [uIoo_of_le hlu]
      intro r hr; change pieceX β v*_=pieceX (profileSlope x r) v*_; rw [hvel r hr]
    have hGC : IntervalIntegrable G volume l u := ContinuousOn.intervalIntegrable_of_Icc hlu (continuousOn_const.mul (hc.mono hsub))
    have he := intervalIntegral.integral_congr_uIoo (μ:=volume) hgr
    exact ⟨hGC.congr_uIoo hgr,(hc₀.mono hsub).intervalIntegrable_of_Icc hlu,by rw [←he]; exact hSt⟩
  obtain ⟨hTL,hFL,hSL⟩ := piece (α:=m*Real.pi) (β:=m) hL hlft (fun r h => contourProfile_left_line hx h2 h.2)
    (fun r h => by simp [profileSlope,show r< -endpointAngle x from h.2,m])
  obtain ⟨hTM,hFM,hSM⟩ := piece (α:=0) (β:=1) hM hmid
    (fun r h => by simpa using contourProfile_inner (x:=x) (abs_le.mpr h))
    (fun r h => by simp [profileSlope,show ¬r< -endpointAngle x from not_lt_of_ge h.1.le,show r<endpointAngle x from h.2])
  obtain ⟨hTR,hFR,hSR⟩ := piece (α:=-m*Real.pi) (β:=m) hbπ.le hrgt (fun r h => contourProfile_right_line hx h2 h.1)
    (fun r h => by simp [profileSlope,show ¬r<endpointAngle x from not_lt_of_ge h.1.le,m])
  have hSide : graphVerticalSide F x c U v=graphVerticalSide F x c L v := by
    apply intervalIntegral.integral_congr; intro t _
    obtain ⟨hneg,hpos⟩ := contourProfile_circle_endpoints hx h2
    change I*(((contourProfile x Real.pi-c:ℝ):ℂ))*F (deformedAngle x Real.pi c t)=I*(((contourProfile x (-Real.pi)-c:ℝ):ℂ))*F (deformedAngle x (-Real.pi) c t)
    rw [hneg,hpos]; congr 1
    have hφ : deformedAngle x Real.pi c t=deformedAngle x (-Real.pi) c t+((2*Real.pi:ℝ):ℂ) := by
      unfold deformedAngle; rw [hneg,hpos]; push_cast; ring
    rw [hφ,hperiod]
  change (∫ r in L..U,T r)=∫ r in L..U,F₀ r
  rw [←intervalIntegral.integral_add_adjacent_intervals (hTL.trans hTM) hTR,←intervalIntegral.integral_add_adjacent_intervals hTL hTM,
      ←intervalIntegral.integral_add_adjacent_intervals (hFL.trans hFM) hFR,←intervalIntegral.integral_add_adjacent_intervals hFL hFM]
  linear_combination hSL+hSM+hSR+hSide

end
end LinIsing.ISO
