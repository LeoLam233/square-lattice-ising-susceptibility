import IsingCommon.UISDCEqualProofPeriods
import IsingCommon.ISOPositiveChart
import IsingCommon.ISOStokesLimit
import IsingCommon.ISOFiniteParticlePartition
import IsingCommon.ISOFiniteJetGerm
import IsingCommon.ISOGeometricFlux

/-! UISDC 1898–1907 and 1621–1649. Localize the contour deformation in a
box about a signed equality point. Its time vector is exactly zero on
every spatial face. The full physical holomorphic volume form therefore
has identical integrals on the two time slices. The unrotated core and
the untreated outer sheet are separated by a regular compact annulus. -/
namespace LinIsing.UISDC.Radial.Chart
noncomputable section
open Set Filter Complex Metric MeasureTheory Asymptotics
open ISO IsingBulk.AnisoF002.NegativeHT IsingBulk.AnisoF002.NegativeHT.Angular
open BoundaryJets.Appendix
open scoped Topology BigOperators
set_option maxHeartbeats 1000000

theorem fixed_sides_box_stokes {m : ℕ} {l r : ParameterBox m} (hlr : l≤r)
    {f : (Fin m→ℂ)→ℂ} {F : ParameterBox (m+1)→(Fin m→ℂ)}
    (hF : ContDiff ℝ 2 F)
    (hf : ∀ w∈Icc (Fin.cons 0 l) (Fin.cons 1 r),DifferentiableAt ℂ f (F w))
    (hside : ∀ (i : Fin m) (w : ParameterBox (m+1)),
      w i.succ=l i ∨ w i.succ=r i → fderiv ℝ F w (coordinateBasis 0)=0) :
    (∫ a in Icc l r,spatialVolume f F 1 a)=∫ a in Icc l r,spatialVolume f F 0 a := by
  let L : ParameterBox (m+1):=Fin.cons 0 l
  let U : ParameterBox (m+1):=Fin.cons 1 r
  have hlu : L≤U := by
    intro i
    cases i using Fin.cases with
    | zero => norm_num [L,U]
    | succ i => exact hlr i
  let V:=orientedFormFace (homotopyVolume f F)
  let face:=fun i : Fin (m+1) => Icc (L ∘ i.succAbove) (U ∘ i.succAbove)
  have side (i : Fin m) (w : ParameterBox (m+1)) (hw : w i.succ=l i ∨ w i.succ=r i) :
      V i.succ w=0 := by
    obtain ⟨j,hj⟩:=Fin.exists_succAbove_eq (Fin.succ_ne_zero i).symm
    have hzero : (physicalRealVolume f (F w))
        (fun j => fderiv ℝ F w (coordinateBasis (i.succ.succAbove j)))=0 :=
      (physicalRealVolume f (F w)).map_coord_zero j (by rw [hj];exact hside i w hw)
    change (-1:ℤ)^i.succ.val • (physicalRealVolume f (F w))
      (fun j => fderiv ℝ F w (coordinateBasis (i.succ.succAbove j)))=0
    rw [hzero,smul_zero]
  have sideInt (i : Fin m) :
      (∫ u in face i.succ,V i.succ (i.succ.insertNth (U i.succ) u))-
      (∫ u in face i.succ,V i.succ (i.succ.insertNth (L i.succ) u))=0 := by
    apply sub_eq_zero.mpr
    apply setIntegral_congr_fun measurableSet_Icc
    intro u _
    change V i.succ (i.succ.insertNth (U i.succ) u)=V i.succ (i.succ.insertNth (L i.succ) u)
    exact (side i _ (Or.inr (by simp [U]))).trans (side i _ (Or.inl (by simp [L]))).symm
  have h:=closed_form_box_boundary hlu
    (fun w hw => physical_pullback_differentiable (hf w hw) hF.contDiffAt)
    (fun w hw => by rw [physical_pullback_closed (hf w hw) hF.contDiffAt];rfl)
  change (∑ i,((∫ u in face i,V i (i.insertNth (U i) u))-
    (∫ u in face i,V i (i.insertNth (L i) u))))=0 at h
  rw [Fin.sum_univ_succ] at h
  simp only [sideInt,Finset.sum_const_zero,add_zero] at h
  have hface : face 0=Icc l r := by rfl
  rw [hface] at h
  have htail : Fin.tail (coordinateBasis (n:=m+1))=(fun i : Fin m => coordinateBasis i.succ) := rfl
  simpa only [V,orientedFormFace,Fin.val_zero,pow_zero,one_smul,Fin.insertNth_zero',
    Fin.removeNth_zero,htail,L,U,Fin.cons_zero,spatialVolume] using sub_eq_zero.mp h

def contourHeight {m : ℕ} (q R v : ℝ) (w : ParameterBox (m+1)) : ℝ :=
  v*(1-w 0*collisionCutoff q R (Fin.tail w))

def straightenedGraph {m : ℕ} (q R v : ℝ) (w : ParameterBox (m+1)) (i : Fin m) : ℂ :=
  (w i.succ:ℂ)+(contourHeight q R v w*(w i.succ-q):ℝ)*I

theorem straightened_smooth (m : ℕ) (q R v : ℝ) :
    ContDiff ℝ 2 (straightenedGraph (m:=m) q R v) := by
  have ht : ContDiff ℝ 2 (fun w : ParameterBox (m+1) => Fin.tail w) :=
    contDiff_pi.mpr fun i => contDiff_apply ℝ ℝ (i.succ : Fin (m+1))
  have hχ:=(collisionCutoff_smooth (d:=2) q R).comp ht
  have h : ContDiff ℝ 2 (contourHeight (m:=m) q R v) :=
    contDiff_const.mul (contDiff_const.sub ((contDiff_apply ℝ ℝ (0 : Fin (m+1))).mul hχ))
  apply contDiff_pi.mpr
  intro i
  let hi:=contDiff_apply (𝕜:=ℝ) (n:=2) (E:=ℝ) i.succ
  exact (Complex.ofRealCLM.contDiff.comp hi).add
    ((Complex.ofRealCLM.contDiff.comp (h.mul (hi.sub contDiff_const))).mul contDiff_const)

theorem straightened_time_derivative {m : ℕ} (q R v : ℝ) (w : ParameterBox (m+1))
    (hχ : collisionCutoff q R (Fin.tail w)=0) :
    fderiv ℝ (straightenedGraph q R v) w (coordinateBasis 0)=0 := by
  let e:=coordinateBasis (n:=m+1) 0
  let P:=fun t : ℝ => w+t•e
  have htail (t : ℝ) : Fin.tail (P t)=Fin.tail w := by
    funext i
    simp [P,e,Fin.tail,coordinateBasis]
  have hline : straightenedGraph q R v ∘ P=fun _ : ℝ => straightenedGraph q R v w := by
    funext t i
    change straightenedGraph q R v (P t) i=straightenedGraph q R v w i
    have hi : P t i.succ=w i.succ:=congrFun (htail t) i
    simp only [straightenedGraph,contourHeight,htail,hχ,mul_zero,sub_zero,mul_one,hi]
  have hP : HasDerivAt P e 0 := by simpa [P] using (((hasDerivAt_id (0:ℝ)).smul_const e).const_add w)
  have hd:=((straightened_smooth m q R v).differentiable (by norm_num) w).hasFDerivAt.comp_hasDerivAt_of_eq
    (0:ℝ) hP (by simp [P])
  change HasDerivAt (straightenedGraph q R v ∘ P) _ 0 at hd
  rw [hline] at hd
  exact hd.unique (hasDerivAt_const _ _)

theorem straightened_physical_point {m : ℕ} {x q : ℝ} {σ : Sign} (R v : ℝ)
    (hx : 0<x) (hx' : x<2) (hc : isCollision σ x (m+1) q)
    (w : ParameterBox (m+1)) (hs : chartRadius q (Fin.tail w)<endpointAngle x-|q|) :
    straightenedGraph q R v w=independentGraph σ x (contourHeight q R v w) (Fin.tail w) := by
  rw [←profileHomotopy_physical,exact_collision_homotopy hx hx' hc (by simpa only [Fin.tail_cons] using hs)]
  funext i
  simp only [straightenedGraph,affineCollisionHomotopy,Fin.cons_zero,Fin.cons_succ,Fin.tail]

theorem straightened_height_range {m : ℕ} {q R v : ℝ} {w : ParameterBox (m+1)}
    (hv : 0≤v) (ht : w 0∈Icc 0 1) : contourHeight q R v w∈Icc 0 v := by
  obtain ⟨ha,hb⟩:=collisionCutoff_range q R (Fin.tail w)
  have hlo:=mul_nonneg ht.1 ha
  have hhi : w 0*collisionCutoff q R (Fin.tail w)≤1 := (mul_le_mul_of_nonneg_right ht.2 ha).trans (by simpa only [one_mul] using hb)
  exact ⟨mul_nonneg hv (sub_nonneg.mpr hhi),by unfold contourHeight;nlinarith [mul_nonneg hv hlo]⟩

theorem genuine_straightened_box {m : ℕ} {x q : ℝ} {σ : Sign} (hx : 0<x) (hx' : x<2)
    (hc : isCollision σ x (m+1) q) (hno : ∀ θ,onGrid σ (m+1) θ → x≠1+Real.cos θ) :
    ∃ s>0,∀ᶠ R in 𝓝[>] (0:ℝ),∀ v∈Icc 0 s,∀ y∈Ioc 0 s,
      let l : ParameterBox m:=fun _ => q-2*R
      let r : ParameterBox m:=fun _ => q+2*R
      (∫ a in Icc l r,spatialVolume (sectionBulk σ (energyHeight x y)) (straightenedGraph q R v) 1 a)=
        ∫ a in Icc l r,spatialVolume (sectionBulk σ (energyHeight x y)) (straightenedGraph q R v) 0 a := by
  obtain ⟨s,hs,hreg⟩:=positive_section_graph_analytic (m:=m) σ hx hx' hno
  refine ⟨s,hs,?_⟩
  have hnear : ∀ᶠ a in 𝓝 (centerVector m q),chartRadius q a<endpointAngle x-|q| := by
    exact (chartRadius_continuous (m:=m) q).continuousAt (Iio_mem_nhds (by
      simpa only [chartRadius_center] using sub_pos.mpr hc.1))
  obtain ⟨δ,hδ,hball⟩:=Metric.eventually_nhds_iff.mp hnear
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith : 0<δ/3))] with R hR hsmall
  have hR0 : 0<R := hR
  have hRδ : R<δ/3 := hsmall
  intro v hv y hy l r
  apply fixed_sides_box_stokes (fun i => by dsimp [l,r];linarith) (straightened_smooth m q R v)
  · intro w hw
    have htime : w 0∈Icc 0 1 := ⟨hw.1 0,hw.2 0⟩
    have hcoord (i : Fin m) : |Fin.tail w i-q|≤2*R := by
      apply abs_le.mpr
      have h1:=hw.1 i.succ
      have h2:=hw.2 i.succ
      change q-2*R≤w i.succ at h1
      change w i.succ≤q+2*R at h2
      change -_≤w i.succ-q ∧ w i.succ-q≤_
      constructor <;> linarith
    have hn : dist (Fin.tail w) (centerVector m q)<δ := by
      rw [dist_eq_norm]
      exact ((pi_norm_le_iff_of_nonneg (by linarith : 0≤2*R)).mpr
        (fun i => by simpa only [Pi.sub_apply,centerVector,Real.norm_eq_abs] using hcoord i)).trans_lt (by linarith)
    rw [straightened_physical_point R v hx hx' hc w (hball hn)]
    have ht:=straightened_height_range (q:=q) (R:=R) hv.1 htime
    exact (hreg _ _ ⟨ht.1,ht.2.trans hv.2⟩ _ hy).differentiableAt
  · intro i w hw
    have hd : 2*R≤chartRadius q (Fin.tail w) := by
      have h:=coordinate_le_chartRadius q (Fin.tail w) i
      change |w i.succ-q|≤_ at h
      rcases hw with H|H
      · change w i.succ=q-2*R at H
        rw [H,show q-2*R-q=-(2*R) by ring,abs_neg,abs_of_nonneg (by linarith)] at h
        exact h
      · change w i.succ=q+2*R at H
        rw [H,add_sub_cancel_left,abs_of_nonneg (by linarith)] at h
        exact h
    exact straightened_time_derivative q R v w (collisionCutoff_outside hR0 (by linarith))

theorem core_and_outer_slices {m : ℕ} (q : ℝ) {R v : ℝ} (hR : 0<R) (a : ParameterBox m) :
    (chartRadius q a<R/2 → ∀ᶠ b in 𝓝 a,
      straightenedGraph q R v (Fin.cons 1 b)=fun i => (b i:ℂ)) ∧
    (R<chartRadius q a → ∀ᶠ b in 𝓝 a,
      straightenedGraph q R v (Fin.cons 1 b)=affineCollisionHomotopy q (Fin.cons v b)) := by
  constructor
  · intro h
    filter_upwards [(chartRadius_continuous q).continuousAt (Iio_mem_nhds h)] with b hb
    funext i
    simp [straightenedGraph,contourHeight,collisionCutoff_inside hR hb.le]
  · intro h
    filter_upwards [(chartRadius_continuous q).continuousAt (Ioi_mem_nhds h)] with b hb
    funext i
    simp [straightenedGraph,contourHeight,collisionCutoff_outside hR hb.le,affineCollisionHomotopy]

theorem tilt_norm_bounds {t M : ℝ} (ht : t∈Icc 0 M) :
    1≤‖1+(t:ℂ)*I‖ ∧ ‖1+(t:ℂ)*I‖≤1+M := by
  refine ⟨by simpa [Complex.add_re,Complex.mul_re] using Complex.abs_re_le_norm (1+(t:ℂ)*I),?_⟩
  apply (norm_add_le _ _).trans
  simpa [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1] using ht.2

theorem rotated_annulus_denominator {m : ℕ} {D : ℂ × zeroSumDisplacements (m+1)→ℂ}
    {d h : ℂ} (hh : h≠0) (M : ℝ) (hM : 0≤M)
    (herr : (fun p => D p-d*p.1-h*planeCollisionQuadratic m p.2)=O[𝓝 0] collisionRemainderWeight) :
    ∃ δ>0,∀ v : constrainedPlane m,0<‖v‖ → ‖v‖<δ → ∀ t∈Icc 0 M,
      D (0,(1+(t:ℂ)*I) • complexPlaneEmbedding v)≠0 := by
  obtain ⟨C,hC,hbound⟩:=herr.exists_pos
  obtain ⟨ρ,hρ,hρb⟩:=Metric.eventually_nhds_iff.mp hbound.bound
  let U:=1+M
  have hU : 0<U := by dsimp [U];linarith
  have hK : 0<C*U^3 := by positivity
  refine ⟨min (ρ/U) (‖h‖/(C*U^3)),lt_min (div_pos hρ hU) (div_pos (norm_pos_iff.mpr hh) hK),?_⟩
  intro v hv hδ t ht hz
  let L:=1+(t:ℂ)*I
  let W:=L • complexPlaneEmbedding v
  obtain ⟨hl,hu⟩:=tilt_norm_bounds ht
  have hW : ‖W‖≤U*‖v‖ := by
    change ‖L • complexPlaneEmbedding v‖≤_
    rw [norm_smul]
    exact mul_le_mul hu (complexPlaneEmbedding_norm_le v) (norm_nonneg _) hU.le
  have hw : dist ((0:ℂ),W) (0:ℂ × zeroSumDisplacements (m+1))<ρ := by
    rw [dist_zero_right,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
    exact hW.trans_lt (by linarith only [(lt_div_iff₀ hU).mp (hδ.trans_le (min_le_left _ _)),mul_comm U ‖v‖])
  have hb := hρb hw
  change D (0,W)=0 at hz
  change ‖D (0,W)-d*0-h*planeCollisionQuadratic m W‖≤C*‖collisionRemainderWeight (0,W)‖ at hb
  have he : ‖collisionRemainderWeight ((0:ℂ),W)‖=‖W‖^3 := by simp [collisionRemainderWeight]
  rw [he] at hb
  have hq : ‖planeCollisionQuadratic m W‖=‖L‖^2*‖v‖^2 := by
    dsimp only [W]
    rw [planeCollisionQuadratic_smul,complexPlaneEmbedding_quadratic,norm_mul,norm_pow]
    simp
  simp only [hz,mul_zero,sub_zero,zero_sub,norm_neg,norm_mul,hq] at hb
  have hfloor : 1≤‖L‖^2 := by nlinarith only [hl,sq_nonneg (‖L‖-1)]
  have hmain : ‖h‖*‖v‖^2≤‖h‖*(‖L‖^2*‖v‖^2) := by
    have H:=mul_le_mul_of_nonneg_right hfloor (sq_nonneg ‖v‖)
    simpa only [one_mul] using mul_le_mul_of_nonneg_left H (norm_nonneg h)
  have herr' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hW 3) hC.le
  have hstrict := mul_lt_mul_of_pos_right ((lt_div_iff₀ hK).mp (hδ.trans_le (min_le_right _ _)))
    (sq_pos_of_pos hv)
  nlinarith only [hmain.trans (hb.trans herr'),hstrict]

theorem true_annulus_sheet {m : ℕ} {x q : ℝ} {σ : Sign} (hx : 0<x) (hx' : x<2)
    (hc : isCollision σ x (m+1) q) (M : ℝ) (hM : 0≤M) :
    ∃ δ>0,∀ a : Fin m→ℝ,0<chartRadius q a → chartRadius q a<δ → ∀ t∈Icc 0 M,
      AnalyticAt ℂ (sectionJoint σ) ((x:ℂ),independentGraph σ x t a) := by
  let h:=I*(phaseCurvature x q:ℂ)/2
  have hh : h≠0 := by
    apply div_ne_zero (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr (phaseCurvature_neg hx hx' hc.1).ne))
    norm_num
  have hg:=complex_radial_denominator (1:ℂ) hx hx' hc
  have H : (fun w => denominatorD σ x q 1 w-(0:ℂ)*w.1-h*planeCollisionQuadratic m w.2)
      =O[𝓝 0] collisionRemainderWeight := by simpa only [inv_one,sub_self,mul_zero] using hg
  obtain ⟨d,hd,hden⟩:=rotated_annulus_denominator hh M hM H
  obtain ⟨r,hr,hlift⟩:=Metric.eventually_nhds_iff.mp (complex_collision_lift hx hx' hc 1)
  let U:=1+M
  have hU : 0<U := by dsimp [U];linarith
  refine ⟨min d (min (r/U) (endpointAngle x-|q|)),lt_min hd (lt_min (div_pos hr hU) (sub_pos.mpr hc.1)),?_⟩
  intro a ha hδ t ht
  let y:=a-centerVector m q
  let w:=independentChart m y
  let L:=1+(t:ℂ)*I
  let W:=L • complexPlaneEmbedding w
  have hw : ‖w‖=chartRadius q a := rfl
  have hW : ‖W‖≤U*‖w‖ := by
    change ‖L • complexPlaneEmbedding w‖≤_
    rw [norm_smul]
    exact mul_le_mul (tilt_norm_bounds ht).2 (complexPlaneEmbedding_norm_le w) (norm_nonneg _) hU.le
  have hrw : ‖W‖<r := hW.trans_lt (by
    have he:=(lt_div_iff₀ hU).mp ((hδ.trans_le (min_le_right _ _)).trans_le (min_le_left _ _))
    rw [hw,mul_comm]
    exact he)
  have hn := hden w (by rwa [hw]) (by rw [hw];exact hδ.trans_le (min_le_left _ _)) t ht
  have hd' : chartD σ x q 1 (0,(W:Fin (m+1)→ℂ))≠0 := by
    simpa [denominatorD,chartPoint,radialDisplacement,W,L] using hn
  have hl := hlift (show dist ((0:ℂ),(W:Fin (m+1)→ℂ)) (0:ChartParam (m+1))<r by
    rw [dist_zero_right,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
    exact hrw) hd'
  obtain ⟨k,hk⟩:=constrained_grid_winding hc.2.1
  have Hfull:=bulk_analytic_int_periods σ (lastWinding k) hl
  have hnear:=(hδ.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  have hZ:=complete_chart_section hx hx' hc hk hnear t
  have hwangle (i : Fin (m+1)) : (W:Fin (m+1)→ℂ) i=L*(independentAngles y i:ℂ) := rfl
  simp only [add_zero,one_mul,hwangle] at Hfull
  rw [←hZ] at Hfull
  change AnalyticAt ℂ (fun w : ℂ × (Fin m→ℂ) => liftedBulkDensity σ (w.1,complexSection σ w.2)) _
  exact Hfull.comp₂ analyticAt_fst ((complexSection_analytic σ _).comp analyticAt_snd)

end
end LinIsing.UISDC.Radial.Chart

/-! UISDC 1632–1654, 1898–1907. The outer ring in the straightened
local box is a compact, holomorphic error, including its actual graph
determinant. The weights of the genuine real core and annulus sum to one. -/
namespace LinIsing.UISDC.Radial.Chart
noncomputable section
open Set Filter Complex Metric MeasureTheory Asymptotics ISO
open scoped Topology BigOperators
set_option maxHeartbeats 1000000

def localBox (m : ℕ) (q R : ℝ) : Set (Fin m→ℝ) :=
  Icc (fun _ => q-2*R) (fun _ => q+2*R)

def annulusBox (m : ℕ) (q R : ℝ) : Set (Fin m→ℝ) :=
  localBox m q R ∩ {a | R/8≤chartRadius q a}

theorem small_collision_boxes (m : ℕ) (q : ℝ) {S : Set (Fin m→ℝ)}
    (hs : S∈𝓝 (centerVector m q)) :
    ∀ᶠ R in 𝓝[>] (0:ℝ),localBox m q R⊆S := by
  obtain ⟨δ,hδ,hd⟩:=Metric.mem_nhds_iff.mp hs
  filter_upwards [Ioo_mem_nhdsGT (show 0<δ/3 by linarith)] with R hR
  intro a ha
  apply hd
  rw [mem_ball,dist_eq_norm]
  apply lt_of_le_of_lt _ (by linarith only [hR.2,hδ] : 2*R<δ)
  apply (pi_norm_le_iff_of_nonneg (by linarith [hR.1] : 0≤2*R)).mpr
  intro i
  rw [Pi.sub_apply,centerVector,Real.norm_eq_abs]
  have hlo : q-2*R≤a i:=ha.1 i
  have hhi : a i≤q+2*R:=ha.2 i
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem annulusBox_compact (m : ℕ) (q R : ℝ) : IsCompact (annulusBox m q R) :=
  isCompact_Icc.inter_right (isClosed_le continuous_const (chartRadius_continuous q))

theorem fixed_spatial_volume {m : ℕ} {F G : ParameterBox (m+1)→(Fin m→ℂ)}
    {t s : ℝ} {a : Fin m→ℝ} (hF : DifferentiableAt ℝ F (Fin.cons t a))
    (hG : DifferentiableAt ℝ G (Fin.cons s a))
    (h : (fun b => F (Fin.cons t b))=ᶠ[𝓝 a] fun b => G (Fin.cons s b))
    (f : (Fin m→ℂ)→ℂ) : spatialVolume f F t a=spatialVolume f G s a := by
  let L : (Fin m→ℝ)→L[ℝ]ParameterBox (m+1):=
    (0:(Fin m→ℝ)→L[ℝ]ℝ).finCons (ContinuousLinearMap.id ℝ (Fin m→ℝ))
  have hder (v : ℝ) : HasFDerivAt (fun b : Fin m→ℝ => Fin.cons v b) L a :=
    (hasFDerivAt_const v a).finCons (hasFDerivAt_id a)
  have he:=h.fderiv_eq (𝕜:=ℝ)
  change fderiv ℝ (F ∘ (fun b : Fin m→ℝ => (Fin.cons t b : ParameterBox (m+1)))) a=
    fderiv ℝ (G ∘ (fun b : Fin m→ℝ => (Fin.cons s b : ParameterBox (m+1)))) a at he
  rw [(hF.hasFDerivAt.comp a (hder t)).fderiv,(hG.hasFDerivAt.comp a (hder s)).fderiv] at he
  have hL (j : Fin m) : L (coordinateBasis j)=coordinateBasis j.succ := by
    ext i
    cases i using Fin.cases with
    | zero => simp [L,coordinateBasis]
    | succ i => by_cases H : i=j <;> simp [L,coordinateBasis,H,Pi.single_eq_of_ne]
  have hval : F (Fin.cons t a)=G (Fin.cons s a):=h.self_of_nhds
  rw [spatialVolume_eq_product,spatialVolume_eq_product,hval]
  congr 2
  funext j
  have H:=congrArg (fun L : (Fin m→ℝ)→L[ℝ](Fin m→ℂ) => L (coordinateBasis j)) he
  simpa only [ContinuousLinearMap.comp_apply,hL] using H

def spatialJac {m : ℕ} (F : ParameterBox (m+1)→(Fin m→ℂ)) (t : ℝ) (a : Fin m→ℝ) :=
  (complexVolume m) (fun j => fderiv ℝ F (Fin.cons t a) (coordinateBasis j.succ))

theorem spatialJac_continuous {m : ℕ} {F : ParameterBox (m+1)→(Fin m→ℂ)}
    (hF : ContDiff ℝ 2 F) (t : ℝ) : Continuous (spatialJac F t) := by
  have hder:=hF.continuous_fderiv (by norm_num)
  have ht : Continuous (fun a : Fin m→ℝ => (Fin.cons t a : ParameterBox (m+1))) :=
    Continuous.finCons (A:=fun _ : Fin (m+1) => ℝ) (f:=fun _ : Fin m→ℝ => t) (g:=fun a : Fin m→ℝ => a) continuous_const continuous_id
  apply (complexVolume m).cont.comp
  exact continuous_pi fun j => (hder.comp ht).clm_apply continuous_const

def smoothBoxIntegral {m : ℕ} (σ : Sign) (F : ParameterBox (m+1)→(Fin m→ℂ)) (t : ℝ)
    (K : Set (Fin m→ℝ)) (w : (Fin m→ℝ)→ℝ) (E : ℂ) :=
  haarFactor (m+1)*∫ a in K,(w a:ℂ)*spatialVolume (sectionBulk σ E) F t a

theorem smooth_box_analytic {m : ℕ} {σ : Sign} {F : ParameterBox (m+1)→(Fin m→ℂ)}
    (hF : ContDiff ℝ 2 F) (t : ℝ) {K : Set (Fin m→ℝ)} (hK : IsCompact K)
    {w : (Fin m→ℝ)→ℝ} (hw : Continuous w) {E : ℂ}
    (hs : ∀ a∈K,AnalyticAt ℂ (sectionJoint σ) (E,F (Fin.cons t a))) :
    AnalyticAt ℂ (smoothBoxIntegral σ F t K w) E := by
  let J:=fun a : Fin m→ℝ => F (Fin.cons t a)
  let B:=fun a : Fin m→ℝ => (w a:ℂ)*spatialJac F t a
  have hJ : Continuous J := hF.continuous.comp (Continuous.finCons (A:=fun _ : Fin (m+1) => ℝ) (g:=fun a : Fin m→ℝ => a) continuous_const continuous_id)
  have hB : Continuous B := (continuous_ofReal.comp hw).mul (spatialJac_continuous hF t)
  have hk:=(continuous_const (y:=E)).prodMk hJ
  let T:=(fun a => (E,J a)) '' K
  have hT : IsCompact T := hK.image hk
  obtain ⟨δ,hδ,hsub⟩:=hT.exists_cthickening_subset_open (isOpen_analyticAt ℂ (sectionJoint σ))
    (by rintro _ ⟨a,ha,rfl⟩;exact hs a ha)
  obtain ⟨C,hC⟩:=hK.bddAbove_image hB.norm.continuousOn
  have hb : ∀ᵐ a ∂volume.restrict K,‖B a‖≤max 0 C := by
    filter_upwards [ae_restrict_mem (μ:=volume) hK.measurableSet] with a ha
    exact (hC ⟨a,ha,rfl⟩).trans (le_max_right _ _)
  have hA:=analytic_weighted_compact_graph hK hJ hB.aestronglyMeasurable (le_max_left 0 C) hb
    (show IsOpen (ball E δ) from isOpen_ball) (sectionJoint σ) (fun z hz a ha => hsub
      (mem_cthickening_of_dist_le (z,J a) (E,J a) δ T ⟨a,ha,rfl⟩ (by
        simpa only [Prod.dist_eq,dist_self,max_eq_left (dist_nonneg (x:=z) (y:=E))] using hz.le)))
  apply ((analyticAt_const (v:=haarFactor (m+1))).fun_mul (hA E (mem_ball_self hδ))).congr
  apply Eventually.of_forall
  intro z
  change haarFactor (m+1)*(∫ a in K,B a*sectionJoint σ (z,J a))=
    haarFactor (m+1)*(∫ a in K,(w a:ℂ)*spatialVolume (sectionBulk σ z) F t a)
  apply congrArg (fun V : ℂ => haarFactor (m+1)*V)
  apply setIntegral_congr_fun hK.measurableSet
  intro a _
  change B a*sectionJoint σ (z,J a)=(w a:ℂ)*spatialVolume (sectionBulk σ z) F t a
  rw [spatialVolume_eq_product]
  change (↑(w a)*spatialJac F t a)*sectionBulk σ z (J a)=↑(w a)*(sectionBulk σ z (J a)*spatialJac F t a)
  ring

def outerRing {m : ℕ} (σ : Sign) (q R v t : ℝ) :=
  smoothBoxIntegral σ (straightenedGraph (m:=m) q R v) t (annulusBox m q R)
    (fun a => 1-collisionCutoff q (R/4) a)

theorem genuine_annular_correction {m : ℕ} {x q : ℝ} {σ : Sign} (hx : 0<x) (hx' : x<2)
    (hc : isCollision σ x (m+1) q) {v : ℝ} (hv : 0≤v) :
    ∀ᶠ R in 𝓝[>] (0:ℝ),∀ t∈Icc (0:ℝ) 1,AnalyticAt ℂ (outerRing (m:=m) σ q R v t) (x:ℂ) := by
  obtain ⟨δ,hδ,hreg⟩:=true_annulus_sheet hx hx' hc v hv
  let r:=min δ (endpointAngle x-|q|)
  have hr : 0<r := lt_min hδ (sub_pos.mpr hc.1)
  have hN : {a : Fin m→ℝ | chartRadius q a<r}∈𝓝 (centerVector m q) :=
    (chartRadius_continuous q).continuousAt (Iio_mem_nhds (by simpa only [chartRadius_center] using hr))
  filter_upwards [small_collision_boxes m q hN,self_mem_nhdsWithin] with R hbox hR
  intro t ht
  apply smooth_box_analytic (straightened_smooth m q R v) t (annulusBox_compact _ _ _)
    (continuous_const.sub (collisionCutoff_smooth (d:=1) _ _).continuous)
  intro a ha
  have hsmall : chartRadius q a<r := hbox ha.1
  have hinner := hsmall.trans_le (min_le_right _ _)
  rw [straightened_physical_point R v hx hx' hc (Fin.cons t a) (by simpa only [Fin.tail_cons] using hinner),Fin.tail_cons]
  have hpos : 0<R:=hR
  have hle : R/8≤chartRadius q a:=ha.2
  exact hreg a (by linarith only [hpos,hle]) (hsmall.trans_le (min_le_left _ _)) _
    (straightened_height_range hv (by simpa only [Fin.cons_zero] using ht))

theorem outerRing_full_box {m : ℕ} (σ : Sign) (q : ℝ) {R : ℝ} (hR : 0<R) (v t : ℝ) (E : ℂ) :
    smoothBoxIntegral σ (straightenedGraph (m:=m) q R v) t (localBox m q R) (fun a => 1-collisionCutoff q (R/4) a) E=
      outerRing (m:=m) σ q R v t E := by
  unfold outerRing smoothBoxIntegral
  congr 1
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc inter_subset_left
  intro a ha
  have hs : chartRadius q a<R/8 := lt_of_not_ge (fun h => ha.2 ⟨ha.1,h⟩)
  have he:=collisionCutoff_inside (by linarith : 0<R/4) (show chartRadius q a≤(R/4)/2 by linarith)
  simp [he]

end
end LinIsing.UISDC.Radial.Chart

/-! UISDC 1632–1654, 1898–1907. Express the actual tilted collar
as the unrotated interior plus the two compact annular pullbacks. -/
namespace LinIsing.UISDC.Radial.Chart
noncomputable section
open Set Filter Complex Metric MeasureTheory Asymptotics ISO
open scoped Topology BigOperators
set_option maxHeartbeats 1000000

theorem core_slices_physical {m : ℕ} {x q : ℝ} {σ : Sign} (hx : 0<x) (hx' : x<2)
    (hc : isCollision σ x (m+1) q) (v : ℝ) :
    ∀ᶠ R in 𝓝[>] (0:ℝ),∀ t∈({0,1}:Finset ℝ),∀ E,
      smoothBoxIntegral σ (straightenedGraph (m:=m) q R v) t (localBox m q R)
        (collisionCutoff q (R/4)) E =
        regularGraphIntegral σ x ((1-t)*v) (ISO.angularCube m) (collisionCutoff q (R/4)) E := by
  obtain ⟨_,hπ⟩:=endpointAngle_range hx hx'
  have hqπ:=hc.1.trans hπ
  let d:=min ((Real.pi-|q|)/3) (endpointAngle x-|q|)
  have hd : 0<d:=lt_min (by linarith) (sub_pos.mpr hc.1)
  filter_upwards [Ioo_mem_nhdsGT hd] with R hR
  have hs : 0<R/4 := by linarith [hR.1]
  have hin : R/4<endpointAngle x-|q| := by linarith [hR.2.trans_le (min_le_right _ _),hR.1]
  have hbound : 2*R<Real.pi-|q| := by linarith [hR.2.trans_le (min_le_left _ _),hR.1]
  have hsub : localBox m q R⊆ISO.angularCube m := by
    intro a ha
    apply mem_univ_pi.mpr
    intro i
    have h₁:=ha.1 i
    have h₂:=ha.2 i
    change q-2*R≤a i at h₁
    change a i≤q+2*R at h₂
    exact ⟨by linarith [neg_abs_le q],by linarith [le_abs_self q]⟩
  have hsupp {a : Fin m→ℝ} (h : collisionCutoff q (R/4) a≠0) :
      chartRadius q a<R/4 := lt_of_not_ge fun he => h (collisionCutoff_outside hs he)
  have hmem {a : Fin m→ℝ} (h : chartRadius q a<R/4) : a∈localBox m q R := by
    have hb (i : Fin m) := abs_lt.mp ((coordinate_le_chartRadius q a i).trans_lt h)
    exact ⟨fun i => by have H:=(hb i).1;change q-2*R≤a i;linarith [hR.1],
      fun i => by have H:=(hb i).2;change a i≤q+2*R;linarith [hR.1]⟩
  intro t ht E
  let F:=straightenedGraph (m:=m) q R v
  let G:=affineCollisionHomotopy (m:=m) q
  let V : (Fin m→ℝ)→ℂ:=spatialVolume (sectionBulk σ E) (profileHomotopy σ (periodicContourProfile x)) ((1-t)*v)
  have hzero (a : Fin m→ℝ) (ha : a∈ISO.angularCube m \ localBox m q R) :
      (collisionCutoff q (R/4) a:ℂ)*V a=0 := by
    have ho : collisionCutoff q (R/4) a=0:=by_contra fun h => ha.2 (hmem (hsupp h))
    simp [ho]
  have hi : (∫ a in ISO.angularCube m,(collisionCutoff q (R/4) a:ℂ)*V a)=
      ∫ a in localBox m q R,(collisionCutoff q (R/4) a:ℂ)*V a :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ:=volume) (cube_compact m).measurableSet hsub hzero
  change haarFactor (m+1)*(∫ a in localBox m q R,(collisionCutoff q (R/4) a:ℂ)*spatialVolume (sectionBulk σ E) F t a)=
    haarFactor (m+1)*(∫ a in ISO.angularCube m,(collisionCutoff q (R/4) a:ℂ)*V a)
  rw [hi]
  apply congrArg (fun Z : ℂ => haarFactor (m+1)*Z)
  apply setIntegral_congr_fun measurableSet_Icc
  intro a _
  by_cases hχ : collisionCutoff q (R/4) a=0
  · simp [hχ]
  have hsmall:=hsupp hχ
  have hphysical:=exact_collision_homotopy_germ (w:=Fin.cons ((1-t)*v) a) hx hx' hc
    (by simpa only [Fin.tail_cons] using hsmall.trans hin)
  have heq : (fun b => F (Fin.cons t b))=ᶠ[𝓝 a] fun b => G (Fin.cons ((1-t)*v) b) := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl
    · apply Eventually.of_forall
      intro b
      funext i
      simp [F,G,straightenedGraph,contourHeight,affineCollisionHomotopy]
    · filter_upwards [(core_and_outer_slices (v:=v) q hR.1 a).1 (by linarith [hR.1])] with b hb
      refine hb.trans ?_
      funext i
      simp [G,affineCollisionHomotopy]
  have H:=fixed_spatial_volume ((straightened_smooth m q R v).differentiable (by norm_num) _)
    ((affineCollisionHomotopy_smooth (m:=m) q).differentiable (by norm_num) _) heq (sectionBulk σ E)
  apply congrArg ((collisionCutoff q (R/4) a:ℂ)*·)
  calc
    _ = spatialVolume (sectionBulk σ E) G ((1-t)*v) a := H
    _ = _ := by
      dsimp only [V,G]
      simp only [spatialVolume_eq_product,hphysical.self_of_nhds,hphysical.fderiv_eq]

theorem box_split {m : ℕ} (σ : Sign) {q R v t : ℝ} (E : ℂ) (hR : 0<R)
    (h : ∀ a∈localBox m q R,DifferentiableAt ℂ (sectionBulk σ E) (straightenedGraph q R v (Fin.cons t a))) :
    haarFactor (m+1)*(∫ a in localBox m q R,spatialVolume (sectionBulk σ E) (straightenedGraph q R v) t a)=
      smoothBoxIntegral σ (straightenedGraph q R v) t (localBox m q R) (collisionCutoff q (R/4)) E+
        outerRing (m:=m) σ q R v t E := by
  let V : (Fin m→ℝ)→ℂ:=spatialVolume (sectionBulk σ E) (straightenedGraph q R v) t
  have hV : ContinuousOn V (localBox m q R) := by
    intro a ha
    have H:=(physical_pullback_differentiable (h a ha) (straightened_smooth m q R v).contDiffAt).hasFDerivAt.continuousAlternatingMap_apply_const
      (fun i => coordinateBasis i.succ)
    have ht : Continuous (fun w : Fin m→ℝ => (Fin.cons t w : ParameterBox (m+1))) :=
      Continuous.finCons (A:=fun _ : Fin (m+1) => ℝ) (g:=fun a : Fin m→ℝ => a) continuous_const continuous_id
    exact (H.continuousAt.comp ht.continuousAt).continuousWithinAt
  have hχ:=continuous_ofReal.comp (collisionCutoff_smooth (m:=m) (d:=1) q (R/4)).continuous
  have hχ' := continuous_ofReal.comp ((continuous_const (y:=(1:ℝ))).sub (collisionCutoff_smooth (m:=m) (d:=1) q (R/4)).continuous)
  rw [←outerRing_full_box σ q hR v t E]
  unfold smoothBoxIntegral
  rw [←mul_add]
  let χ:=collisionCutoff (m:=m) q (R/4)
  have hfirst : IntegrableOn (fun a => (χ a:ℂ)*V a) (localBox m q R) volume :=
    (hχ.continuousOn.mul hV).integrableOn_compact isCompact_Icc
  have hsecond : IntegrableOn (fun a => ((1-χ a:ℝ):ℂ)*V a) (localBox m q R) volume :=
    (hχ'.continuousOn.mul hV).integrableOn_compact isCompact_Icc
  change haarFactor (m+1)*(∫ a in localBox m q R,V a)=haarFactor (m+1)*
    ((∫ a in localBox m q R,(χ a:ℂ)*V a)+∫ a in localBox m q R,((1-χ a:ℝ):ℂ)*V a)
  rw [←integral_add hfirst hsecond]
  apply congrArg (fun Z : ℂ => haarFactor (m+1)*Z)
  apply setIntegral_congr_fun measurableSet_Icc
  intro a _
  change V a=(collisionCutoff q (R/4) a:ℂ)*V a+((1-collisionCutoff q (R/4) a:ℝ):ℂ)*V a
  push_cast
  ring

theorem chart_deformation_on_axis {m : ℕ} {x q : ℝ} {σ : Sign} (hx : 0<x) (hx' : x<2)
    (hc : isCollision σ x (m+1) q) (hno : ∀ θ,onGrid σ (m+1) θ → x≠1+Real.cos θ) :
    ∀ᶠ v in 𝓝[>] (0:ℝ),∀ᶠ R in 𝓝[>] (0:ℝ),
      AnalyticAt ℂ (fun E => outerRing (m:=m) σ q R v 1 E-outerRing (m:=m) σ q R v 0 E) (x:ℂ) ∧
      ∀ᶠ y in 𝓝[>] (0:ℝ),
        let E:=energyHeight x y
        regularGraphIntegral σ x v (ISO.angularCube m) (collisionCutoff q (R/4)) E =
          regularGraphIntegral σ x 0 (ISO.angularCube m) (collisionCutoff q (R/4)) E+
            (outerRing (m:=m) σ q R v 1 E-outerRing (m:=m) σ q R v 0 E) := by
  obtain ⟨s,hs,hS⟩:=genuine_straightened_box hx hx' hc hno
  obtain ⟨s',hs',hG⟩:=positive_section_graph_analytic (m:=m) σ hx hx' hno
  let d:=min s s'
  have hd : 0<d:=lt_min hs hs'
  have hinner : {a : Fin m→ℝ | chartRadius q a<endpointAngle x-|q|}∈𝓝 (centerVector m q) :=
    (chartRadius_continuous q).continuousAt (Iio_mem_nhds (by simpa only [chartRadius_center] using sub_pos.mpr hc.1))
  filter_upwards [Ioo_mem_nhdsGT hd] with v hv
  have hvs:=hv.2.le.trans (min_le_left _ _)
  have hvs':=hv.2.le.trans (min_le_right _ _)
  filter_upwards [hS,core_slices_physical hx hx' hc v,genuine_annular_correction hx hx' hc hv.1.le,
    small_collision_boxes m q hinner,self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with R hst hc0 hann hbox hR
  refine ⟨(hann 1 ⟨zero_le_one,le_rfl⟩).sub (hann 0 ⟨le_rfl,zero_le_one⟩),?_⟩
  filter_upwards [Ioo_mem_nhdsGT hd] with y hy
  let E:=energyHeight x y
  have hsplit (t : ℝ) (ht : t∈Icc 0 1) := box_split (m:=m) σ (q:=q) (v:=v) (t:=t) E (show 0<R from hR)
    (fun a ha => by
      rw [straightened_physical_point R v hx hx' hc (Fin.cons t a) (by rw [Fin.tail_cons];exact hbox ha),Fin.tail_cons]
      have hH:=straightened_height_range (q:=q) (R:=R) (w:=Fin.cons t a) hv.1.le (by simpa only [Fin.cons_zero] using ht)
      exact (hG a _ ⟨hH.1,hH.2.trans hvs'⟩ y ⟨hy.1,hy.2.le.trans (min_le_right _ _)⟩).differentiableAt)
  have he:=congrArg (haarFactor (m+1)*·) (hst v ⟨hv.1.le,hvs⟩ y ⟨hy.1,hy.2.le.trans (min_le_left _ _)⟩)
  change haarFactor (m+1)*(∫ a in localBox m q R,spatialVolume (sectionBulk σ E) (straightenedGraph q R v) 1 a)=
    haarFactor (m+1)*(∫ a in localBox m q R,spatialVolume (sectionBulk σ E) (straightenedGraph q R v) 0 a) at he
  rw [hsplit 1 ⟨zero_le_one,le_rfl⟩,hsplit 0 ⟨le_rfl,zero_le_one⟩,
    hc0 1 (by simp) E,hc0 0 (by simp) E] at he
  simp only [sub_self,zero_mul,sub_zero,one_mul] at he
  linear_combination -he

end
end LinIsing.UISDC.Radial.Chart

/-! UISDC 1632–1654, 1898–1907. The analytic remainder and the
unrotated collision periods are identified with the original *signed*
finite-particle function on a whole upper half-disk, so the identity can
be differentiated after changing to the nonlinear radial parameter. -/
namespace LinIsing.UISDC.Radial.Chart
noncomputable section
open Set Filter Complex Metric MeasureTheory Asymptotics ISO
open scoped Topology BigOperators
set_option maxHeartbeats 1000000

theorem real_section_upper {m : ℕ} (σ : Sign) {E : ℂ} (hE : 0<E.im) (a : Fin m→ℝ) :
    AnalyticAt ℂ (sectionJoint σ) (E,fun i => (a i:ℂ)) := by
  let z:=complexSection σ (fun i => (a i:ℂ))
  let q:=constrainedAngles σ a
  have hz : z=(fun i => (q i:ℂ)) := by
    funext i
    cases i using Fin.lastCases with
    | cast i => simp only [z,q,complexSection,constrainedAngles,Fin.snoc_castSucc]
    | last => simp [z,q,complexSection,constrainedAngles]
  have him (i) : 0<(E-cos (z i)).im := by
    rw [hz]
    simpa only [←Complex.ofReal_cos,Complex.sub_im,Complex.ofReal_im,sub_zero] using hE
  have hU (i) : (E,z i)∈transferDomain := by
    let W:=E-cos (z i)
    have hG : sheetRoot=ᶠ[𝓝 W] diskRoot :=
      (continuousAt_const.eventually_lt continuous_im.continuousAt (him i)).mono (fun w h => sheetRoot_at_upper h)
    exact (diskRoot_analytic_offSegment (Or.inl (him i).ne')).congr hG.symm
  have hroot (i) : transferAt (E,z i)=angleRoot E (q i) := by
    unfold transferAt angleRoot
    rw [sheetRoot_at_upper (him i),hz]
  have hs : E.im≠0 ∨ 2 < |E.re| :=Or.inl hE.ne'
  have hu (i) : ‖transferAt (E,z i)‖<1 := by
    rw [hroot]
    simpa only [angleRoot,←Complex.ofReal_cos] using (diskRoot_spec (energy_angle_offSegment hs (q i))).2
  have hZ : liftedBulkDenominator σ (E,z)≠0 := by
    have h : ‖signValue σ*∏ i,transferAt (E,z i)‖<1 := by
      have hsg : ‖signValue σ‖=1:=by cases σ <;> simp [signValue]
      simp only [hroot,norm_mul,hsg,one_mul]
      exact coordinates_product_inside hs q
    intro H
    change 1-signValue σ*∏ i,transferAt (E,z i)=0 at H
    rw [←sub_eq_zero.mp H,norm_one] at h
    exact lt_irrefl _ h
  have hG:=liftedBulkDensity_analytic σ hU (fun i j => reciprocal_gap_in_disk (hu i) (hu j)) hZ
  change AnalyticAt ℂ (fun w : ℂ × (Fin m→ℂ) => liftedBulkDensity σ (w.1,complexSection σ w.2)) _
  exact hG.comp₂ analyticAt_fst ((complexSection_analytic σ _).comp analyticAt_snd)

theorem unrotated_core_upper {m : ℕ} (hm : 0<m) {x : ℝ} (hx : 0<x) (hx' : x<2)
    (σ : Sign) (q R : ℝ) :
    AnalyticOnNhd ℂ (regularGraphIntegral σ x 0 (ISO.angularCube m) (collisionCutoff q R)) openUpper := by
  let J:=(fun (a : Fin m→ℝ) i => (a i:ℂ))
  let B:=(fun (a : Fin m→ℝ) => (collisionCutoff q R a:ℂ))
  have hJ : Continuous J:=continuous_pi (fun i => continuous_ofReal.comp (continuous_apply i))
  have hB : Continuous B:=continuous_ofReal.comp (collisionCutoff_smooth (m:=m) (d:=1) q R).continuous
  have hb : ∀ᵐ a ∂volume.restrict (ISO.angularCube m),‖B a‖≤1 :=
    Eventually.of_forall (fun a => by
      obtain ⟨ha,hb⟩:=collisionCutoff_range q R a
      simpa only [B,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha] using hb)
  have hA:=analytic_weighted_compact_graph (cube_compact m) hJ hB.aestronglyMeasurable zero_le_one hb
    (isOpen_lt continuous_const continuous_im) (sectionJoint σ)
    (fun E hE a _ => real_section_upper σ hE a)
  intro E hE
  apply ((analyticAt_const (v:=haarFactor (m+1))).fun_mul (hA E hE)).congr
  apply Eventually.of_forall
  intro w
  change haarFactor (m+1)*(∫ a in ISO.angularCube m,B a*sectionJoint σ (w,J a))=
    haarFactor (m+1)*(∫ a in ISO.angularCube m,B a*spatialVolume (sectionBulk σ w) (profileHomotopy σ (periodicContourProfile x)) 0 a)
  apply congrArg (fun Z : ℂ => haarFactor (m+1)*Z)
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (s:=ISO.angularCube m) (physical_initial_section_ae hm σ hx hx' (sectionBulk σ w))] with a ha
  rw [ha]
  rfl

theorem scale_positive_radius (s : ℝ) (hs : 0<s) :
    Tendsto (fun R : ℝ => s*R) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have h : Continuous (fun R : ℝ => s*R) := continuous_const.mul continuous_id
    simpa only [mul_zero] using (h.tendsto 0).mono_left
      (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with R hR using mul_pos hs hR

theorem shifted_axis_tendsto : Tendsto (fun y : ℝ => (y:ℂ)*I) (𝓝[>] 0) (𝓝 0) := by
  have h : Continuous (fun y : ℝ => (y:ℂ)*I) := continuous_ofReal.mul continuous_const
  simpa only [ofReal_zero,zero_mul] using (h.tendsto 0).mono_left
      (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)

theorem finite_unrotated_periods {m : ℕ} (hm : 0<m) (σ : Sign) {x : ℝ} (hx : 0<x) (hx' : x<2)
    (hno : ∀ θ,onGrid σ (m+1) θ → x≠1+Real.cos θ) :
    ∀ᶠ R in 𝓝[>] (0:ℝ),∃ G : ℂ→ℂ,AnalyticAt ℂ G (x:ℂ) ∧
      (∀ᶠ η : ℂ in 𝓝[openUpper] 0,
        (fun z => particleCoefficient σ (m+1) ((x:ℂ)+z))=ᶠ[𝓝 η]
          fun z => G ((x:ℂ)+z)+∑ q∈collisionCenters σ x m,localChartIntegral m σ x q 1 R z) ∧
      ∀ᶠ η : ℂ in 𝓝[openUpper] 0,∀ q∈collisionCenters σ x m,AnalyticAt ℂ (localChartIntegral m σ x q 1 R) η := by
  let S:=collisionCenters σ x m
  obtain ⟨s,hs,hpart⟩:=finite_particle_cutoff_germ hm σ hx hx' hno
  obtain ⟨s',hs',hreg⟩:=physical_cutoff_complement hm σ hx hx' hno
  have hdef (q : ℝ) (hq : q∈S) := chart_deformation_on_axis hx hx' (collisionCenters_mem.mp hq) hno
  have hk:=(Filter.eventually_all_finset S).mpr hdef
  obtain ⟨v,hv,hvel⟩:=(hk.and (Ioo_mem_nhdsGT (lt_min hs hs'))).exists
  have hvs : v∈Ioc 0 s:=⟨hvel.1,hvel.2.le.trans (min_le_left _ _)⟩
  have hvs' : v∈Ioc 0 s':=⟨hvel.1,hvel.2.le.trans (min_le_right _ _)⟩
  have hi (u : ℝ) (q : ℝ) (hq : q∈S) := finite_chart_piece_identity hx hx' (collisionCenters_mem.mp hq) u
  have hRde (q : ℝ) (hq : q∈S) := (scale_positive_radius 4 (by norm_num)).eventually (hv q hq)
  filter_upwards [hpart v hvs,hreg v hvs',(Filter.eventually_all_finset S).mpr (hi v),
    (Filter.eventually_all_finset S).mpr (hi 0),(Filter.eventually_all_finset S).mpr hRde] with R hp hr htilt hreal hcorr
  let core:=fun q => regularGraphIntegral σ x 0 (ISO.angularCube m) (collisionCutoff q R)
  let tilt:=fun q => regularGraphIntegral σ x v (ISO.angularCube m) (collisionCutoff q R)
  let correction:=fun q E => outerRing (m:=m) σ q (4*R) v 1 E-outerRing (m:=m) σ q (4*R) v 0 E
  let reg:=regularGraphIntegral σ x v (ISO.angularCube m) (regularCutoff S R)
  let G:=fun E => reg E+∑ q∈S,correction q E
  obtain ⟨r,hr0,hreg0⟩:=hr
  have hGA : AnalyticAt ℂ G (x:ℂ):=(hreg0 _ (mem_ball_self hr0)).add
    (Finset.analyticAt_fun_sum _ (fun q hq => (hcorr q hq).1))
  have halign (q : ℝ) (hq : q∈S) : ∀ᶠ y in 𝓝[>] (0:ℝ),
      tilt q (energyHeight x y)=core q (energyHeight x y)+correction q (energyHeight x y) := by
    simpa only [show ∀ R : ℝ,4*R/4=R by intro R;ring,tilt,core,correction] using (hcorr q hq).2
  have localEq (L : ℝ) (q : ℝ) (H : ∃ ρ>0,∀ η∈ball (0:ℂ) ρ,
      regularGraphIntegral σ x L (ISO.angularCube m) (collisionCutoff q R) ((x:ℂ)+η)=
        localChartIntegral m σ x q (1+(L:ℂ)*I) R η) :
      ∀ᶠ η : ℂ in 𝓝 0,regularGraphIntegral σ x L (ISO.angularCube m) (collisionCutoff q R) ((x:ℂ)+η)=
        localChartIntegral m σ x q (1+(L:ℂ)*I) R η := by
    obtain ⟨ρ,hρ,H⟩:=H
    exact Filter.eventually_of_mem (ball_mem_nhds _ hρ) H
  have htl:=(Filter.eventually_all_finset S).mpr (fun q hq => localEq v q (htilt q hq))
  have hrl:=(Filter.eventually_all_finset S).mpr (fun q hq => localEq 0 q (hreal q hq))
  let f:=particleCoefficient σ (m+1)
  let F:=fun E => G E+∑ q∈S,core q E
  have ha : ∀ᶠ E in 𝓝 (x:ℂ),AnalyticAt ℂ G E:=hGA.eventually_analyticAt
  have haU : ∀ w∈openUpper,AnalyticAt ℂ (fun E => ∑ q∈S,core q E) w :=
    fun w hw => Finset.analyticAt_fun_sum _ (fun q _ => unrotated_core_upper hm hx hx' σ q R w hw)
  have hline : ∀ᶠ y in 𝓝[>] (0:ℝ),F (energyHeight x y)=f (energyHeight x y) := by
    filter_upwards [shifted_axis_tendsto.eventually hp,shifted_axis_tendsto.eventually htl,
      (Filter.eventually_all_finset S).mpr halign,self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with y hpy hty hcy hy
    let η:=(y:ℂ)*I
    have hpos : 0<η.im:=by simpa [η,Complex.mul_im] using hy
    have hsum : (∑ q∈S,localChartIntegral m σ x q (1+(v:ℂ)*I) R η)=
        ∑ q∈S,(core q (energyHeight x y)+correction q (energyHeight x y)) :=
      Finset.sum_congr rfl (fun q hq => (hty q hq).symm.trans (hcy q hq))
    change _=particleCoefficient σ (m+1) ((x:ℂ)+η)
    rw [hpy hpos,hsum,Finset.sum_add_distrib]
    dsimp only [F,G,reg,S,η,energyHeight]
    ring
  obtain ⟨δ,hδ,hline'⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp hline
  obtain ⟨u,hu,hau⟩:=Metric.eventually_nhds_iff.mp ha
  let d:=min δ u
  have hd : 0<d:=lt_min hδ hu
  have hAX : AnalyticOnNhd ℂ F (ball (x:ℂ) d ∩ openUpper) :=
    fun w hw => (hau (hw.1.trans_le (min_le_right _ _))).add (haU w hw.2)
  have hEU:=upper_axis_identity hd (physical_particle_slit_analytic (Nat.succ_pos m) σ) hAX
    (fun y hy => hline' ⟨hy.1,hy.2.trans_le (min_le_left _ _)⟩)
  have hzero : ∀ᶠ η : ℂ in 𝓝 0,0<η.im →
      (fun z => f ((x:ℂ)+z)) η=(fun z => G ((x:ℂ)+z)+∑ q∈S,localChartIntegral m σ x q 1 R z) η := by
    filter_upwards [ball_mem_nhds (0:ℂ) hd,hrl] with η hη hreal0
    intro hiη
    have huη : (x:ℂ)+η∈ball (x:ℂ) d ∩ openUpper := ⟨by simpa only [mem_ball,dist_eq_norm,add_sub_cancel_left,sub_zero] using hη,
      by simpa only [openUpper,mem_ofPred_eq,Complex.add_im,ofReal_im,zero_add] using hiη⟩
    change particleCoefficient σ (m+1) ((x:ℂ)+η)=_
    rw [←hEU huη]
    change G ((x:ℂ)+η)+(∑ q∈S,core q ((x:ℂ)+η))=_
    apply congrArg (fun W : ℂ => G ((x:ℂ)+η)+W)
    exact Finset.sum_congr rfl (fun q hq => by simpa [core] using hreal0 q hq)
  refine ⟨G,hGA,upper_local_equality hzero,?_⟩
  have hloc (q : ℝ) (hq : q∈S) := upper_local_equality (f:=fun z => core q ((x:ℂ)+z))
    (g:=localChartIntegral m σ x q 1 R) (hrl.mono (fun z hz _ => by simpa [core] using hz q hq))
  filter_upwards [(Filter.eventually_all_finset S).mpr hloc,self_mem_nhdsWithin (s:=openUpper)] with η hη hiη
  intro q hq
  have huη : (x:ℂ)+η∈openUpper := by simpa only [openUpper,mem_ofPred_eq,Complex.add_im,ofReal_im,zero_add] using hiη
  exact ((unrotated_core_upper hm hx hx' σ q R _ huη).comp (analyticAt_const.add analyticAt_id)).congr (hη q hq)

end
end LinIsing.UISDC.Radial.Chart

