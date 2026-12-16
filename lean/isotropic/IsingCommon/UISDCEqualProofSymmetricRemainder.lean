import IsingCommon.UISDCEqualProofPeriods

/-! UISDC 1878–1887. The mixed quadratic energy-angle coefficient of
the actual dispersion denominator is a symmetric linear functional of
the angle vector and vanishes on the physical zero-sum hyperplane. -/
namespace LinIsing.UISDC.Radial.Chart
noncomputable section
open Set Filter Complex Metric Asymptotics
open IsingBulk.AnisoF002.NegativeHT IsingBulk.AnisoF002.NegativeHT.Angular
open BoundaryJets.Appendix
open scoped Topology BigOperators
set_option maxHeartbeats 1000000

theorem chart_permutation {n : ℕ} (σ : ISO.Sign) (x q : ℝ) (L z : ℂ)
    (w : Fin n→ℂ) (τ : Equiv.Perm (Fin n)) :
    ISO.chartD σ x q L (z,fun i => w (τ i))=ISO.chartD σ x q L (z,w) := by
  unfold ISO.chartD
  rw [Equiv.prod_comp τ (fun i => ISO.upperRoot ((x:ℂ)+z-cos ((q:ℂ)+L*w i)))]

theorem quadratic_coordinate_symmetry {n : ℕ} {σ : ISO.Sign} {x q : ℝ} {L : ℂ}
    {p : FormalMultilinearSeries ℂ (ISO.ChartParam n) ℂ}
    (hp : HasFPowerSeriesAt (ISO.chartD σ x q L) p 0) (z : ℂ) (i j : Fin n) :
    p 2 (fun _ => (z,Pi.single i 1))=p 2 (fun _ => (z,Pi.single j 1)) := by
  classical
  rw [ISO.ray_taylor_coeff hp,ISO.ray_taylor_coeff hp]
  congr 2
  funext a
  let τ:=Equiv.swap i j
  have hperm (k : Fin n) : (Pi.single j (1:ℂ) : Fin n→ℂ) (τ k)= (Pi.single i (1:ℂ) : Fin n→ℂ) k := by
    have hi : τ k=j ↔ k=i := by rw [←show τ i=j from Equiv.swap_apply_left _ _,τ.apply_eq_iff_eq]
    simp [Pi.single_apply,hi]
  have H:=chart_permutation σ x q L (a*z) (fun k => a*(Pi.single j (1:ℂ) : Fin n→ℂ) k) τ
  change ISO.chartD σ x q L (a*z,fun k => a*(Pi.single i 1 : Fin n→ℂ) k)=
    ISO.chartD σ x q L (a*z,fun k => a*(Pi.single j 1 : Fin n→ℂ) k)
  simpa only [hperm] using H

theorem quadratic_zero_sum_separation {m : ℕ} {σ : ISO.Sign} {x q : ℝ} {L : ℂ}
    {p : FormalMultilinearSeries ℂ (ISO.ChartParam (m+1)) ℂ}
    (hp : HasFPowerSeriesAt (ISO.chartD σ x q L) p 0) (z : ℂ)
    (w : Fin (m+1)→ℂ) (hw : ∑ i,w i=0) :
    p 2 (fun _ => (z,w))=p 2 (fun _ => (z,0))+p 2 (fun _ => (0,w)) := by
  classical
  let E:=ISO.ChartParam (m+1)
  let B : E→L[ℂ]E→L[ℂ]ℂ:=(continuousMultilinearCurryFin1 ℂ E ℂ).toContinuousLinearEquiv.toContinuousLinearMap.comp (p 2).curryLeft
  have hdiag (v : E) : B v v=p 2 (fun _ => v) := by
    change continuousMultilinearCurryFin1 ℂ E ℂ ((p 2).curryLeft v) v=_
    rw [continuousMultilinearCurryFin1_apply,Fin.snoc_zero,ContinuousMultilinearMap.curryLeft_apply]
    congr 1
    funext i
    cases i using Fin.cases <;> simp
  let e : E:=(z,0)
  let A:=ContinuousLinearMap.inr ℂ ℂ (Fin (m+1)→ℂ)
  let M:=((B e)+(B.flip e)).comp A
  have hpolar (u : Fin (m+1)→ℂ) :
      M u = p 2 (fun _ => (z,u))-p 2 (fun _ => (z,0))-p 2 (fun _ => (0,u)) := by
    have hv : (z,u)=e+A u := by change (z,u)=(z+0,0+u);simp
    rw [←hdiag,←hdiag,←hdiag,hv]
    change B e (A u)+B (A u) e=B (e+A u) (e+A u)-B e e-B (A u) (A u)
    simp only [map_add,add_apply]
    abel
  have hconst (i : Fin (m+1)) : M (Pi.single i 1)=M (Pi.single 0 1) := by
    rw [hpolar,hpolar,quadratic_coordinate_symmetry hp z i 0,quadratic_coordinate_symmetry hp 0 i 0]
  have hsum : ∑ i,w i • (Pi.single i 1 : Fin (m+1)→ℂ)=w := by
    funext j
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply]
  have hzero : M w=0 := by
    calc
      _=∑ i,w i • M (Pi.single i 1) := by conv_lhs => rw [←hsum]; simp only [map_sum,map_smul]
      _=∑ i,w i • M (Pi.single 0 1) := Finset.sum_congr rfl (fun i _ => congrArg (w i • ·) (hconst i))
      _=0 := by rw [←Finset.sum_smul,hw,zero_smul]
  rw [hpolar] at hzero
  linear_combination hzero

theorem joint_chart_remainder {m : ℕ} {σ : ISO.Sign} {x q : ℝ}
    {p : FormalMultilinearSeries ℂ (ISO.ChartParam (m+1)) ℂ}
    (hp : HasFPowerSeriesAt (ISO.chartD σ x q 1) p 0) :
    ∃ C>0,∀ᶠ y : ISO.ChartParam (m+1) in 𝓝 0, (∑ i,y.2 i)=0 →
      ‖ISO.chartD σ x q 1 y-ISO.chartD (n:=m+1) σ x q 1 0-p 1 (fun _ => y)-
        p 2 (fun _ => ((0:ℂ),y.2))‖≤C*(‖y.1‖^2+‖y.2‖^3) := by
  obtain ⟨M,hM,hT⟩:=isBigO_iff'.mp (hp.isBigO_sub_partialSum_pow 3)
  refine ⟨M+‖p 2‖,by positivity,?_⟩
  have hs : ∀ᶠ y : ISO.ChartParam (m+1) in 𝓝 0,‖y‖<1 :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const (by simp)
  filter_upwards [hT,hs] with y hTaylor hsmall hsum
  have hq:=quadratic_zero_sum_separation hp y.1 y.2 hsum
  have h3 : ‖y‖^3≤‖y.1‖^2+‖y.2‖^3 := by
    have hm : ‖y‖=max ‖y.1‖ ‖y.2‖:=rfl
    rcases le_total ‖y.1‖ ‖y.2‖ with h|h
    · rw [hm,max_eq_right h];linarith [sq_nonneg ‖y.1‖]
    · rw [hm,max_eq_left h] at hsmall ⊢
      nlinarith [mul_nonneg (sq_nonneg ‖y.1‖) (sub_nonneg.mpr hsmall.le),pow_nonneg (norm_nonneg y.2) 3]
  have he : ‖p 2 (fun _ => (y.1,(0:Fin (m+1)→ℂ)))‖≤‖p 2‖*‖y.1‖^2 := by
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Prod.norm_mk,norm_zero,
      max_eq_left (norm_nonneg _)] using (p 2).le_opNorm (fun _ => (y.1,(0:Fin (m+1)→ℂ)))
  have ht : ‖ISO.chartD σ x q 1 y-p.partialSum 3 y‖≤M*‖y‖^3 := by
    simpa only [zero_add,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg y) 3)] using hTaylor
  calc
    _=‖(ISO.chartD σ x q 1 y-p.partialSum 3 y)+p 2 (fun _ => (y.1,(0:Fin (m+1)→ℂ)))‖ := by
      congr 1
      simp only [FormalMultilinearSeries.partialSum,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,hp.coeff_zero]
      rw [show p 2 (fun _ => y)=_ from hq]
      ring
    _≤_ := (norm_add_le _ _).trans <| (add_le_add ht he).trans <| by
      nlinarith only [mul_le_mul_of_nonneg_left h3 hM.le,mul_nonneg (norm_nonneg (p 2)) (pow_nonneg (norm_nonneg y.2) 3)]

theorem complex_radial_remainder_separated {m : ℕ} {σ : ISO.Sign} {x q : ℝ} (ζ : ℂ)
    (hx : 0<x) (hx' : x<2) (hc : ISO.isCollision σ x (m+1) q) :
    let n:=m+1
    let d := -I*(n:ℂ)/(Real.sin (ISO.boundaryPhase x q):ℂ)
    let h := I*(ISO.phaseCurvature x q:ℂ)/2
    (fun p => denominatorD σ x q ζ p-d*(ζ-ζ⁻¹)*p.1-h*planeCollisionQuadratic m p.2)
      =O[𝓝 0] (fun p : ℂ × zeroSumDisplacements n => ‖p.1‖^2+‖p.2‖^3) := by
  intro n d h
  let F:=ISO.chartD (n:=n) σ x q 1
  obtain ⟨p,hp⟩:=ISO.chartD_analytic (n:=n) σ 1 hx hx' hc.1
  obtain ⟨C,hC,herr⟩:=joint_chart_remainder hp
  obtain ⟨K,hK,hdisp⟩:=radial_linear_bounds ζ
  have hD0 : F 0=0 := by
    simpa [F,ISO.chartD,ISO.collisionDenominatorOnAxis] using (ISO.collisionDenominator_axis_jet
      (Nat.zero_lt_succ m) hx hx' hc).1
  have hmap : Tendsto (chartPoint (n:=n) ζ) (𝓝 0) (𝓝 0) := by
    have h₀ : chartPoint (n:=n) ζ 0=0 := by simp [chartPoint,radialDisplacement]
    exact h₀ ▸ (chartPoint_analytic n ζ).continuousAt.tendsto
  have hlinear (w : ISO.ChartParam n) : p 1 (fun _ => w)=fderiv ℂ F 0 w := by
    rw [hp.fderiv_eq,continuousMultilinearCurryFin1_apply,Fin.snoc_zero]
  apply IsBigO.of_bound (C*(K^2+1)+‖d‖*K)
  have hfst : Tendsto (fun t : ℂ × zeroSumDisplacements n => t.1) (𝓝 0) (𝓝 0) :=
    continuous_fst.continuousAt.tendsto
  filter_upwards [hmap.eventually herr,hfst.eventually (ball_mem_nhds 0 (by norm_num : (0:ℝ)<1/2))] with t H ht
  let v := chartPoint ζ t
  obtain ⟨hc₁,hc₂⟩:=complex_tangent_taylor hp hx hx' hc t.2
  have hE := ISO.energy_taylor_coeff 1 hp (Nat.zero_lt_succ m) hx hx' hc v.1
  have he : p 1 (fun _ => v)=d*v.1 := by
    calc
      _ = fderiv ℂ F 0 v := hlinear v
      _ = fderiv ℂ F 0 ((v.1,(0:Fin n→ℂ))+(0,t.2.1)) := congrArg (fderiv ℂ F 0)
        (show v=(v.1,(0:Fin n→ℂ))+(0,t.2.1) by ext <;> simp [v,chartPoint])
      _ = _ := by rw [map_add,←hlinear,←hlinear,hE,hc₁,add_zero]
  have hq : p 2 (fun _ => ((0:ℂ),v.2))=h*planeCollisionQuadratic m t.2 := hc₂
  have hsum : ∑ i,v.2 i=0 := by
    have hs:=t.2.property
    change angleSum n t.2.1=0 at hs
    change ∑ i,t.2.1 i=0
    simpa only [angleSum_apply] using hs
  specialize H hsum
  have HH : ‖F v-d*v.1-h*planeCollisionQuadratic m t.2‖≤
      C*(‖v.1‖^2+‖t.2‖^3) := by
    change ‖F v-F 0-p 1 (fun _=>v)-p 2 (fun _=>(0,v.2))‖≤
      C*(‖v.1‖^2+‖t.2‖^3) at H
    rw [hD0,sub_zero,he,hq] at H
    exact H
  have hg := hdisp t.1 ht
  have hdz : ‖d*(v.1-(ζ-ζ⁻¹)*t.1)‖≤‖d‖*(K*‖t.1‖^2) := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hg.2 (norm_nonneg d)
  have hb := (norm_add_le (F v-d*v.1-h*planeCollisionQuadratic m t.2) (d*(v.1-(ζ-ζ⁻¹)*t.1))).trans
    (add_le_add HH hdz)
  have hz := pow_le_pow_left₀ (norm_nonneg _) hg.1 2
  have hR : 0≤‖t.1‖^2+‖t.2‖^3 := by positivity
  rw [show denominatorD σ x q ζ t-d*(ζ-ζ⁻¹)*t.1-h*planeCollisionQuadratic m t.2=
       (F v-d*v.1-h*planeCollisionQuadratic m t.2)+(d*(v.1-(ζ-ζ⁻¹)*t.1)) by change F v-_-_=_;ring,
      Real.norm_eq_abs,abs_of_nonneg hR]
  apply hb.trans
  change _≤(C*(K^2+1)+‖d‖*K)*(‖t.1‖^2+‖t.2‖^3)
  dsimp only [v,chartPoint]
  nlinarith only [mul_le_mul_of_nonneg_left hz hC.le,
    mul_nonneg hC.le (sq_nonneg ‖t.1‖),
    mul_nonneg (by positivity : 0≤C*K^2+‖d‖*K) (pow_nonneg (norm_nonneg t.2) 3)]

/-- The original radial display, also valid after complexifying the
angle space with the modulus of its holomorphic quadratic. -/
theorem manuscript_radial_remainder {m : ℕ} {σ : ISO.Sign} {x q : ℝ} (ζ : ℂ)
    (hx : 0<x) (hx' : x<2) (hc : ISO.isCollision σ x (m+1) q) :
    let n:=m+1
    let d := -I*(n:ℂ)/(Real.sin (ISO.boundaryPhase x q):ℂ)
    let h := I*(ISO.phaseCurvature x q:ℂ)/2
    (fun p => denominatorD σ x q ζ p-d*(ζ-ζ⁻¹)*p.1-h*planeCollisionQuadratic m p.2)
      =O[𝓝 0] (fun p : ℂ × zeroSumDisplacements n =>
        ‖p.1‖^2+‖p.1‖*‖planeCollisionQuadratic m p.2‖+‖p.2‖^3) := by
  intro n d h
  apply (complex_radial_remainder_separated ζ hx hx' hc).trans
  apply IsBigO.of_bound 1
  apply Eventually.of_forall
  intro p
  change ‖‖p.1‖^2+‖p.2‖^3‖≤1*‖‖p.1‖^2+‖p.1‖*‖planeCollisionQuadratic m p.2‖+‖p.2‖^3‖
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),one_mul]
  linarith [mul_nonneg (norm_nonneg p.1) (norm_nonneg (planeCollisionQuadratic m p.2))]

end
end LinIsing.UISDC.Radial.Chart
