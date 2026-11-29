import IsingCommon.UISDCResidueGeometry
import IsingCommon.ISODoubleResidues

/-! Compute all N true simple inner poles of the anisotropic two-contour
site integral, fill the outer pairs, and expand the N outer circles. -/
noncomputable section
namespace LinIsing.UISDC.PhysicalResidues
open Complex Real Set MeasureTheory Metric
open scoped Topology BigOperators

def outerDensity {n : ℕ} (C B : ℂ) (a b : ℕ) (w : Fin n→ℂ) : ℂ :=
  let u := fun i => innerRoot C B (w i)
  ISO.pairProduct (fun i j => filledPair B (u i) (u j) (w i) (w j))*
    ∏ i,u i^a*w i^b*ISO.oneBody (u i)

theorem outer_analytic {n : ℕ} {C B r : ℝ} (hB : 0<B) (hr : annularGap C B r)
    (a b : ℕ) (w : Fin n→ℂ) (hw : w∈ISO.closedPolyannulus n r 1) :
    AnalyticAt ℂ (outerDensity C B a b) w := by
  let U := fun (i : Fin n) (v : Fin n→ℂ) => innerRoot C B (v i)
  have hv (i : Fin n) : AnalyticAt ℂ (fun v : Fin n→ℂ => v i) w :=
    (ContinuousLinearMap.proj i : (Fin n→ℂ) →L[ℂ] ℂ).analyticAt w
  have hu (i) : AnalyticAt ℂ (U i) w := (inner_root_analytic hB hr (hw i).1 (hw i).2).comp (f:=fun v : Fin n→ℂ => v i) (hv i)
  have hgap (i j) : 1-U i w*U j w≠0 :=
    ISO.reciprocal_gap_in_disk ((annulus_root_inside hB hr (hw i).1 (hw i).2).2.2.trans hr.2.1)
      ((annulus_root_inside hB hr (hw j).1 (hw j).2).2.2.trans hr.2.1)
  have hz (i) : w i≠0 := norm_pos_iff.mp (hr.1.trans_le (hw i).1)
  unfold outerDensity ISO.pairProduct
  apply AnalyticAt.mul
  · apply Finset.analyticAt_fun_prod
    intro j _
    apply Finset.analyticAt_fun_prod
    intro i _
    let k : Fin n := ⟨i.val,i.isLt.trans j.isLt⟩
    exact filled_pair_analytic B (hu k) (hu j) (hv k) (hv j) (hz k) (hz j) (hgap k j)
  · apply Finset.analyticAt_fun_prod
    intro i _
    exact (((hu i).pow a).mul ((hv i).pow b)).mul
      ((analyticAt_const.mul (hu i)).div (analyticAt_const.sub ((hu i).pow 2)) (by simpa only [pow_two] using hgap i i))

private theorem site_spectator_form {x y : ℝ} (hx : 0<realS x) (n a b : ℕ) (v w : Fin n→ℂ) :
    siteWeight ((x:ℂ),(y:ℂ)) n a b v w=
      (ISO.siteDoubleSpectator b w v*∏ i,v i^a/ISO.reciprocalEnergy
        (transferW (realC x y) (External.realB x y) (w i)) (v i))*((realS x:ℂ)⁻¹)^n := by
  have hterm (i : Fin n) : (v i)^a*(w i)^b/dispersion ((x:ℂ),(y:ℂ)) (v i) (w i)=
      ((w i)^b*((v i)^a/ISO.reciprocalEnergy (transferW (realC x y) (External.realB x y) (w i)) (v i)))*(realS x:ℂ)⁻¹ := by
    rw [dispersion_normalized hx]
    simp only [ISO.reciprocalEnergy,ISO.spectralTrace,div_eq_mul_inv,mul_inv_rev]
    ring
  unfold siteWeight
  rw [InteriorSite.pair_order]
  change ISO.pairProduct (fun i j => ISO.pairH (v i) (v j)*ISO.pairH (w i) (w j))*_=_
  rw [ISO.pairProduct_mul]
  simp_rw [hterm]
  simp only [ISO.siteDoubleSpectator,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  ring

/-- On the initial inner/outer radius, the residue of each one-body factor
is u_i^a / (S sinh γ_i). This is an actual equality of the normalized inner
N-torus integral with the analytically filled outer density. -/
theorem physical_inner_residues {x y r : ℝ} (hx : 0<realS x) (hB : 0<External.realB x y)
    (hr : annularGap (realC x y) (External.realB x y) r) (n a b : ℕ) (w : Fin n→ℂ) (hw : ∀ i,‖w i‖=r) :
    ISO.torusMean r (fun v => siteWeight ((x:ℂ),(y:ℂ)) n a b v w)=
      outerDensity (realC x y) (External.realB x y) a b w*((realS x:ℂ)⁻¹)^n := by
  let B := External.realB x y
  let C := realC x y
  let W := fun i => transferW C B (w i)
  let u := fun i => innerRoot C B (w i)
  have hu (i) := (annulus_root_inside hB hr (hw i).ge ((hw i).le.trans hr.2.1.le)).2
  simp_rw [site_spectator_form hx]
  rw [ISO.torusMean_mul_right,ISO.torus_physical_residues hr.1 hr.2.1.le a n W u
    (fun i => (hu i).1) (fun i => (hu i).2) _ (ISO.doubleSpectator_analytic b w hr.2.1)]
  have hp (i j) : filledPair B (u i) (u j) (w i) (w j)=ISO.pairH (u i) (u j)*ISO.pairH (w i) (w j) := by
    rw [weighted_pair_factor (hu i).1 (hu j).1 (norm_pos_iff.mp ((hw i).symm ▸ hr.1))
      (norm_pos_iff.mp ((hw j).symm ▸ hr.1))
      (ISO.reciprocal_gap_in_disk ((hu i).2.trans hr.2.1) ((hu j).2.trans hr.2.1))
      (ISO.reciprocal_gap_in_disk ((hw i).le.trans_lt hr.2.1) ((hw j).le.trans_lt hr.2.1))]
    exact mul_comm _ _
  unfold ISO.siteDoubleSpectator outerDensity
  change _=(ISO.pairProduct (fun i j => filledPair B (u i) (u j) (w i) (w j))*∏ i,u i^a*w i^b*ISO.oneBody (u i))*_
  simp_rw [hp]
  rw [ISO.pairProduct_mul]
  simp only [Finset.prod_mul_distrib]
  ring

private theorem iso_cube (n : ℕ) : ISO.angularCube n=ManuscriptContours.angleBox n := by
  ext q
  simp only [ISO.angularCube,ManuscriptContours.angleBox,mem_pi,mem_univ,true_implies,mem_Icc,Pi.le_def]
  exact forall_and

private theorem point (r t : ℝ) : ISO.siteCirclePoint r t=circleMap 0 r t := by
  simp only [ISO.siteCirclePoint,ISO.anglePoint,circleMap_zero]

private theorem double_site_inner_first {K : Coupling} {r : ℝ} (hr : safeRadius K r) (n a b : ℕ) :
    doubleSiteAt K r n a b=(n.factorial:ℂ)⁻¹*
      ISO.torusMean r (fun w => ISO.torusMean r (fun v => siteWeight K n a b v w)) := by
  rw [←InteriorSite.double_site_swap hr,InteriorSite.doubleSiteAt_eq_cycle]
  unfold InteriorSite.torusCycle ISO.torusMean
  simp_rw [InteriorSite.site_weight_swap,iso_cube,point]
  unfold ManuscriptContours.torusPoint
  rw [integral_const_mul]
  rw [show 2*n=n+n by omega,pow_add]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

/-- Original double-circle contour equals the actual unit-torus expression
with the regularized pairs at every angle, even w_i w_j=1. -/
theorem real_site_unit_contour (phase : Phase) {x y : ℝ} (h : realPhase phase x y) (n a b : ℕ) :
    doubleSiteAt ((x:ℂ),(y:ℂ)) (circleRadius ((x:ℂ),(y:ℂ))) n a b=
      (n.factorial:ℂ)⁻¹ * ISO.torusMean (n:=n) 1 (outerDensity (realC x y) (External.realB x y) a b) *
        ((realS x:ℂ)⁻¹)^n := by
  obtain ⟨hx,hB,hC⟩ := physical_parameters phase h
  obtain ⟨r,hr⟩ := common_radius hB hC
  have hs := physical_safe_radius hx hB hr
  rw [InteriorSite.double_site_independent (InteriorSite.chosen_radius_of_safe hs) hs,double_site_inner_first hs]
  let G := @outerDensity n (realC x y) (External.realB x y) a b
  have houter := ISO.torusMean_annular hr.1 hr.2.1.le n G (fun w hw => outer_analytic hB hr a b w hw)
  change _=(n.factorial:ℂ)⁻¹*ISO.torusMean 1 G*((realS x:ℂ)⁻¹)^n
  rw [houter,mul_assoc,←ISO.torusMean_mul_right]
  congr 1
  unfold ISO.torusMean
  congr 1
  apply integral_congr_ae (Filter.Eventually.of_forall _)
  intro t
  exact physical_inner_residues hx hB hr n a b _ (fun _ => ISO.norm_siteCirclePoint hr.1.le _)

end LinIsing.UISDC.PhysicalResidues
