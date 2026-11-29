import IsingCommon.UISDCPhysicalContours
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Joint complex differentiation of the physical site integral at a locally
fixed contour radius. Only angular denominators enter, including at ST=0. -/
noncomputable section
namespace LinIsing.UISDC.InteriorSite
open Complex Real Set Metric MeasureTheory Filter ManuscriptContours
open scoped Topology BigOperators

private abbrev CPair (n : ℕ) := (Fin n → ℂ) × (Fin n → ℂ)
private abbrev RPair (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ)

private def circles (n : ℕ) (r : ℝ) (y : RPair n) : CPair n :=
  (torusPoint (fun _ => r) y.1,torusPoint (fun _ => r) y.2)

private theorem circles_continuous (n : ℕ) (r : ℝ) : Continuous (circles n r) := by
  unfold circles torusPoint; fun_prop

private theorem circle_entries (n : ℕ) {r : ℝ} (hr : 0≤r) (y : RPair n) (i : Fin n) :
    ‖(circles n r y).1 i‖=r ∧ ‖(circles n r y).2 i‖=r := by
  simp [circles,torusPoint,circleMap_zero,abs_of_nonneg hr]

private def jointWeight (n a b : ℕ) (X : Coupling × CPair n) : ℂ :=
  siteWeight X.1 n a b X.2.1 X.2.2

private theorem physical_joint_kernel {n : ℕ} (a b : ℕ) {K : Coupling} {r : ℝ}
    (hs : safeRadius K r) (y : RPair n) :
    ContDiffAt ℂ 1 (jointWeight n a b) (K,circles n r y) := by
  have h₁ (i : Fin n) := (circle_entries n hs.1.le y i).1
  have h₂ (i : Fin n) := (circle_entries n hs.1.le y i).2
  have zv (i : Fin n) : (circles n r y).1 i ≠ 0 := norm_pos_iff.mp ((h₁ i).symm ▸ hs.1)
  have zw (i : Fin n) : (circles n r y).2 i ≠ 0 := norm_pos_iff.mp ((h₂ i).symm ▸ hs.1)
  have den (i : Fin n) : dispersion K ((circles n r y).1 i) ((circles n r y).2 i)≠0 :=
    hs.2.2 _ _ (h₁ i).ge ((h₁ i).le.trans hs.2.1.le) (h₂ i).ge ((h₂ i).le.trans hs.2.1.le)
  have gap {v w' : ℂ} (hv : ‖v‖=r) (hw : ‖w'‖=r) : 1-v*w'≠0 := by
    apply sub_ne_zero.mpr
    intro e
    have h := congrArg norm e
    rw [norm_one,norm_mul,hv,hw] at h
    nlinarith [mul_pos (sub_pos.mpr hs.2.1) (show 0<1+r by linarith [hs.1])]
  have gapv (i j : Fin n) := gap (h₁ i) (h₁ j)
  have gapw (i j : Fin n) := gap (h₂ i) (h₂ j)
  let P := (K,circles n r y)
  have v (i : Fin n) : ContDiffAt ℂ 1 (fun X : Coupling × CPair n => X.2.1 i) P := by fun_prop
  have w' (i : Fin n) : ContDiffAt ℂ 1 (fun X : Coupling × CPair n => X.2.2 i) P := by fun_prop
  have za : ContDiffAt ℂ 1 (fun X : Coupling × CPair n => z X.1) P := by unfold z; fun_prop
  have wa : ContDiffAt ℂ 1 (fun X : Coupling × CPair n => w X.1) P := by unfold w; fun_prop
  have hc : ContDiffAt ℂ 1 (fun X : Coupling × CPair n => A X.1) P := za.ccosh.mul wa.ccosh
  have hD (i : Fin n) : ContDiffAt ℂ 1
      (fun X : Coupling × CPair n => dispersion X.1 (X.2.1 i) (X.2.2 i)) P :=
    (hc.sub ((za.csinh.mul ((v i).add ((v i).inv (zv i)))).div_const 2)).sub
      ((wa.csinh.mul ((w' i).add ((w' i).inv (zw i)))).div_const 2)
  have hp (i j : Fin n) : ContDiffAt ℂ 1 (fun X : Coupling × CPair n =>
      pairH (X.2.1 i) (X.2.1 j) * pairH (X.2.2 i) (X.2.2 j)) P :=
    (((v i).sub (v j)).div (contDiffAt_const.sub ((v i).mul (v j))) (gapv i j)).mul
      (((w' i).sub (w' j)).div (contDiffAt_const.sub ((w' i).mul (w' j))) (gapw i j))
  have ht (i : Fin n) : ContDiffAt ℂ 1 (fun X : Coupling × CPair n =>
      (X.2.1 i)^a*(X.2.2 i)^b / dispersion X.1 (X.2.1 i) (X.2.2 i)) P :=
    (((v i).pow a).mul ((w' i).pow b)).div (hD i) (den i)
  exact (contDiffAt_prod (fun i _ => contDiffAt_prod (fun j _ => hp i j))).mul
    (contDiffAt_prod (fun i _ => ht i))

private def boxPair (n : ℕ) : Set (RPair n) := angleBox n ×ˢ angleBox n

private theorem compact_boxPair (n : ℕ) : IsCompact (boxPair n) :=
  isCompact_Icc.prod isCompact_Icc

private theorem integral_as_cycle {K : Coupling} {r : ℝ} (hs : safeRadius K r) (n a b : ℕ) :
    (∫ y in boxPair n,jointWeight n a b (K,circles n r y))=torusCycle K n a b r r := by
  let g := fun y : RPair n => jointWeight n a b (K,circles n r y)
  have hc : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (physical_joint_kernel a b hs y).continuousAt.comp (f:=fun y : RPair n => (K,circles n r y))
      (continuous_const.prodMk (circles_continuous n r)).continuousAt
  have hi := hc.continuousOn.integrableOn_compact (μ:=volume) (compact_boxPair n)
  rw [Measure.volume_eq_prod] at hi ⊢
  exact setIntegral_prod g hi

private theorem fixed_integral_differentiable {V : Set Coupling} (hV : IsOpen V) {r : ℝ}
    (hs : ∀ K∈V,safeRadius K r) (n a b : ℕ) {K : Coupling} (hK : K∈V) :
    DifferentiableAt ℂ (fun J : Coupling => ∫ y in boxPair n,jointWeight n a b (J,circles n r y)) K := by
  let G := jointWeight n a b
  let F := fun (J : Coupling) (y : RPair n) => G (J,circles n r y)
  let d := fun (J : Coupling) (y : RPair n) => (fderiv ℂ G (J,circles n r y)).comp
    (ContinuousLinearMap.inl ℂ Coupling (CPair n))
  let AJ := fun u : Coupling × RPair n => (u.1,circles n r u.2)
  have hAJ : Continuous AJ := continuous_fst.prodMk ((circles_continuous n r).comp continuous_snd)
  have hF {J : Coupling} (hJ : J∈V) : Continuous (F J) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (physical_joint_kernel a b (hs J hJ) y).continuousAt.comp (f:=fun y : RPair n => (J,circles n r y))
      (continuous_const.prodMk (circles_continuous n r)).continuousAt
  have hd (u : Coupling × RPair n) (hu : u.1∈V) : ContinuousAt (fun x : Coupling × RPair n => d x.1 x.2) u := by
    exact (((physical_joint_kernel a b (hs _ hu) u.2).continuousAt_fderiv one_ne_zero).comp
      (f:=AJ) hAJ.continuousAt).clm_comp continuousAt_const
  have hdiff {J : Coupling} (hJ : J∈V) (y : RPair n) : HasFDerivAt (fun U => F U y) (d J y) J := by
    change HasFDerivAt (G ∘ fun U => (U,circles n r y)) ((fderiv ℂ G (J,circles n r y)).comp (ContinuousLinearMap.inl ℂ Coupling (CPair n))) J
    exact ((physical_joint_kernel a b (hs J hJ) y).differentiableAt one_ne_zero).hasFDerivAt.comp J
      (hasFDerivAt_prodMk_left (𝕜:=ℂ) J (circles n r y))
  obtain ⟨t,ht,hsub⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hK)
  let P := closedBall K (t/2)
  have ht' : 0<t/2 := half_pos ht
  have hPV : P⊆V := (closedBall_subset_ball (by linarith : t/2<t)).trans hsub
  have hP : P∈𝓝 K := closedBall_mem_nhds K ht'
  let T := boxPair n
  have hT := compact_boxPair n
  have hPT : IsCompact (P ×ˢ T) := (isCompact_closedBall K (t/2)).prod hT
  obtain ⟨M,hM⟩ := hPT.exists_bound_of_continuousOn
    (show ContinuousOn (fun u : Coupling × RPair n => d u.1 u.2) (P ×ˢ T)
      from fun u hu => (hd u (hPV hu.1)).continuousWithinAt)
  have hm : ∀ᶠ J in 𝓝 K,AEStronglyMeasurable (F J) (volume.restrict T) :=
    Filter.eventually_of_mem (hV.mem_nhds hK) fun J hJ => (hF hJ).aestronglyMeasurable
  have hf : Integrable (F K) (volume.restrict T) := (hF hK).continuousOn.integrableOn_compact hT
  have hdK : Continuous (d K) := continuous_iff_continuousAt.mpr fun y =>
    (hd (K,y) hK).comp (f:=fun t : RPair n => (K,t)) (continuous_const.prodMk continuous_id).continuousAt
  have hbound : ∀ᵐ y ∂volume.restrict T,∀ J∈P,‖d J y‖≤M := by
    filter_upwards [ae_restrict_mem (μ:=volume) hT.measurableSet] with y hy
    exact fun J hJ => hM (J,y) ⟨hJ,hy⟩
  exact (hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜:=ℂ) (μ:=volume.restrict T) (F:=F) (F':=d)
    (bound:=fun _ => M) hP hm hf hdK.aestronglyMeasurable hbound (integrableOn_const hT.measure_ne_top)
    (Eventually.of_forall fun y J hJ => hdiff (hPV hJ) y)).differentiableAt

/-- The actual normalized physical site integral is jointly holomorphic in
both original coupling coordinates everywhere off the spectral set. -/
theorem chosen_site_differentiable {K : Coupling} (hK : K∉spectrum) (n a b : ℕ) :
    DifferentiableAt ℂ (fun J => doubleSiteAt J (circleRadius J) n a b) K := by
  obtain ⟨V,hV,hKV,r,hr,hr',c,hc,hgap⟩ := SiteAnnulus.common_annular_gap (isCompact_singleton (x:=K))
    (singleton_subset_iff.mpr hK)
  have hKV' : K∈V := hKV (mem_singleton K)
  have hs (J) (hJ : J∈V) : safeRadius J r :=
    ⟨hr,hr',fun v w' hv hv' hw hw' => norm_pos_iff.mp (hc.trans_le (hgap J hJ v w' hv hv' hw hw'))⟩
  let H := fun J : Coupling => ∫ y in boxPair n,jointWeight n a b (J,circles n r y)
  let d := (n.factorial:ℂ)*(2*(π:ℂ))^(2*n)
  have hH : DifferentiableAt ℂ H K := fixed_integral_differentiable hV hs n a b hKV'
  have hnorm : DifferentiableAt ℂ (fun J => H J/d) K := by
    simp only [div_eq_mul_inv]
    exact hH.mul (differentiableAt_const d⁻¹)
  apply hnorm.congr_of_eventuallyEq
  filter_upwards [hV.mem_nhds hKV'] with J hJ
  dsimp only [H,d]
  rw [double_site_independent (chosen_radius_of_safe (hs J hJ)) (hs J hJ),doubleSiteAt_eq_cycle,
    integral_as_cycle (hs J hJ)]

end LinIsing.UISDC.InteriorSite
