import IsingCommon.UISDCPhysicalResidues
import IsingCommon.ISOSiteFourier

/-! Real-site summands in the published two-spin expansion. -/
noncomputable section
namespace LinIsing.UISDC.PhysicalResidues
open Complex Real Set MeasureTheory
open scoped Topology BigOperators

def realSitePair (x y q t : ℝ) : ℝ :=
  External.realB x y * Real.sin ((q-t)/2)^2 /
    Real.sinh ((External.gamma x y q+External.gamma x y t)/2)^2

def realSiteBase {n : ℕ} (x y : ℝ) (a : ℕ) (q : Fin n→ℝ) : ℝ :=
  (∏ i,1/Real.sinh (External.gamma x y (q i))) *
    (∏ i,∏ j∈Finset.univ.filter (i<·),realSitePair x y (q i) (q j)) *
    (∏ i,Real.exp (-External.gamma x y (q i)))^a

theorem real_gamma_continuous (phase : Phase) {x y : ℝ} (h : realPhase phase x y) :
    Continuous (External.gamma x y) := by
  apply Real.continuousOn_arcosh.comp_continuous
  · unfold External.realW
    fun_prop
  · exact fun q => (External.realW_gt_one phase h q).le

theorem real_site_continuous (phase : Phase) {x y : ℝ} (h : realPhase phase x y)
    (n a : ℕ) : Continuous (@realSiteBase n x y a) := by
  have hg (i : Fin n) : Continuous (fun q : Fin n→ℝ => External.gamma x y (q i)) :=
    (real_gamma_continuous phase h).comp (continuous_apply i)
  have hn (q : Fin n→ℝ) (i) : Real.sinh (External.gamma x y (q i))≠0 :=
    (Real.sinh_pos_iff.mpr (External.gamma_pos phase h _)).ne'
  have hpair (q : Fin n→ℝ) (i j) :
      Real.sinh ((External.gamma x y (q i)+External.gamma x y (q j))/2)^2≠0 :=
    pow_ne_zero _ (Real.sinh_pos_iff.mpr (half_pos (add_pos (External.gamma_pos phase h _) (External.gamma_pos phase h _)))).ne'
  have hb (i : Fin n) : Continuous (fun q : Fin n→ℝ => 1/Real.sinh (External.gamma x y (q i))) :=
    continuous_const.div (Real.continuous_sinh.comp (hg i)) (fun q => hn q i)
  have hp (i j : Fin n) : Continuous (fun q : Fin n→ℝ => realSitePair x y (q i) (q j)) := by
    unfold realSitePair
    exact (show Continuous (fun q : Fin n→ℝ => External.realB x y*Real.sin ((q i-q j)/2)^2) by fun_prop).div
      ((Real.continuous_sinh.comp (((hg i).add (hg j)).div_const 2)).pow 2) (fun q => hpair q i j)
  unfold realSiteBase
  exact ((continuous_finsetProd _ (fun i _ => hb i)).mul
    (continuous_finsetProd _ (fun i _ => continuous_finsetProd _ (fun j _ => hp i j)))).mul
    ((continuous_finsetProd _ (fun i _ => Real.continuous_exp.comp (hg i).neg)).pow a)

theorem real_site_neg {n : ℕ} (x y : ℝ) (a : ℕ) (q : Fin n→ℝ) :
    realSiteBase x y a (-q)=realSiteBase x y a q := by
  have hg (u : ℝ) : External.gamma x y (-u)=External.gamma x y u := by
    simp [External.gamma,External.realW]
  have hp (u v : ℝ) : realSitePair x y (-u) (-v)=realSitePair x y u v := by
    unfold realSitePair
    rw [hg,hg,show (-u- -v)/2= -((u-v)/2) by ring,Real.sin_neg,neg_sq]
  simp [realSiteBase,hp,hg]

theorem unit_inner_root (phase : Phase) {x y : ℝ} (h : realPhase phase x y) (q : ℝ) :
    innerRoot (realC x y) (External.realB x y) (ISO.anglePoint (q:ℂ))=
      Angular.root (angularEnergy ((x:ℂ),(y:ℂ)) q) := by
  obtain ⟨hx,hB,hC⟩ := physical_parameters phase h
  obtain ⟨r,hr⟩ := common_radius hB hC
  rw [inner_root_angular hB hr,External.real_angularEnergy]
  congr 1
  unfold realC realA realS External.realB External.realW
  push_cast
  ring

theorem outer_density_site {n : ℕ} (phase : Phase) {x y : ℝ} (h : realPhase phase x y)
    (a b : ℕ) (q : Fin n→ℝ) :
    outerDensity (realC x y) (External.realB x y) a b (fun i => ISO.siteCirclePoint 1 (q i))=
      (realSiteBase x y a q:ℂ)*ISO.anglePoint (ISO.fourierAngle (b:ℤ) q) := by
  let u := fun i => Angular.root (angularEnergy ((x:ℂ),(y:ℂ)) (q i))
  let v := fun i => Real.exp (-External.gamma x y (q i))
  have hp (i j) : filledPair (External.realB x y) (u i) (u j) (ISO.anglePoint (q i)) (ISO.anglePoint (q j)) =
      (realSitePair x y (q i) (q j):ℂ) := by
    rw [filled_pair_angular,External.published_pair phase h]
    unfold realSitePair
    push_cast
    ring
  have hu (i) : u i=(v i:ℂ) := External.published_root_is_angular phase h _
  have hb (i) : ISO.oneBody (u i)=((1/Real.sinh (External.gamma x y (q i)):ℝ):ℂ) :=
    External.published_oneBody phase h _
  unfold outerDensity
  simp only [ISO.siteCirclePoint,Complex.ofReal_one,one_mul,unit_inner_root phase h]
  change ISO.pairProduct (fun i j => filledPair _ (u i) (u j) _ _) *
    (∏ i,u i^a*(ISO.anglePoint (q i))^b*ISO.oneBody (u i))=_
  simp_rw [hp,hb,hu]
  rw [←ISO.angle_power_product]
  simp only [zpow_natCast]
  dsimp only [v]
  unfold realSiteBase
  push_cast
  rw [InteriorSite.pair_order]
  simp only [ISO.pairProduct,ManuscriptCauchy.unordered,Finset.prod_mul_distrib,Finset.prod_pow]
  ring

/-- Reflection of all n integration angles takes a real even density from
its complex character to precisely the cosine in ONGP. -/
theorem even_fourier_cosine {n : ℕ} (f : (Fin n→ℝ)→ℝ) (hf : Continuous f)
    (heven : ∀ q,f (-q)=f q) (b : ℤ) :
    (∫ q in ISO.angularCube n,(f q:ℂ)*ISO.anglePoint (ISO.fourierAngle b q)) =
      ((∫ q in angularCube n,f q*Real.cos (ISO.fourierAngle b q):ℝ):ℂ) := by
  let H := fun q : Fin n→ℝ => (f q:ℂ)*ISO.anglePoint (ISO.fourierAngle b q)
  have hH : Continuous H := by unfold H ISO.anglePoint ISO.fourierAngle;fun_prop
  have hsum (q : Fin n→ℝ) : H q+H (-q)=2*((f q:ℂ)*(Real.cos (ISO.fourierAngle b q):ℂ)) := by
    have hn : ISO.fourierAngle b (-q)= -ISO.fourierAngle b q := by simp [ISO.fourierAngle,Finset.sum_neg_distrib]
    have hp (t : ℂ) : ISO.anglePoint (-t)=(ISO.anglePoint t)⁻¹ := by simp [ISO.anglePoint,neg_mul,Complex.exp_neg]
    simp only [H,heven,hn,Complex.ofReal_neg,hp]
    rw [←mul_add,ISO.anglePoint_trace,←Complex.ofReal_cos]
    ring
  have hi : IntegrableOn H (ISO.angularCube n) volume := hH.continuousOn.integrableOn_compact (ISO.cube_compact n)
  have hi' : IntegrableOn (fun q => H (-q)) (ISO.angularCube n) volume := (hH.comp continuous_neg).continuousOn.integrableOn_compact (ISO.cube_compact n)
  have hh : 2*(∫ q in ISO.angularCube n,(f q:ℂ)*(Real.cos (ISO.fourierAngle b q):ℂ)) =
      2*(∫ q in ISO.angularCube n,H q) := by
    rw [←integral_const_mul]
    simp_rw [←hsum]
    rw [integral_add hi hi',ISO.angular_integral_neg,two_mul]
  rw [←mul_left_cancel₀ (by norm_num : (2:ℂ)≠0) hh]
  have hu : ISO.angularCube n=ManuscriptContours.angleBox n := by
    ext q
    simp only [ISO.angularCube,ManuscriptContours.angleBox,mem_pi,mem_univ,true_implies,mem_Icc,Pi.le_def]
    exact forall_and
  have hc : angularCube n=ᵐ[volume] ISO.angularCube n := by
    rw [hu]
    exact Measure.univ_pi_Ioc_ae_eq_Icc (μ:=fun _ : Fin n => (volume : Measure ℝ))
  rw [←setIntegral_congr_set hc]
  simp_rw [←Complex.ofReal_mul]
  exact integral_ofReal

theorem power_normalization (phase : Phase) {x y : ℝ} (h : realPhase phase x y) (n : ℕ) :
    p ((x:ℂ),(y:ℂ))^((n:ℂ)/2)*((realS x:ℂ)⁻¹)^n=
      ((External.realB x y^((n:ℝ)/2):ℝ):ℂ) := by
  have hx := (physical_parameters phase h).1
  have hy : 0<realS y := Real.sinh_pos_iff.mpr (by linarith [h.2.1])
  have hp : p ((x:ℂ),(y:ℂ))=((realS x*realS y:ℝ):ℂ) := by
    unfold p S T z w realS
    push_cast
    rfl
  have hpow : (realS x)^((n:ℝ)/2)*(realS x)^((n:ℝ)/2)=(realS x)^n := by
    rw [←Real.rpow_add hx,show (n:ℝ)/2+n/2=n by ring,Real.rpow_natCast]
  have hsb : (realS x)^((n:ℝ)/2)≠0 := (Real.rpow_pos_of_pos hx _).ne'
  have hscalar : (realS x*realS y)^((n:ℝ)/2)*((realS x)⁻¹)^n=(External.realB x y)^((n:ℝ)/2) := by
    change _=(realS y/realS x)^((n:ℝ)/2)
    rw [Real.div_rpow hy.le hx.le,Real.mul_rpow hx.le hy.le,inv_pow,←hpow]
    field_simp
  rw [hp,show (n:ℂ)/2=(((n:ℝ)/2:ℝ):ℂ) by push_cast; rfl,←Complex.ofReal_cpow (mul_pos hx hy).le]
  exact_mod_cast hscalar

/-- At every physical real coupling the double-circle J_n, multiplied by
p^(n/2), is the exact real site summand of ONGP for every lattice site. -/
theorem physical_real_site (phase : Phase) {x y : ℝ} (h : realPhase phase x y)
    (n : ℕ) (u : ℤ×ℤ) :
    p ((x:ℂ),(y:ℂ))^((n:ℂ)/2) *
      doubleSiteAt ((x:ℂ),(y:ℂ)) (circleRadius ((x:ℂ),(y:ℂ))) n u.1.natAbs u.2.natAbs =
      (External.publishedSiteParticle x y u n:ℂ) := by
  have he := real_site_unit_contour phase h n u.1.natAbs u.2.natAbs
  rw [he]
  unfold ISO.torusMean
  simp_rw [outer_density_site phase h]
  rw [even_fourier_cosine _ (real_site_continuous phase h _ _) (real_site_neg x y u.1.natAbs)]
  have hcos (t : ℝ) : Real.cos ((u.2.natAbs:ℝ)*t)=Real.cos ((u.2:ℝ)*t) := by
    rcases u with ⟨a,b⟩
    cases b with
    | ofNat k => simp
    | negSucc k =>
      simp only [Int.natAbs_negSucc, Nat.cast_succ, Int.cast_negSucc]
      rw [neg_mul,Real.cos_neg]
  unfold ISO.fourierAngle
  simp only [Int.cast_natCast,hcos]
  rw [show ∀ a b c d e : ℂ,a*(b*(c*d)*e)=(a*e)*(b*c)*d by intros;ring,power_normalization phase h]
  unfold External.publishedSiteParticle
  change _=(((External.realB x y)^((n:ℝ)/2)/((n.factorial:ℝ)*(2*Real.pi)^n)*
      (∫ q in angularCube n,realSiteBase x y u.1.natAbs q*Real.cos ((u.2:ℝ)*∑ i,q i)):ℝ):ℂ)
  push_cast
  ring

end LinIsing.UISDC.PhysicalResidues
