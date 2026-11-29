import IsingCommon.UISDCComplexAngularSite
import IsingCommon.UISDCFaceSwap
import IsingCommon.ISOSiteFourier
import IsingCommon.UISDCManuscriptTransferCollar
import Mathlib.Analysis.Calculus.Deriv.Star

/-! Axis exchange and conjugation act on the same genuine lattice
susceptibility used on each side of the regular transverse faces. -/
namespace LinIsing.UISDC.EdgeSymmetry
noncomputable section
open Set Filter Complex MeasureTheory InteriorSite
open scoped Topology ComplexConjugate
set_option maxHeartbeats 800000

def reflect (K : Coupling) : Coupling := (conj K.1,conj K.2)

theorem reflected_args (K : Coupling) : z (reflect K)=conj (z K) ∧ w (reflect K)=conj (w K) := by
  simp [reflect,z,w,map_ofNat]

theorem reflected_data (K : Coupling) :
    S (reflect K)=conj (S K) ∧ T (reflect K)=conj (T K) ∧ A (reflect K)=conj (A K) ∧ p (reflect K)=conj (p K) := by
  obtain ⟨hz,hw⟩:=reflected_args K
  simp [p,S,T,A,hz,hw,Complex.sinh_conj,Complex.cosh_conj]

theorem reflected_domain (phase : Phase) (K : Coupling) : reflect K∈phaseDomain phase ↔ K∈phaseDomain phase := by
  obtain ⟨hz,hw⟩:=reflected_args K
  cases phase <;> simp only [phaseDomain,domainH,domainL,mem_ofPred_eq,hz,hw,conj_re,conj_im,abs_neg,Real.cos_neg]

theorem reflected_radius {K : Coupling} {r : ℝ} (h : safeRadius K r) : safeRadius (reflect K) r := by
  obtain ⟨hs,ht,ha,_⟩:=reflected_data K
  refine ⟨h.1,h.2.1,?_⟩
  intro v w hv hv' hw hw'
  have he:=h.2.2 (conj v) (conj w) (by simpa using hv) (by simpa using hv') (by simpa using hw) (by simpa using hw')
  have eq : dispersion (reflect K) v w=conj (dispersion K (conj v) (conj w)) := by
    simp [dispersion,ha,hs,ht,map_ofNat]
  rw [eq]
  exact (map_ne_zero_iff _ (RingHom.injective _)).mpr he

theorem reflected_circles (r q : ℝ) : circleValue r (-q)=conj (circleValue r q) := by
  unfold circleValue
  rw [map_mul,conj_ofReal,←Complex.exp_conj]
  congr 2
  simp [mul_comm]

theorem reflected_integrand (K : Coupling) (n a b : ℕ) (v w : Fin n→ℂ) :
    siteWeight (reflect K) n a b (fun i=>conj (v i)) (fun i=>conj (w i))=conj (siteWeight K n a b v w) := by
  obtain ⟨hs,ht,ha,_⟩:=reflected_data K
  simp [siteWeight,pairH,dispersion,ha,hs,ht,map_ofNat]

theorem original_angular_neg {n : ℕ} (f : (Fin n→ℝ)→ℂ) :
    (∫ q in angularCube n,f (-q))=∫ q in angularCube n,f q := by
  have he : angularCube n=ᵐ[volume] ISO.angularCube n := Noncollinear.angular_cube_ae n
  rw [setIntegral_congr_set he,setIntegral_congr_set he]
  exact ISO.angular_integral_neg f

theorem reflected_site (K : Coupling) (r : ℝ) (n a b : ℕ) :
    doubleSiteAt (reflect K) r n a b=conj (doubleSiteAt K r n a b) := by
  unfold doubleSiteAt
  simp only [map_div₀,map_mul,map_ofNat,conj_ofReal,map_pow,map_natCast,←integral_conj]
  congr 1
  rw [←original_angular_neg (fun q=>∫ y in angularCube n,siteWeight (reflect K) n a b (circleValue r ∘ q) (circleValue r ∘ y))]
  apply integral_congr_ae (Eventually.of_forall _)
  intro x
  rw [←original_angular_neg (fun q=>siteWeight (reflect K) n a b (circleValue r ∘ (-x)) (circleValue r ∘ q))]
  apply integral_congr_ae (Eventually.of_forall _)
  intro y
  simpa only [Function.comp_def,Pi.neg_apply,reflected_circles] using
    (reflected_integrand K n a b (fun i=>circleValue r (x i)) (fun i=>circleValue r (y i)))

theorem reflected_sites {K : Coupling} (hK : K∉spectrum) (n : ℕ) : fullSiteSum (reflect K) n=conj (fullSiteSum K n) := by
  have hr:=reflected_radius (SiteAnnulus.chosen_radius_safe hK)
  unfold fullSiteSum
  rw [Complex.conj_tsum]
  exact tsum_congr (fun u=>(double_site_independent (chosen_radius_of_safe hr) hr _ _ _).trans (reflected_site K _ _ _ _))

theorem reflected_prefix (phase : Phase) {K : Coupling} (hK : K∈phaseDomain phase) :
    globalPrefix phase (reflect K)=conj (globalPrefix phase K) := by
  have hd : Branches.radicand phase (reflect K)=conj (Branches.radicand phase K) := by
    cases phase <;> simp [Branches.radicand,(reflected_data K).2.2.2]
  have ha : (Branches.radicand phase K).arg≠Real.pi := by
    exact Complex.slitPlane_arg_ne_pi (Complex.mem_slitPlane_iff.mpr (Or.inl (Branches.radicand_in_right_halfplane phase hK)))
  have hpre (L : Coupling) : globalPrefix phase L=Branches.radicand phase L^(1/4:ℂ):=by cases phase <;> rfl
  rw [hpre,hpre]
  rw [hd,Complex.conj_cpow _ _ ha]
  simp [map_ofNat]

theorem reflected_susceptibility (phase : Phase) {K : Coupling} (hK : K∈phaseDomain phase) :
    susceptibility phase (reflect K)=conj (susceptibility phase K) := by
  unfold susceptibility
  rw [Complex.conj_tsum]
  apply tsum_congr
  intro k
  simp only [globalParticle,reflected_prefix phase hK,(reflected_data K).2.2.2,reflected_sites (phase_in_complement phase hK),map_mul,map_pow]

theorem swapped_sites {K : Coupling} (hK : K∉spectrum) (n : ℕ) : fullSiteSum K.swap n=fullSiteSum K n := by
  have hr:=SiteAnnulus.chosen_radius_safe hK
  let f:=fun u : ℤ×ℤ=>doubleSiteAt K (circleRadius K) n u.1.natAbs u.2.natAbs
  unfold fullSiteSum
  calc
    _=∑' u : ℤ×ℤ,f u.swap := tsum_congr fun u=>(double_site_independent (chosen_radius_of_safe (safe_swap hr)) (safe_swap hr) _ _ _).trans (double_site_swap hr n _ _)
    _=_ := (Equiv.prodComm ℤ ℤ).tsum_eq f

theorem swapped_susceptibility (phase : Phase) {K : Coupling} (hK : K∈phaseDomain phase) :
    susceptibility phase K.swap=susceptibility phase K := by
  have hp : p K.swap=p K:=mul_comm _ _
  have hpre : globalPrefix phase K.swap=globalPrefix phase K:=by cases phase <;> simp [globalPrefix,hp]
  unfold susceptibility
  exact tsum_congr (fun k=>by simp only [globalParticle,hpre,hp,swapped_sites (phase_in_complement phase hK)])

end
end LinIsing.UISDC.EdgeSymmetry
