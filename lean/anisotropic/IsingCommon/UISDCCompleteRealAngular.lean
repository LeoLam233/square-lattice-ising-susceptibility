import IsingCommon.UISDCRealLatticeSum

/-! On the real physical branch the density at total angle zero is the
literal (N−1)-fold coefficient, including B^(N²/2) and its physical logarithm. -/
noncomputable section
namespace LinIsing.UISDC.RealLattice
open Complex Real Set MeasureTheory PhysicalResidues
open scoped BigOperators Topology

def actualBase {n : ℕ} (K : Coupling) (q : Fin n→ℝ) : ℂ :=
  let u := fun i => Angular.root (angularEnergy K (q i))
  (∏ i,Angular.oneBody (u i)) *
    ∏ i,∏ j∈Finset.univ.filter (i<·),Angular.pair (q i) (q j) (u i) (u j)

theorem real_base_anisotropy {n : ℕ} (phase : Phase) {x y : ℝ} (h : realPhase phase x y)
    (q : Fin n→ℝ) : (realSiteBase x y 0 q:ℂ)=
      (External.realB x y:ℂ)^ISO.pairCount n*actualBase ((x:ℂ),(y:ℂ)) q := by
  let B : ℂ := External.realB x y
  let u := fun i => Angular.root (angularEnergy ((x:ℂ),(y:ℂ)) (q i))
  let pair := fun i j => Angular.pair (q i) (q j) (u i) (u j)
  have hp (i j) : (realSitePair x y (q i) (q j):ℂ)=B*pair i j := by
    dsimp only [B,pair,u]
    rw [External.published_pair phase h]
    unfold realSitePair
    push_cast
    ring
  have hz (i) : ((1/Real.sinh (External.gamma x y (q i)):ℝ):ℂ)=Angular.oneBody (u i) :=
    (External.published_oneBody phase h _).symm
  change (↑(realSiteBase x y 0 q):ℂ)=B^ISO.pairCount n*((∏ i,Angular.oneBody (u i))*_)
  unfold realSiteBase
  simp only [pow_zero,mul_one,Complex.ofReal_mul,Complex.ofReal_prod]
  simp_rw [hp,hz]
  rw [InteriorSite.pair_order,InteriorSite.pair_order]
  change (∏ i,Angular.oneBody (u i))*ISO.pairProduct (fun i j => B*pair i j)=B^ISO.pairCount n*((∏ i,Angular.oneBody (u i))*ISO.pairProduct pair)
  rw [ISO.pairProduct_mul (fun _ _ : Fin n => B) pair,ISO.pairProduct_const]
  ring

theorem section_eq {m : ℕ} (q : Fin m→ℝ) (t : ℝ) : ISO.totalAngleSection q t=Angular.constrainedAngles t q := by
  funext i
  cases i using Fin.lastCases <;> simp [ISO.totalAngleSection,Angular.constrainedAngles]

theorem actual_flux_at_zero (phase : Phase) {x y : ℝ} (h : realPhase phase x y)
    {m : ℕ} (q : Fin m→ℝ) :
    fluxProfile x y (ISO.totalAngleSection q 0)=
      (External.realB x y:ℂ)^ISO.pairCount (m+1)*
      Angular.coefficientIntegrand m false (angularEnergy ((x:ℂ),(y:ℂ))) q := by
  rw [section_eq]
  unfold fluxProfile
  rw [real_base_anisotropy phase h]
  unfold Angular.coefficientIntegrand actualBase realZ
  simp only [Angular.momentAngle,Angular.kernelSign,Bool.false_eq_true,ite_false,one_mul]
  simp_rw [External.published_root_is_angular phase h]
  ring

theorem bulk_prefactor (phase : Phase) {x y : ℝ} (h : realPhase phase x y) (m : ℕ) :
    sitePref x y (m+1)*(2*(Real.pi:ℂ))*(External.realB x y:ℂ)^ISO.pairCount (m+1)=
      Complex.exp (((m+1:ℕ):ℂ)^2*Complex.log (T ((x:ℂ),(y:ℂ))/S ((x:ℂ),(y:ℂ)))/2) /
        (((m+1).factorial:ℂ)*(2*(Real.pi:ℂ))^m) := by
  let n := m+1
  let B := External.realB x y
  have hB : 0<B := (physical_parameters phase h).2.1
  have hBc : (B:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hB.ne'
  have he : T ((x:ℂ),(y:ℂ))/S ((x:ℂ),(y:ℂ))=(B:ℂ) := by
    dsimp [B,External.realB,T,S,w,z]
    push_cast
    rfl
  have hp : (2:ℂ)*ISO.pairCount n+(n:ℂ)=(n:ℂ)*(n:ℂ) := by exact_mod_cast ISO.twice_pairCount_add n
  have ha : ((B^((n:ℝ)/2):ℝ):ℂ)*(B:ℂ)^ISO.pairCount n =
      Complex.exp ((n:ℂ)^2*Complex.log (B:ℂ)/2) := by
    rw [Complex.ofReal_cpow hB.le,←Complex.cpow_natCast,←Complex.cpow_add _ _ hBc,Complex.cpow_def_of_ne_zero hBc]
    congr 1
    push_cast
    linear_combination (Complex.log (B:ℂ)/2)*hp
  rw [he]
  change ((B^((n:ℝ)/2)/((n.factorial:ℝ)*(2*Real.pi)^n):ℝ):ℂ)*(2*(Real.pi:ℂ))*(B:ℂ)^ISO.pairCount n=_
  rw [←ha]
  simp only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,Complex.ofReal_ofNat]
  dsimp only [n]
  rw [pow_succ (2*(Real.pi:ℂ)) m]
  have hπ : (2*(Real.pi:ℂ))≠0 := by exact_mod_cast Real.two_pi_pos.ne'
  have hfac : ((m+1).factorial:ℂ)≠0 := by exact_mod_cast (Nat.factorial_ne_zero (m+1))
  field_simp

/-- Complete real-site angular reduction, for every positive order and
every real noncritical coupling in either phase. No Gibbs hypothesis. -/
theorem complete_real_angular (phase : Phase) {x y : ℝ} (h : realPhase phase x y) (n : ℕ) (hn : 0<n) :
    (p ((x:ℂ),(y:ℂ)))^((n:ℂ)/2)*fullSiteSum ((x:ℂ),(y:ℂ)) n =
      Angular.coefficient n false (Complex.log (T ((x:ℂ),(y:ℂ))/S ((x:ℂ),(y:ℂ))))
        (angularEnergy ((x:ℂ),(y:ℂ))) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [physical_site_zero_angle phase h]
  unfold marginal Angular.coefficient
  simp_rw [actual_flux_at_zero phase h]
  rw [integral_const_mul,←mul_assoc,bulk_prefactor phase h]
  congr 1
  have hu : ISO.angularCube m=ManuscriptContours.angleBox m := by
    ext q
    simp only [ISO.angularCube,ManuscriptContours.angleBox,mem_pi,mem_univ,true_implies,mem_Icc,Pi.le_def]
    exact forall_and
  rw [hu]
  exact setIntegral_congr_set (Measure.univ_pi_Ioc_ae_eq_Icc (μ:=fun _ : Fin m => (volume : Measure ℝ))).symm

end LinIsing.UISDC.RealLattice
