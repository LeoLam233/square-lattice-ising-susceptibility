import IsingCommon.UISDCPhysicalIdentification
import IsingCommon.UISDCEqualOnsite
import IsingCommon.UISDCLocalRadialTargets
import IsingCommon.ISORawPhysicalSite

/-! UISDC 947–990,1068–1145. Literal diagonal restriction of the
published real site data, including the finite plus boxes and their
true pair-correlation limit. The ONGP input in this file is the
two-coupling homogeneous-state input of the long manuscript. -/
namespace LinIsing.UISDC.EqualRatio
noncomputable section
open Set Filter MeasureTheory Complex Targets
open _root_.BoundaryJets.Physical
open scoped Topology BigOperators

theorem diagonal_spin (L : ℕ) (σ : ISO.Spins L) (i : LatticeSite) :
    plusSpin (V:=squareBox L) σ i=ISO.plusSpin σ i := rfl

theorem diagonal_bond_sum (L : ℕ) (σ : ISO.Spins L) :
    ISO.bondSum σ =
      (∑ i∈horizontalBondAnchors (squareBox L),plusSpin σ i*plusSpin σ (i.1+1,i.2))+
      (∑ i∈verticalBondAnchors (squareBox L),plusSpin σ i*plusSpin σ (i.1,i.2+1)) := by
  classical
  let V := squareBox L
  let W := ISO.box (L+1)
  have hH : horizontalBondAnchors V⊆W := by
    intro i hi
    rcases Gibbs.horizontal_incident.mp hi with h|h <;>
      simp only [V,W,squareBox,ISO.box,Finset.product_eq_sprod,Finset.mem_product,Finset.mem_Icc,Nat.cast_add,Nat.cast_one] at h ⊢ <;>
      omega
  have hV : verticalBondAnchors V⊆W := by
    intro i hi
    rcases Gibbs.vertical_incident.mp hi with h|h <;>
      simp only [V,W,squareBox,ISO.box,Finset.product_eq_sprod,Finset.mem_product,Finset.mem_Icc,Nat.cast_add,Nat.cast_one] at h ⊢ <;>
      omega
  have hfilter {s : Finset LatticeSite} (h : s⊆W) (f : LatticeSite→ℝ) :
      (∑ i∈W,if i∈s then f i else 0)=∑ i∈s,f i := by
    rw [←Finset.sum_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter]
    exact ⟨And.right,fun hi => ⟨h hi,hi⟩⟩
  unfold ISO.bondSum ISO.bondTerm
  simp only [Finset.sum_add_distrib]
  change (∑ i∈W,if i∈V ∨ (i.1+1,i.2)∈V then _ else 0)+
    (∑ i∈W,if i∈V ∨ (i.1,i.2+1)∈V then _ else 0)=_
  simp_rw [←Gibbs.horizontal_incident,←Gibbs.vertical_incident,hfilter hH,hfilter hV]
  rfl

theorem diagonal_gibbs_mean (L : ℕ) (β J h : ℝ) (O : ISO.Spins L→ℝ) :
    ISO.gibbsMean L (β*J) (β*h) O =
      isingExpectation (squareBox L) β J J (fun _ => h) O := by
  have hfield (σ : ISO.Spins L) : fieldObservable (squareBox L) (fun _ => h) σ=h*ISO.spinSum σ := by
    unfold fieldObservable ISO.spinSum
    rw [←Finset.mul_sum]
    congr 1
    exact Finset.sum_attach _ _
  have he (σ : ISO.Spins L) : -β*isingHamiltonian (squareBox L) J J (fun _ => h) σ =
      β*J*ISO.bondSum σ+β*h*ISO.spinSum σ := by
    let U:=∑ i∈horizontalBondAnchors (squareBox L),plusSpin σ i*plusSpin σ (i.1+1,i.2)
    let V:=∑ i∈verticalBondAnchors (squareBox L),plusSpin σ i*plusSpin σ (i.1,i.2+1)
    rw [diagonal_bond_sum]
    change -β*(-J*U-J*V-fieldObservable (squareBox L) (fun _ => h) σ)=β*J*(U+V)+β*h*ISO.spinSum σ
    rw [hfield]
    ring
  change ISO.gibbsMean L (β*J) (β*h) O=isingExpectation (ISO.box L) β J J (fun _ => h) O
  change (∑ η : ISO.Spins L,O η*Real.exp (β*J*ISO.bondSum η+β*h*ISO.spinSum η))/(∑ η : ISO.Spins L,Real.exp (β*J*ISO.bondSum η+β*h*ISO.spinSum η))=
    ∑ η : ISO.Spins L,(Real.exp (-β*isingHamiltonian (squareBox L) J J (fun _ => h) η)/(∑ ξ : ISO.Spins L,Real.exp (-β*isingHamiltonian (squareBox L) J J (fun _ => h) ξ)))*O η
  simp_rw [he]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro σ _
  ring

theorem diagonal_finite_pair (s : ℝ) (v : LatticeSite) (L : ℕ) :
    ISO.finitePair s v L=finiteTwoSpin (ISO.reducedCoupling s) (ISO.reducedCoupling s) v L := by
  change ISO.gibbsMean L (ISO.reducedCoupling s) 0 (fun σ => ISO.plusSpin σ (0,0)*ISO.plusSpin σ v)=
    isingExpectation (squareBox L) 1 (ISO.reducedCoupling s) (ISO.reducedCoupling s) (fun _ => 0)
      (fun σ : ISO.Spins L => ISO.plusSpin σ (0,0)*ISO.plusSpin σ v)
  simpa only [one_mul] using
    diagonal_gibbs_mean L 1 (ISO.reducedCoupling s) 0
      (fun σ => ISO.plusSpin σ (0,0)*ISO.plusSpin σ v)

theorem diagonal_finite_field (s J h : ℝ) (hJ : J≠0) (L : ℕ) :
    ISO.finiteMagnetization J s h L=
      isingExpectation (squareBox L) (ISO.realBeta J s) J J (fun _ => h)
        (fun σ => plusSpin σ (0,0)) := by
  have he : ISO.realBeta J s*J=ISO.reducedCoupling s := by
    unfold ISO.realBeta ISO.reducedCoupling
    field_simp
  change ISO.gibbsMean L (ISO.reducedCoupling s) (ISO.realBeta J s*h) (fun σ => ISO.plusSpin σ (0,0))=
    isingExpectation (squareBox L) (ISO.realBeta J s) J J (fun _ => h) (fun σ : ISO.Spins L => ISO.plusSpin σ (0,0))
  simpa only [he] using
    diagonal_gibbs_mean L (ISO.realBeta J s) J h (fun σ => ISO.plusSpin σ (0,0))

theorem diagonal_interval {phase : Phase} {s : ℝ} (hs : s∈ISO.realInterval (shortPhase phase)) :
    0<s ∧ (s:ℂ)∈ISO.complexDomain (shortPhase phase) ∧ ‖(s:ℂ)‖≠1 := by
  cases phase with
  | high =>
    have hh : s∈Ioo (0:ℝ) 1 := hs
    have hn : ‖(s:ℂ)‖=s := by rw [Complex.norm_real,Real.norm_of_nonneg hh.1.le]
    exact ⟨hh.1,(show ‖(s:ℂ)‖<1 by rw [hn];exact hh.2),by linarith [hh.2]⟩
  | low =>
    have hh : 1<s := hs
    have hpos := zero_lt_one.trans hh
    have hn : ‖(s:ℂ)‖=s := by rw [Complex.norm_real,Real.norm_of_nonneg hpos.le]
    exact ⟨hpos,(show 1<‖(s:ℂ)‖ by rw [hn];exact hh),by linarith⟩

theorem diagonal_spectral_data {phase : Phase} {s : ℝ} (hs : s∈ISO.realInterval (shortPhase phase)) :
    let x := ISO.reducedCoupling s
    External.realB x x=1 ∧ External.realP x x=s^2 ∧
    (∀ q : ℝ,angularEnergy ((x:ℂ),(x:ℂ)) q=ISO.energy (s:ℂ)-(Real.cos q:ℂ)) ∧
    (External.realPrefix phase (External.realP x x):ℂ)=ISO.prefactor (shortPhase phase) s ∧
    realSquaredMagnetization phase (External.realP x x)=ISO.magnetizationSquared (shortPhase phase) s := by
  intro x
  have hd := diagonal_interval hs
  have hx : 2*x=Real.arsinh s := by unfold x ISO.reducedCoupling; ring
  have hsi : Real.sinh (2*x)=s := by rw [hx,Real.sinh_arsinh]
  have hb : External.realB x x=1 := by rw [External.realB,hsi,div_self hd.1.ne']
  have hp : External.realP x x=s^2 := by rw [External.realP,hsi,pow_two]
  refine ⟨hb,hp,?_,?_,?_⟩
  · intro q
    rw [External.real_angularEnergy]
    have he : External.realW x x q=s+s⁻¹-Real.cos q := by
      unfold External.realW
      rw [←sq,Real.cosh_sq,hsi]
      field_simp [hd.1.ne']
    rw [he,ISO.energy]
    push_cast
    rfl
  · rw [hp]
    cases phase with
    | high =>
      have h : s<1 := hs.2
      have hpow : (s^2)^(-(1/2):ℝ)=s⁻¹ := by
        rw [←Real.rpow_two s,←Real.rpow_mul hd.1.le]
        rw [show (2:ℝ)*(-(1/2))= -1 by norm_num,Real.rpow_neg hd.1.le,Real.rpow_one]
      have hb' : 0≤1-s^4 := sub_nonneg.mpr (pow_le_one₀ hd.1.le h.le)
      simp only [External.realPrefix,ISO.prefactor,shortPhase,←pow_mul,hpow]
      rw [Complex.ofReal_mul,Complex.ofReal_cpow hb']
      push_cast
      ring
    | low =>
      have hh : (1:ℝ)<s := hs
      have h4 : 1<s^4 := one_lt_pow₀ hh (by decide)
      have hbin : 0≤1-(s^4)⁻¹ := sub_nonneg.mpr (inv_lt_one_of_one_lt₀ h4).le
      simp only [External.realPrefix,ISO.prefactor,shortPhase,inv_pow,←pow_mul]
      rw [Complex.ofReal_cpow hbin]
      push_cast
      ring
  · rw [hp]
    cases phase <;> simp [shortPhase,ISO.magnetizationSquared,realSquaredMagnetization,inv_pow,←pow_mul]

theorem diagonal_published_site {phase : Phase} {s : ℝ} (hs : s∈ISO.realInterval (shortPhase phase))
    (n : ℕ) (v : LatticeSite) :
    let x := ISO.reducedCoupling s
    (External.publishedSiteParticle x x v n : ℂ)=
      ISO.cosineSite n v.1.natAbs v.2 (ISO.energy (s:ℂ)) := by
  intro x
  let E := ISO.energy (s:ℂ)
  have hd := diagonal_interval hs
  have h : realPhase phase x x := real_diagonal_data hd.1 phase hd.2.1
  obtain ⟨hB,_,hw,_,_⟩ := diagonal_spectral_data hs
  have hE := ISO.energy_mem_slit (Complex.ofReal_ne_zero.mpr hd.1.ne') hd.2.2
  have hu (q : ℝ) : (Real.exp (-External.gamma x x q):ℂ)=ISO.angleRoot E q := by
    rw [←External.published_root_is_angular phase h q,hw q,common_root hE q]
  have ho (q : ℝ) : ((1/Real.sinh (External.gamma x x q):ℝ):ℂ)=ISO.oneBody (ISO.angleRoot E q) := by
    rw [←External.published_oneBody phase h q,hw q,common_root hE q]
    rfl
  have hp (q r : ℝ) :
      ((External.realB x x*Real.sin ((q-r)/2)^2/Real.sinh ((External.gamma x x q+External.gamma x x r)/2)^2:ℝ):ℂ)=
      ISO.pairSquared (ISO.angleRoot E q) (ISO.angleRoot E r) (ISO.anglePoint q) (ISO.anglePoint r) := by
    rw [hB,one_mul,←External.published_pair phase h q r,hw q,hw r,common_root hE q,common_root hE r,common_pair]
  have hbox : ISO.angularCube n=ManuscriptContours.angleBox n := by
    ext q
    simp only [ISO.angularCube,ManuscriptContours.angleBox,Set.mem_pi,mem_univ,true_implies,mem_Icc,Pi.le_def]
    exact forall_and
  have hc : angularCube n=ᵐ[volume] ISO.angularCube n := by
    rw [hbox]
    exact Measure.univ_pi_Ioc_ae_eq_Icc (μ:=fun _ : Fin n => (volume:Measure ℝ))
  have hnormal : Real.rpow (External.realB x x) ((n:ℝ)/2)=1 := by
    rw [hB]
    exact Real.one_rpow _
  let f (q : Fin n→ℝ) := PhysicalResidues.realSiteBase x x v.1.natAbs q *
    Real.cos ((v.2:ℝ)*∑ i,q i)
  have hi : ((∫ q in angularCube n,f q : ℝ):ℂ)=∫ q in ISO.angularCube n,(f q:ℂ) := by
    exact (integral_complex_ofReal (μ:=volume.restrict (angularCube n)) (f:=f)).symm.trans
      (setIntegral_congr_set hc)
  unfold External.publishedSiteParticle ISO.cosineSite
  rw [hnormal,one_div,Complex.ofReal_mul]
  apply congrArg₂ (· * ·)
  · push_cast
    rfl
  change ((∫ q in angularCube n,f q : ℝ):ℂ)=_
  rw [hi]
  apply setIntegral_congr_fun (ISO.cube_compact n).measurableSet
  intro q _
  have hpair (i j : Fin n) :
      (PhysicalResidues.realSitePair x x (q i) (q j):ℂ)=
        ISO.pairSquared (ISO.angleRoot E (q i)) (ISO.angleRoot E (q j))
          (ISO.anglePoint (q i)) (ISO.anglePoint (q j)) := hp _ _
  have hp' : ((∏ i,∏ j∈Finset.univ.filter (i<·),PhysicalResidues.realSitePair x x (q i) (q j):ℝ):ℂ)=
      ISO.actualPairs (fun i => ISO.angleRoot E (q i)) (fun i => (q i:ℂ)) := by
    simp only [Complex.ofReal_prod,hpair,InteriorSite.pair_order]
    rfl
  dsimp only [f,PhysicalResidues.realSiteBase]
  simp only [Complex.ofReal_mul,hp']
  simp only [Complex.ofReal_prod,Complex.ofReal_pow,ho,hu,Finset.prod_mul_distrib,Finset.prod_pow]
  ring

/-- In particular, the finite-box limit in the short real seed follows
from the long published seed and the author's homogeneous-to-plus proof. -/
theorem published_equal_seed (input : External.publishedONGP) : ISO.PublishedSiteExpansion := by
  intro phase s hs v
  let ν : Phase := match phase with | .high => .high | .low => .low
  have hphase : shortPhase ν = phase := by cases phase <;> rfl
  have hs' : s∈ISO.realInterval (shortPhase ν) := by rw [hphase]; exact hs
  let x := ISO.reducedCoupling s
  have hd := diagonal_interval hs'
  have h : realPhase ν x x := real_diagonal_data hd.1 ν hd.2.1
  obtain ⟨μ,hg,hsum,_,hbox⟩ := Gibbs.published_box_limit input ν h
  let _ : IsProbabilityMeasure μ := hg.1
  have hM := (input ν x x h).1
  have hsquare := Real.sq_sqrt (magnetization_square_nonneg ν h)
  have hm := (Gibbs.represented_second_moment (μ:=μ) hg.2.1 hbox).1.trans hsquare.symm
  have hpair := Gibbs.physical_plus_correlation h.1.le h.2.1.le (Real.sqrt_nonneg _) hM hg hm v
  refine ⟨External.correlation μ v,?_ ,?_⟩
  · exact hpair.congr (fun L => (diagonal_finite_pair s v L).symm)
  · obtain ⟨_,_,_,hp,hmag⟩ := diagonal_spectral_data hs'
    change (External.realPrefix ν (External.realP x x):ℂ)=ISO.prefactor (shortPhase ν) (s:ℂ) at hp
    change realSquaredMagnetization ν (External.realP x x)=ISO.magnetizationSquared (shortPhase ν) s at hmag
    have hi (m : ℕ) : particleIndex ν m=ISO.particleNumber phase m := by
      cases phase <;> simp [ν,particleIndex,ISO.particleNumber,Nat.mul_add]
    have hs₀ := Complex.hasSum_ofReal.mpr (hsum v)
    have H : HasSum (fun m => ISO.prefactor phase (s:ℂ)*
        ISO.cosineSite (ISO.particleNumber phase m) v.1.natAbs v.2 (ISO.energy (s:ℂ)))
        ((Gibbs.connectedValue ν x x μ v:ℝ):ℂ) := by
      apply hs₀.congr_fun
      intro m
      rw [Complex.ofReal_mul,hp,hphase,diagonal_published_site hs',hi]
    simpa only [Gibbs.connectedValue,hmag,hphase] using H


/-- The exterior coordinate in §8 is the high-temperature reciprocal
of the reduced argument. On the low side it is the reduced argument.
The prefactor here is the principal complex power at the same point. -/
theorem exterior_normalization (high : Bool) {z : ℂ} (hz : z≠0) :
    Radial.exteriorPhysical high z=
      if high then Targets.isoReduced .high z⁻¹ else Targets.isoReduced .low z := by
  cases high with
  | false =>
    simp only [Radial.exteriorPhysical,Radial.pFactor,Radial.nAt,Targets.isoReduced,Targets.isoCoefficient,
      Bool.false_eq_true,ite_false,one_mul,Nat.mul_add,Nat.mul_one]
  | true =>
    simp only [Radial.exteriorPhysical,Radial.pFactor,Radial.nAt,Targets.isoReduced,Targets.isoCoefficient,
      ite_true,inv_ne_zero hz,ite_false,inv_inv,inv_pow,div_eq_mul_inv]
    ring

theorem exterior_on_physical_line (phase : Phase) {t : ℂ} (ht : t∈sliceRegion phase 1)
    (hs : Complex.sinh t≠0) :
    let w := if phase=.high then (Complex.sinh t)⁻¹ else Complex.sinh t
    let high := decide (phase=.high)
    lineSusceptibility phase 1 t=Radial.exteriorPhysical high w ∧
      ∀ J : ℝ,energySusceptibility phase 1 J t=
        t/(2*(J:ℂ))*Radial.exteriorPhysical high w := by
  have h := physical_equal_forms phase
  cases phase with
  | high =>
    have H := exterior_normalization true (inv_ne_zero hs)
    simp only [ite_true,inv_inv] at H
    simp only [decide_true,ite_true]
    rw [H]
    exact ⟨h.2.1 t ht,fun J => h.2.2 J t ht⟩
  | low =>
    have H := exterior_normalization false hs
    simp only [Bool.false_eq_true,ite_false] at H
    simp only [reduceCtorEq,decide_false,ite_false]
    rw [H]
    exact ⟨h.2.1 t ht,fun J => h.2.2 J t ht⟩

end
end LinIsing.UISDC.EqualRatio
