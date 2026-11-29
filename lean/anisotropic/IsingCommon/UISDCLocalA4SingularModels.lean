import IsingCommon.UISDCLocalA4CutoffDecomposition
import Mathlib.NumberTheory.Harmonic.Defs

/-! Original-route support for the local collision period. The declaration-level source ranges and roles are recorded in a4-reuse-declarations.tsv. -/

namespace BoundaryJets.Appendix
noncomputable section
open Complex Filter Set Metric MeasureTheory Asymptotics
open IsingBulk.AnisoF002.NegativeHT IsingBulk.AnisoF002.NegativeHT.Angular
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem local_collision_stieltjes {dim : ℕ} (hdim : 0<dim)
    {A D : ℂ × zeroSumDisplacements (dim+1) → ℂ} {d h tau : ℂ}
    (hA : AnalyticAt ℂ A (0,0)) (hD : AnalyticAt ℂ D (0,0)) (hd : d≠0) (hh : h≠0)
    (herr : (fun p => D p-d*p.1-h*planeCollisionQuadratic dim p.2)=O[𝓝 0]
      collisionRemainderWeight)
    (hplane : CommonHalfPlaneBeta.InCommonOpenHalfPlane (d*tau) h) :
    ∃ (u : ℂ) (B : ℂ × ℂ → ℂ) (R : ℝ),
      0<(u*tau).re ∧ 0<(u*(h/d)).re ∧ AnalyticAt ℂ B 0 ∧
      B 0=A (0,0)*(constrainedGaussianIntegral dim : ℂ)/
        (d*(Real.Gamma (radialShape dim) : ℂ)) ∧ 0<R ∧
      ∀ chi : constrainedPlane dim → ℂ,Measurable chi →
        (∃ M : ℝ,∀ v,‖chi v‖≤M) → (∀ᶠ v in 𝓝 (0 : constrainedPlane dim),chi v=1) →
        (∀ v∉closedBall (0 : constrainedPlane dim) R,chi v=0) →
        ∀ eta : ℝ,0<eta → ∃ (b : ℝ) (P : ℂ → ℂ) (delta : ℝ),
          0<b ∧ b<eta ∧ AnalyticAt ℂ P 0 ∧ 0<delta ∧
          ∀ z : ℂ,‖z‖<delta → 0<(u*z).re →
            Integrable (fun v => chi v*collisionPlaneKernel dim A D z v) (independentMeasure dim) ∧
            collisionCutoffIntegral dim A D chi z=
              P z+scalarStieltjes B (h/d) (radialShape dim) b z := by
  let g : AngularSphere dim → zeroSumDisplacements (dim+1) := fun theta => complexPlaneEmbedding theta.val
  have hg : Continuous g := (continuous_complexPlaneEmbedding dim).comp continuous_subtype_val
  have hgneg : ∀ theta,g (angularAntipode dim theta)=-g theta := fun theta => complexPlaneEmbedding_antipode theta
  obtain ⟨u,Bang,r,hutau,huc,hBang,hBang0,hr,hregular,hradial⟩ :=
    collision_angular_stieltjes_reduction hdim hA hD hd hh
      (planeCollisionQuadratic_isBigO dim) (planeCollisionQuadratic_smul dim) herr hg hgneg
      complexPlaneEmbedding_angular_quadratic (common_half_plane_collision_ratio hd hplane) (radialPower dim)
  obtain ⟨s,hs,hannulus⟩ := collision_real_annulus_regular hA hD hh herr
  let C := collisionPolarConstant dim
  let B : ℂ × ℂ → ℂ := fun w => C*Bang w
  have hB : AnalyticAt ℂ B 0 := analyticAt_const.mul hBang
  have hGamma : (Real.Gamma (radialShape dim) : ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (radialShape_pos dim)).ne'
  have hB0 : B 0=A (0,0)*(constrainedGaussianIntegral dim : ℂ)/
      (d*(Real.Gamma (radialShape dim) : ℂ)) := by
    dsimp only [B]
    rw [hBang0]
    dsimp only [C,collisionPolarConstant]
    push_cast
    field_simp
  let R := min r s/2
  have hR : 0<R := half_pos (lt_min hr hs)
  have hRr : R<r := (half_lt_self (lt_min hr hs)).trans_le (min_le_left _ _)
  have hRs : R<s := (half_lt_self (lt_min hr hs)).trans_le (min_le_right _ _)
  refine ⟨u,B,R,hutau,huc,hB,hB0,hR,?_⟩
  intro chi hchi hbnd hone hsupp eta heta
  obtain ⟨M,hM⟩ := hbnd
  have hM0 : 0≤max M 0 := le_max_right _ _
  have hMb (v : constrainedPlane dim) : ‖chi v‖≤max M 0 := (hM v).trans (le_max_left _ _)
  obtain ⟨q,hq,hchiq⟩ := Metric.eventually_nhds_iff.mp hone
  let a : ℝ := min R (min q (min 1 eta))/2
  have ha : 0<a := half_pos (lt_min hR (lt_min hq (lt_min zero_lt_one heta)))
  have hal : a<min R (min q (min 1 eta)) := half_lt_self (lt_min hR (lt_min hq (lt_min zero_lt_one heta)))
  have haR : a<R := hal.trans_le (min_le_left _ _)
  have haq : a<q := hal.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have ha1 : a<1 := hal.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have haeta : a<eta := hal.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have har : a<r := haR.trans hRr
  have honeball : ∀ v∈closedBall (0 : constrainedPlane dim) a,chi v=1 := by
    intro v hv
    exact hchiq ((mem_closedBall.mp hv).trans_lt haq)
  let W : constrainedPlane dim → ℂ := fun v => (planeVandermonde v : ℂ)
  have hW : Continuous W := Complex.continuous_ofReal.comp (continuous_planeVandermonde dim)
  let F : ℂ × zeroSumDisplacements (dim+1) → ℂ := fun p => A p/D p
  have hFann : ∀ v∈closedBall (0 : constrainedPlane dim) R \ ball 0 a,
      AnalyticAt ℂ F (0,complexPlaneEmbedding v) := by
    intro v hv
    have hv0 : 0<‖v‖ := ha.trans_le (by simpa only [mem_ball,dist_zero_right,not_lt] using hv.2)
    have hvs : ‖v‖<s := (show ‖v‖≤R by simpa only [mem_closedBall,dist_zero_right] using hv.1).trans_lt hRs
    have hh' := hannulus v hv0 hvs
    exact hh'.1.div hh'.2.1 hh'.2.2
  obtain ⟨Pann,hPann,hann⟩ := cutoff_ball_analytic_remainder
    (mu := independentMeasure dim) (continuous_complexPlaneEmbedding dim) hW hchi hM0 hMb ha haR.le
      honeball hsupp hFann
  obtain ⟨Preg,hPreg,hreg⟩ := hradial a ha har
  obtain ⟨t,ht,hnear⟩ := Metric.eventually_nhds_iff.mp hann
  let delta := min r t
  have hdelta : 0<delta := lt_min hr ht
  refine ⟨a^2,fun z => Pann z+C*Preg z,delta,sq_pos_of_pos ha,?_,
    hPann.add (analyticAt_const.mul hPreg),hdelta,?_⟩
  · exact (by nlinarith : a^2<a).trans haeta
  intro z hz hzp
  have hzr : ‖z‖<r := hz.trans_le (min_le_left _ _)
  have hcont := collision_quotient_continuousOn_real_ball hdim har (hregular z hzr hzp)
  obtain ⟨hib,hpolar⟩ := collision_ball_polar hdim ha.le hcont
  have hkernel : collisionPlaneKernel dim A D z=
      (fun v => W v*F (z,complexPlaneEmbedding v)) := by
    funext v
    simp only [collisionPlaneKernel,W,F,mul_div_assoc]
  have hib' : Integrable ((closedBall (0 : constrainedPlane dim) a).indicator
      (fun v => W v*F (z,complexPlaneEmbedding v))) (independentMeasure dim) := by
    simpa only [hkernel] using hib
  obtain ⟨hifull,heq⟩ := hnear (by simpa only [dist_zero_right] using hz.trans_le (min_le_right _ _)) hib'
  have hifull' : Integrable (fun v => chi v*collisionPlaneKernel dim A D z v) (independentMeasure dim) := by
    simpa only [W,F,collisionPlaneKernel,mul_div_assoc,mul_assoc] using hifull
  refine ⟨hifull',?_⟩
  have hfull : collisionCutoffIntegral dim A D chi z=
      (∫ v,(closedBall (0 : constrainedPlane dim) a).indicator
        (collisionPlaneKernel dim A D z) v ∂independentMeasure dim)+Pann z := by
    simpa only [collisionCutoffIntegral,hkernel,mul_assoc] using heq
  rw [hfull,hpolar,hreg z hzr hzp,mul_add]
  change C*Preg z+C*weightedRadialStieltjes Bang (h/d) (radialPower dim) a z+Pann z=_
  rw [weightedRadialStieltjes_const_mul,
    weightedRadialStieltjes_eq_scalar B (h/d) (radialPower dim) (collision_radialPower_pos hdim) ha.le]
  change C*Preg z+scalarStieltjes B (h/d) (radialShape dim) (a^2) z+Pann z=_
  ring

end
end BoundaryJets.Appendix


namespace BoundaryJets.Appendix
noncomputable section
open Complex

theorem stieltjes_half_integer_sine (j : ℕ) :
    Real.sin (Real.pi*((j : ℝ)+1/2))=(-1 : ℝ)^j := by
  rw [show Real.pi*((j : ℝ)+1/2)=Real.pi/2+j*Real.pi by ring,
    Real.sin_add_nat_mul_pi]
  simp

/-- The displayed pi/sin(pi a) and principal-power expression agrees
exactly with the branch obtained from the true real-radius integral. -/
theorem stieltjes_half_integer_branch (j : ℕ) {w : ℂ} (hw : w≠0) :
    ((Real.pi : ℂ)/(Real.sin (Real.pi*((j : ℝ)+1/2)) : ℝ))*
        w^((j : ℂ)-1/2)=
      (-1 : ℂ)^j*w^j*((Real.pi : ℂ)/Complex.sqrt w) := by
  rw [stieltjes_half_integer_sine,Complex.ofReal_pow,Complex.cpow_sub _ _ hw,
    Complex.cpow_natCast]
  simp only [Complex.ofReal_neg,Complex.ofReal_one]
  unfold Complex.sqrt
  norm_num only
  simp only [div_eq_mul_inv,← inv_pow,inv_neg,inv_one]
  ring

end
end BoundaryJets.Appendix


namespace BoundaryJets.Appendix
noncomputable section
open Complex Set Filter
open scoped Topology
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

/-- Literal u-integral of the manuscript for every half-integral
shape a=j+1/2>=3/2, with the principal branch -pi<arg(z/c)<pi. -/
theorem scalarStieltjes_half_decomposition
    {B : ℂ × ℂ → ℂ} {c : ℂ} (hB : AnalyticAt ℂ B 0) (hc : c≠0)
    (j : ℕ) (hj : 0<j) :
    ∃ delta : ℝ,0<delta ∧ ∀ b : ℝ,0<b → b<delta →
      ∃ P : ℂ → ℂ,AnalyticAt ℂ P 0 ∧
        ∀ z : ℂ,‖z‖<delta → z/c∈slitPlane →
          scalarStieltjes B c ((j : ℝ)+1/2) b z=P z+
            (stieltjesAmplitude B c z/c)*
              (((Real.pi : ℂ)/(Real.sin (Real.pi*((j : ℝ)+1/2)) : ℝ))*
                (z/c)^((j : ℂ)-1/2)) := by
  obtain ⟨e,he,h⟩ := weightedRadialStieltjes_even_decomposition hB hc j
  let delta := min e (e^2)
  have hd : 0<delta := by dsimp [delta]; positivity
  refine ⟨delta,hd,?_⟩
  intro b hb hbd
  have hbs : Real.sqrt b<e := (Real.sqrt_lt' he).mpr
    (hbd.trans_le (min_le_right _ _))
  obtain ⟨P,hP,hid⟩ := h (Real.sqrt b) (Real.sqrt_pos.mpr hb) hbs
  refine ⟨P,hP,?_⟩
  intro z hz hslit
  have hzs : ‖z‖<e := hz.trans_le (min_le_left _ _)
  have heq := weightedRadialStieltjes_eq_scalar B c (2*j)
    (by omega) (Real.sqrt_nonneg b) z
  rw [Real.sq_sqrt hb.le] at heq
  have ha : (((2*j : ℕ) : ℝ)+1)/2=(j : ℝ)+1/2 := by push_cast; ring
  rw [ha] at heq
  rw [← heq,hid z hzs hslit,
    stieltjes_half_integer_branch j (slitPlane_ne_zero hslit)]

/-- Literal u-integral for every integral shape a=j+1, including all
integer shapes in the original local collision lemma. -/
theorem scalarStieltjes_integer_decomposition
    {B : ℂ × ℂ → ℂ} {c : ℂ} (hB : AnalyticAt ℂ B 0) (hc : c≠0) (j : ℕ) :
    ∃ delta : ℝ,0<delta ∧ ∀ b : ℝ,0<b → b<delta →
      ∃ P : ℂ → ℂ,AnalyticAt ℂ P 0 ∧
        ∀ z : ℂ,‖z‖<delta → z/c∈slitPlane →
          scalarStieltjes B c ((j : ℝ)+1) b z=P z+
            (stieltjesAmplitude B c z/c)*
              ((-1 : ℂ)^(j+1)*(z/c)^j*Complex.log (z/c)) := by
  obtain ⟨e,he,h⟩ := weightedRadialStieltjes_odd_decomposition hB hc j
  let delta := min e (e^2)
  have hd : 0<delta := by dsimp [delta]; positivity
  refine ⟨delta,hd,?_⟩
  intro b hb hbd
  have hbs : Real.sqrt b<e := (Real.sqrt_lt' he).mpr
    (hbd.trans_le (min_le_right _ _))
  obtain ⟨P,hP,hid⟩ := h (Real.sqrt b) (Real.sqrt_pos.mpr hb) hbs
  refine ⟨P,hP,?_⟩
  intro z hz hslit
  have hzs : ‖z‖<e := hz.trans_le (min_le_left _ _)
  have heq := weightedRadialStieltjes_eq_scalar B c (2*j+1)
    (by omega) (Real.sqrt_nonneg b) z
  rw [Real.sq_sqrt hb.le] at heq
  have ha : (((2*j+1 : ℕ) : ℝ)+1)/2=(j : ℝ)+1 := by push_cast; ring
  rw [ha] at heq
  rw [← heq,hid z hzs hslit]

end
end BoundaryJets.Appendix


namespace BoundaryJets.Appendix
noncomputable section
open Complex Filter Set Metric MeasureTheory Asymptotics
open IsingBulk.AnisoF002.NegativeHT IsingBulk.AnisoF002.NegativeHT.Angular
open CommonHalfPlaneBeta
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def collisionAmplitudeCenter (dim : ℕ) (A0 d : ℂ) : ℂ :=
  A0*(constrainedGaussianIntegral dim : ℂ)/(d*(Real.Gamma (radialShape dim) : ℂ))

def halfCollisionSingularity (k : ℕ) (w : ℂ) : ℂ :=
  ((Real.pi : ℂ)/(Real.sin (Real.pi*((k : ℝ)+1/2)) : ℝ))*w^((k : ℂ)-1/2)

def integerCollisionSingularity (j : ℕ) (w : ℂ) : ℂ :=
  (-1 : ℂ)^(j+1)*w^j*Complex.log w

structure CollisionPeriodDecomposition (dim : ℕ)
    (A D : ℂ × zeroSumDisplacements (dim+1) → ℂ)
    (chi : constrainedPlane dim → ℂ) (d h tau : ℂ) (singularity : ℂ → ℂ) where
  direction : ℂ
  regular : ℂ → ℂ
  amplitude : ℂ → ℂ
  radius : ℝ
  ray_positive : 0<(direction*tau).re
  curvature_positive : 0<(direction*(h/d)).re
  regular_analytic : AnalyticAt ℂ regular 0
  amplitude_analytic : AnalyticAt ℂ amplitude 0
  amplitude_zero : amplitude 0=collisionAmplitudeCenter dim (A (0,0)) d
  radius_pos : 0<radius
  integral_eq : ∀ z : ℂ,‖z‖<radius → 0<(direction*z).re →
    Integrable (fun v => chi v*collisionPlaneKernel dim A D z v) (independentMeasure dim) ∧
      collisionCutoffIntegral dim A D chi z=
        regular z+(amplitude z/(h/d))*singularity (z/(h/d))

theorem local_collision_half_decomposition {dim : ℕ} (hdim : 0<dim)
    {A D : ℂ × zeroSumDisplacements (dim+1) → ℂ} {d h tau : ℂ}
    (hA : AnalyticAt ℂ A (0,0)) (hD : AnalyticAt ℂ D (0,0)) (hd : d≠0) (hh : h≠0)
    (herr : (fun p => D p-d*p.1-h*planeCollisionQuadratic dim p.2)=O[𝓝 0] collisionRemainderWeight)
    (hplane : InCommonOpenHalfPlane (d*tau) h)
    (k : ℕ) (hk : 0<k) (hshape : radialShape dim=(k : ℝ)+1/2) :
    ∃ R : ℝ,0<R ∧ ∀ chi : constrainedPlane dim → ℂ,Measurable chi →
      (∃ M : ℝ,∀ v,‖chi v‖≤M) → (∀ᶠ v in 𝓝 (0 : constrainedPlane dim),chi v=1) →
      (∀ v∉closedBall (0 : constrainedPlane dim) R,chi v=0) →
      Nonempty (CollisionPeriodDecomposition dim A D chi d h tau (halfCollisionSingularity k)) := by
  obtain ⟨u,B,R,hut,huc,hB,hB0,hR,hsource⟩ := local_collision_stieltjes hdim hA hD hd hh herr hplane
  have hc : h/d≠0 := div_ne_zero hh hd
  obtain ⟨eta,heta,hscalar⟩ := scalarStieltjes_half_decomposition hB hc k hk
  refine ⟨R,hR,?_⟩
  intro chi hchi hbound hone hsupp
  obtain ⟨b,P0,delta,hb,hbe,hP0,hdelt,heq⟩ := hsource chi hchi hbound hone hsupp eta heta
  obtain ⟨P1,hP1,hperiod⟩ := hscalar b hb hbe
  refine ⟨{
    direction := u
    regular := fun z => P0 z+P1 z
    amplitude := stieltjesAmplitude B (h/d)
    radius := min delta eta
    ray_positive := hut
    curvature_positive := huc
    regular_analytic := hP0.add hP1
    amplitude_analytic := stieltjesAmplitude_analyticAt hB
    amplitude_zero := ?_
    radius_pos := lt_min hdelt heta
    integral_eq := ?_ }⟩
  · simpa only [stieltjesAmplitude_zero,collisionAmplitudeCenter] using hB0
  · intro z hz hzp
    obtain ⟨hi,he⟩ := heq z (hz.trans_le (min_le_left _ _)) hzp
    have hslit : z/(h/d)∈slitPlane := (common_half_plane_ratio_slit ⟨u,hzp,huc⟩).2
    refine ⟨hi,?_⟩
    rw [he,hshape,hperiod z (hz.trans_le (min_le_right _ _)) hslit]
    simp only [halfCollisionSingularity]
    ring

theorem local_collision_integer_decomposition {dim : ℕ} (hdim : 0<dim)
    {A D : ℂ × zeroSumDisplacements (dim+1) → ℂ} {d h tau : ℂ}
    (hA : AnalyticAt ℂ A (0,0)) (hD : AnalyticAt ℂ D (0,0)) (hd : d≠0) (hh : h≠0)
    (herr : (fun p => D p-d*p.1-h*planeCollisionQuadratic dim p.2)=O[𝓝 0] collisionRemainderWeight)
    (hplane : InCommonOpenHalfPlane (d*tau) h)
    (j : ℕ) (hshape : radialShape dim=(j : ℝ)+1) :
    ∃ R : ℝ,0<R ∧ ∀ chi : constrainedPlane dim → ℂ,Measurable chi →
      (∃ M : ℝ,∀ v,‖chi v‖≤M) → (∀ᶠ v in 𝓝 (0 : constrainedPlane dim),chi v=1) →
      (∀ v∉closedBall (0 : constrainedPlane dim) R,chi v=0) →
      Nonempty (CollisionPeriodDecomposition dim A D chi d h tau (integerCollisionSingularity j)) := by
  obtain ⟨u,B,R,hut,huc,hB,hB0,hR,hsource⟩ := local_collision_stieltjes hdim hA hD hd hh herr hplane
  have hc : h/d≠0 := div_ne_zero hh hd
  obtain ⟨eta,heta,hscalar⟩ := scalarStieltjes_integer_decomposition hB hc j
  refine ⟨R,hR,?_⟩
  intro chi hchi hbound hone hsupp
  obtain ⟨b,P0,delta,hb,hbe,hP0,hdelt,heq⟩ := hsource chi hchi hbound hone hsupp eta heta
  obtain ⟨P1,hP1,hperiod⟩ := hscalar b hb hbe
  refine ⟨{
    direction := u
    regular := fun z => P0 z+P1 z
    amplitude := stieltjesAmplitude B (h/d)
    radius := min delta eta
    ray_positive := hut
    curvature_positive := huc
    regular_analytic := hP0.add hP1
    amplitude_analytic := stieltjesAmplitude_analyticAt hB
    amplitude_zero := ?_
    radius_pos := lt_min hdelt heta
    integral_eq := ?_ }⟩
  · simpa only [stieltjesAmplitude_zero,collisionAmplitudeCenter] using hB0
  · intro z hz hzp
    obtain ⟨hi,he⟩ := heq z (hz.trans_le (min_le_left _ _)) hzp
    have hslit : z/(h/d)∈slitPlane := (common_half_plane_ratio_slit ⟨u,hzp,huc⟩).2
    refine ⟨hi,?_⟩
    rw [he,hshape,hperiod z (hz.trans_le (min_le_right _ _)) hslit]
    simp only [integerCollisionSingularity]
    ring

end
end BoundaryJets.Appendix


namespace BoundaryJets.RadialContinuation
noncomputable section
open Complex Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def halfPowerCoefficient (m : ℕ) : ℝ :=
  Real.sqrt Real.pi / Real.Gamma ((m : ℝ)+1/2)

theorem halfPowerCoefficient_succ (m : ℕ) :
    halfPowerCoefficient (m+1)*((m : ℝ)+1/2) = halfPowerCoefficient m := by
  have hz : (m : ℝ)+1/2 ≠ 0 := by positivity
  have he : ((m+1 : ℕ) : ℝ)+1/2 = ((m : ℝ)+1/2)+1 := by
    push_cast
    ring
  rw [halfPowerCoefficient, he, Real.Gamma_add_one hz, halfPowerCoefficient]
  field_simp

theorem halfPowerCoefficient_zero : halfPowerCoefficient 0 = 1 := by
  simp only [halfPowerCoefficient, Nat.cast_zero, zero_add, Real.Gamma_one_half_eq]
  exact div_self (Real.sqrt_pos.mpr Real.pi_pos).ne'

end
end BoundaryJets.RadialContinuation


namespace BoundaryJets.Appendix
noncomputable section
open Complex Filter Set
open scoped Topology
open BoundaryJets.RadialContinuation
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

def complexHalfPrimitive (m : ℕ) (A z : ℂ) : ℂ :=
  (halfPowerCoefficient m : ℂ)*A*z^((m : ℂ)-1/2)

theorem complexHalfPrimitive_hasDerivAt (m : ℕ) (A : ℂ) {z : ℂ}
    (hz : z∈slitPlane) :
    HasDerivAt (complexHalfPrimitive (m+1) A) (complexHalfPrimitive m A z) z := by
  have he : ((m+1 : ℕ) : ℂ)-1/2=(m : ℂ)+1/2 := by push_cast; ring
  have hc : (halfPowerCoefficient (m+1) : ℂ)*((m : ℂ)+1/2)=
      (halfPowerCoefficient m : ℂ) := by
    have h := congrArg Complex.ofReal (halfPowerCoefficient_succ m)
    push_cast at h
    exact h
  have h := ((hasDerivAt_id z).cpow_const (c := (m : ℂ)+1/2) hz).const_mul
    ((halfPowerCoefficient (m+1) : ℂ)*A)
  convert h using 1
  · funext w
    simp only [complexHalfPrimitive,he,id_eq]
  · simp only [complexHalfPrimitive,id_eq,mul_one]
    rw [show (m : ℂ)+1/2-1=(m : ℂ)-1/2 by ring]
    linear_combination -(A*z^((m : ℂ)-1/2))*hc

theorem iteratedDeriv_complexHalfPrimitive (m j : ℕ) (hj : j≤m)
    (A : ℂ) {z : ℂ} (hz : z∈slitPlane) :
    iteratedDeriv j (complexHalfPrimitive m A) z=complexHalfPrimitive (m-j) A z := by
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [iteratedDeriv_succ']
      have heq : deriv (complexHalfPrimitive (m+1) A)=ᶠ[𝓝 z] complexHalfPrimitive m A := by
        filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
        exact (complexHalfPrimitive_hasDerivAt m A hw).deriv
      rw [heq.iteratedDeriv_eq j,ih m (by omega)]
      simp only [Nat.succ_sub_succ_eq_sub]

theorem complexHalfPrimitive_top (m : ℕ) (A : ℂ) {z : ℂ} (hz : z∈slitPlane) :
    iteratedDeriv m (complexHalfPrimitive m A) z=A/z^(1/2 : ℂ) := by
  rw [iteratedDeriv_complexHalfPrimitive m m le_rfl A hz]
  simp only [Nat.sub_self,complexHalfPrimitive,halfPowerCoefficient_zero,
    ofReal_one,one_mul,Nat.cast_zero,zero_sub,Complex.cpow_neg,div_eq_mul_inv]

theorem complexHalfPrimitive_analyticAt (m : ℕ) (A : ℂ) {z : ℂ} (hz : z∈slitPlane) :
    AnalyticAt ℂ (complexHalfPrimitive m A) z :=
  analyticAt_const.mul (analyticAt_id.cpow analyticAt_const hz)

theorem complexHalfPrimitive_continuousAt_zero (m : ℕ) (hm : 0<m) (A : ℂ) :
    ContinuousAt (complexHalfPrimitive m A) 0 := by
  have hr : 0<((m : ℂ)-1/2).re := by
    norm_num
    have h : (1 : ℝ)≤m := by exact_mod_cast hm
    linarith
  exact continuousAt_const.mul
    (Complex.continuousAt_cpow_const_of_re_pos (Or.inl (by simp)) hr)

@[simp] theorem complexHalfPrimitive_zero (m : ℕ) (A : ℂ) :
    complexHalfPrimitive m A 0=0 := by
  have h : (m : ℂ)-1/2≠0 := by
    intro he
    have h2 := congrArg Complex.re he
    norm_num at h2
    have hnat : (m : ℝ)=1/2 := by linarith
    have hm' : m<1 := by exact_mod_cast (show (m : ℝ)<1 by linarith)
    have hm : m=0 := by omega
    simp [hm] at he
  unfold complexHalfPrimitive
  rw [Complex.zero_cpow h,mul_zero]

def complexCorrectedLogPrimitive (m : ℕ) (C z : ℂ) : ℂ :=
  z^m/(m.factorial : ℂ)*(Complex.log z+C-(harmonic m : ℂ))

theorem complexCorrectedLogPrimitive_hasDerivAt (m : ℕ) (C : ℂ) {z : ℂ}
    (hz : z∈slitPlane) :
    HasDerivAt (complexCorrectedLogPrimitive (m+1) C)
      (complexCorrectedLogPrimitive m C z) z := by
  have hz0 := slitPlane_ne_zero hz
  have hm0 : ((m+1 : ℕ) : ℂ)≠0 := by exact_mod_cast Nat.succ_ne_zero m
  have hf0 : (m.factorial : ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero m
  have h := (((hasDerivAt_id z).pow (m+1)).div_const ((m+1).factorial : ℂ)).mul
    (((Complex.hasDerivAt_log hz).add_const C).sub_const (harmonic (m+1) : ℂ))
  convert h using 1
  · funext w
    rfl
  · simp only [complexCorrectedLogPrimitive,Nat.add_sub_cancel,id_eq,
      harmonic_succ,Nat.factorial_succ,Pi.pow_apply]
    push_cast
    rw [pow_succ]
    field_simp
    ring

theorem iteratedDeriv_complexCorrectedLogPrimitive (m j : ℕ) (hj : j≤m)
    (C : ℂ) {z : ℂ} (hz : z∈slitPlane) :
    iteratedDeriv j (complexCorrectedLogPrimitive m C) z=
      complexCorrectedLogPrimitive (m-j) C z := by
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [iteratedDeriv_succ']
      have heq : deriv (complexCorrectedLogPrimitive (m+1) C)=ᶠ[𝓝 z]
          complexCorrectedLogPrimitive m C := by
        filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
        exact (complexCorrectedLogPrimitive_hasDerivAt m C hw).deriv
      rw [heq.iteratedDeriv_eq j,ih m (by omega)]
      simp only [Nat.succ_sub_succ_eq_sub]

def complexLogMonomial (m : ℕ) (A z : ℂ) : ℂ :=
  A*z^m/(m.factorial : ℂ)*Complex.log z

theorem iteratedDeriv_complexLogMonomial (m j : ℕ) (hj : j≤m)
    (A : ℂ) {z : ℂ} (hz : z∈slitPlane) :
    iteratedDeriv j (complexLogMonomial m A) z=
      A*z^(m-j)/((m-j).factorial : ℂ)*
        (Complex.log z+(harmonic m : ℂ)-(harmonic (m-j) : ℂ)) := by
  have heq : complexLogMonomial m A=fun z => A*complexCorrectedLogPrimitive m
      (harmonic m : ℂ) z := by
    funext z
    simp only [complexLogMonomial,complexCorrectedLogPrimitive,add_sub_cancel_right]
    ring
  rw [heq,iteratedDeriv_const_mul_field,iteratedDeriv_complexCorrectedLogPrimitive m j hj _ hz]
  dsimp [complexCorrectedLogPrimitive]
  ring

theorem complexLogMonomial_pole (m : ℕ) (A : ℂ) {z : ℂ} (hz : z∈slitPlane) :
    iteratedDeriv (m+1) (complexLogMonomial m A) z=A/z := by
  have heq : iteratedDeriv m (complexLogMonomial m A)=ᶠ[𝓝 z]
      (fun w => A*(Complex.log w+(harmonic m : ℂ))) := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    simpa using iteratedDeriv_complexLogMonomial m m le_rfl A hw
  rw [iteratedDeriv_succ,heq.deriv_eq]
  simpa only [div_eq_mul_inv] using
    (((Complex.hasDerivAt_log hz).add_const (harmonic m : ℂ)).const_mul A).deriv

theorem complexLogMonomial_analyticAt (m : ℕ) (A : ℂ) {z : ℂ} (hz : z∈slitPlane) :
    AnalyticAt ℂ (complexLogMonomial m A) z :=
  ((analyticAt_const.mul (analyticAt_id.pow m)).div_const).mul (analyticAt_clog hz)

end
end BoundaryJets.Appendix


namespace BoundaryJets.Appendix
noncomputable section
open Complex Set Metric Filter Asymptotics
open scoped Topology
open BoundaryJets.RadialContinuation
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

theorem analyticAt_scalar_dslope {B : ℂ → ℂ} (hB : AnalyticAt ℂ B 0) :
    AnalyticAt ℂ (dslope B 0) 0 := by
  obtain ⟨r,hr,hnear⟩ := Metric.eventually_nhds_iff.mp hB.eventually_analyticAt
  have hd : DifferentiableOn ℂ B (ball 0 r) :=
    fun z hz => (hnear hz).differentiableAt.differentiableWithinAt
  exact ((Complex.differentiableOn_dslope (ball_mem_nhds _ hr)).mpr hd).analyticOnNhd
    isOpen_ball 0 (mem_ball_self hr)

theorem scalar_dslope_decomposition (B : ℂ → ℂ) (z : ℂ) :
    B z=B 0+z*dslope B 0 z := by
  have h := sub_smul_dslope B 0 z
  simp only [sub_zero,smul_eq_mul] at h
  linear_combination -h

theorem complexHalfPrimitive_mul_z (m : ℕ) (A : ℂ) {z : ℂ} (hz : z∈slitPlane) :
    z*complexHalfPrimitive m A z=((m : ℂ)+1/2)*complexHalfPrimitive (m+1) A z := by
  have hp : z^((m : ℂ)+1/2)=z*z^((m : ℂ)-1/2) := by
    rw [show (m : ℂ)+1/2=1+((m : ℂ)-1/2) by ring,
      Complex.cpow_add _ _ (slitPlane_ne_zero hz),Complex.cpow_one]
  have hc : (halfPowerCoefficient (m+1) : ℂ)*((m : ℂ)+1/2)=
      (halfPowerCoefficient m : ℂ) := by
    have h := congrArg Complex.ofReal (halfPowerCoefficient_succ m)
    push_cast at h
    exact h
  dsimp [complexHalfPrimitive]
  rw [show ((m+1 : ℕ) : ℂ)-1/2=(m : ℂ)+1/2 by push_cast; ring,hp]
  linear_combination -(A*z*z^((m : ℂ)-1/2))*hc

theorem half_product_split (B : ℂ → ℂ) (m : ℕ) (A : ℂ) {z : ℂ} (hz : z∈slitPlane) :
    B z*complexHalfPrimitive m A z=B 0*complexHalfPrimitive m A z+
      ((m : ℂ)+1/2)*(dslope B 0 z*complexHalfPrimitive (m+1) A z) := by
  have h := complexHalfPrimitive_mul_z m A hz
  rw [scalar_dslope_decomposition B z]
  linear_combination (dslope B 0 z)*h

theorem half_product_lower_limit {B : ℂ → ℂ} (hB : AnalyticAt ℂ B 0)
    (m j : ℕ) (hj : j<m) (A : ℂ) :
    Tendsto (fun z => iteratedDeriv j (fun w => B w*complexHalfPrimitive m A w) z)
      (𝓝[slitPlane] 0) (𝓝 0) := by
  let T (i : ℕ) (z : ℂ) := (j.choose i : ℂ)*iteratedDeriv i B z*
    complexHalfPrimitive (m-(j-i)) A z
  have hT (i : ℕ) (_hi : i∈Finset.range (j+1)) : Tendsto (T i) (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt (iteratedDeriv i B) 0 := by
      simpa only [iteratedDeriv_eq_iterate] using (hB.iterated_deriv i).continuousAt
    have hm : 0<m-(j-i) := by omega
    have hH := (complexHalfPrimitive_continuousAt_zero (m-(j-i)) hm A).tendsto
    simpa only [T,complexHalfPrimitive_zero,mul_zero] using
      ((hc.tendsto.const_mul (j.choose i : ℂ)).mul hH)
  have hs : Tendsto (fun z => ∑ i∈Finset.range (j+1),T i z) (𝓝 0) (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range (j+1)) hT
  apply (hs.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [nhdsWithin_le_nhds hB.eventually_analyticAt,
    self_mem_nhdsWithin] with z hBz hz
  rw [iteratedDeriv_fun_mul hBz.contDiffAt (complexHalfPrimitive_analyticAt m A hz).contDiffAt]
  apply Finset.sum_congr rfl
  intro i _
  dsimp [T]
  rw [iteratedDeriv_complexHalfPrimitive m (j-i) (by omega) A hz]

theorem half_product_top_limit {B : ℂ → ℂ} (hB : AnalyticAt ℂ B 0)
    (m : ℕ) (A : ℂ) :
    Tendsto (fun z => iteratedDeriv m (fun w => B w*complexHalfPrimitive m A w) z-
      B 0*A/z^(1/2 : ℂ)) (𝓝[slitPlane] 0) (𝓝 0) := by
  have hQ := analyticAt_scalar_dslope hB
  have ht := (half_product_lower_limit hQ (m+1) m (by omega) A).const_mul ((m : ℂ)+1/2)
  simp only [mul_zero] at ht
  apply ht.congr'
  filter_upwards [nhdsWithin_le_nhds hQ.eventually_analyticAt,
    self_mem_nhdsWithin] with z hQz hz
  have heq : (fun w => B w*complexHalfPrimitive m A w)=ᶠ[𝓝 z]
      (fun w => B 0*complexHalfPrimitive m A w+
        ((m : ℂ)+1/2)*(dslope B 0 w*complexHalfPrimitive (m+1) A w)) := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    exact half_product_split B m A hw
  rw [heq.iteratedDeriv_eq m,iteratedDeriv_fun_add
    (f := fun w => B 0*complexHalfPrimitive m A w)
    (g := fun w => ((m : ℂ)+1/2)*(dslope B 0 w*complexHalfPrimitive (m+1) A w))
    ((analyticAt_const.mul (complexHalfPrimitive_analyticAt m A hz)).contDiffAt)
    ((analyticAt_const.mul (hQz.mul (complexHalfPrimitive_analyticAt (m+1) A hz))).contDiffAt),
    iteratedDeriv_const_mul_field,iteratedDeriv_const_mul_field,
    complexHalfPrimitive_top m A hz]
  ring

theorem analytic_half_singularity_top_limit {P B : ℂ → ℂ}
    (hP : AnalyticAt ℂ P 0) (hB : AnalyticAt ℂ B 0) (m : ℕ) (A : ℂ) :
    Tendsto (fun z => iteratedDeriv m (fun w => P w+B w*complexHalfPrimitive m A w) z-
      B 0*A/z^(1/2 : ℂ)) (𝓝[slitPlane] 0) (𝓝 (iteratedDeriv m P 0)) := by
  have hp : Tendsto (iteratedDeriv m P) (𝓝[slitPlane] 0) (𝓝 (iteratedDeriv m P 0)) := by
    have hc : ContinuousAt (iteratedDeriv m P) 0 := by
      simpa only [iteratedDeriv_eq_iterate] using (hP.iterated_deriv m).continuousAt
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have ht := hp.add (half_product_top_limit hB m A)
  simp only [add_zero] at ht
  apply ht.congr'
  filter_upwards [nhdsWithin_le_nhds hP.eventually_analyticAt,
    nhdsWithin_le_nhds hB.eventually_analyticAt,self_mem_nhdsWithin] with z hPz hBz hz
  rw [iteratedDeriv_fun_add (f := P) (g := fun w => B w*complexHalfPrimitive m A w) hPz.contDiffAt
    (hBz.mul (complexHalfPrimitive_analyticAt m A hz)).contDiffAt]
  ring

end
end BoundaryJets.Appendix


namespace BoundaryJets.Appendix
noncomputable section
open Complex Set Filter Asymptotics
open scoped Topology
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def logarithmicWeight (z : ℂ) : ℝ := 1+‖Complex.log z‖

theorem one_isBigO_logarithmicWeight (L : Filter ℂ) :
    (fun _ : ℂ => (1 : ℝ)) =O[L] logarithmicWeight := by
  apply IsBigO.of_bound 1
  apply Eventually.of_forall
  intro z
  simp only [Real.norm_eq_abs,abs_one,logarithmicWeight,
    abs_of_nonneg (by positivity : 0≤1+‖Complex.log z‖),one_mul]
  linarith [norm_nonneg (Complex.log z)]

theorem clog_add_isBigO (C : ℂ) (L : Filter ℂ) :
    (fun z => Complex.log z+C) =O[L] logarithmicWeight := by
  apply IsBigO.of_bound (1+‖C‖)
  apply Eventually.of_forall
  intro z
  rw [Real.norm_eq_abs,abs_of_nonneg (by dsimp [logarithmicWeight]; positivity)]
  have h := norm_add_le (Complex.log z) C
  dsimp [logarithmicWeight]
  nlinarith [norm_nonneg (Complex.log z),norm_nonneg C]

theorem log_product_derivative_log_bound {B : ℂ → ℂ} (hB : AnalyticAt ℂ B 0)
    (m j : ℕ) (hj : j≤m) (A : ℂ) :
    (fun z => iteratedDeriv j (fun w => B w*complexLogMonomial m A w) z)
      =O[𝓝[slitPlane] 0] logarithmicWeight := by
  let C (i : ℕ) (z : ℂ) := (j.choose i : ℂ)*iteratedDeriv i B z*
    (A*z^(m-(j-i))/((m-(j-i)).factorial : ℂ))
  let T (i : ℕ) (z : ℂ) := C i z*
    (Complex.log z+((harmonic m : ℂ)-(harmonic (m-(j-i)) : ℂ)))
  have hT (i : ℕ) (_hi : i∈Finset.range (j+1)) :
      T i =O[𝓝[slitPlane] 0] logarithmicWeight := by
    have hc : ContinuousAt (C i) 0 := by
      have hi : ContinuousAt (iteratedDeriv i B) 0 := by
        simpa only [iteratedDeriv_eq_iterate] using (hB.iterated_deriv i).continuousAt
      exact (continuousAt_const.mul hi).mul
        ((continuousAt_const.mul (continuousAt_id.pow _)).div_const _)
    have h : C i =O[𝓝[slitPlane] 0] (fun _ => (1 : ℝ)) :=
      (hc.isBigO (F := ℝ)).mono nhdsWithin_le_nhds
    have hmul := h.mul (clog_add_isBigO
      ((harmonic m : ℂ)-(harmonic (m-(j-i)) : ℂ)) (𝓝[slitPlane] 0))
    simpa only [Pi.mul_apply,one_mul,T] using hmul
  have hs : (fun z => ∑ i∈Finset.range (j+1),T i z)
      =O[𝓝[slitPlane] 0] logarithmicWeight := by
    exact IsBigO.fun_sum hT
  apply hs.congr'
  · filter_upwards [nhdsWithin_le_nhds hB.eventually_analyticAt,
      self_mem_nhdsWithin] with z hBz hz
    rw [iteratedDeriv_fun_mul (f := B) (g := complexLogMonomial m A)
      hBz.contDiffAt (complexLogMonomial_analyticAt m A hz).contDiffAt]
    apply Finset.sum_congr rfl
    intro i _
    rw [iteratedDeriv_complexLogMonomial m (j-i) (by omega) A hz]
    dsimp [T,C]
    ring
  · rfl

theorem logarithmicWeight_along_ray {tau : ℂ} (htau : tau≠0) :
    (fun e : ℝ => logarithmicWeight (tau*(e : ℂ)))
      =O[𝓝[>] 0] (fun e => 1+|Real.log e|) := by
  apply IsBigO.of_bound (1+‖Complex.log tau‖)
  filter_upwards [self_mem_nhdsWithin] with e he
  rw [Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (by dsimp [logarithmicWeight]; positivity),
    abs_of_nonneg (by positivity : 0≤1+|Real.log e|)]
  unfold logarithmicWeight
  rw [Complex.log_mul_ofReal e he tau htau]
  have h := norm_add_le (Real.log e : ℂ) (Complex.log tau)
  rw [Complex.norm_real,Real.norm_eq_abs] at h
  nlinarith [abs_nonneg (Real.log e),norm_nonneg (Complex.log tau)]

end
end BoundaryJets.Appendix

