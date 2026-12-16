import IsingCommon.UISDCLocalA4RadialInverse

/-! Original-route support for the local collision period. The declaration-level source ranges and roles are recorded in a4-reuse-declarations.tsv. -/

namespace BoundaryJets.Appendix
noncomputable section
open Complex Filter Set Metric
open scoped Topology
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem scalar_family_disk_injOn {F : E × ℂ → ℂ} {U : Set E} {R : ℝ}
    (hF : ∀ eta ∈ U, ∀ z : ℂ, ‖z‖ < R → AnalyticAt ℂ F (eta,z))
    (hb : ∀ eta ∈ U, ∀ z : ℂ, ‖z‖ < R → ‖scalarCoordinateSlope F (eta,z)-1‖ ≤ 1/4)
    {eta : E} (heta : eta ∈ U) : InjOn (fun z : ℂ => F (eta,z)) (ball 0 R) := by
  apply scalar_disk_injOn
  · intro z hz
    exact (hF eta heta z (by simpa only [mem_ball,dist_zero_right] using hz)).curry_right.differentiableAt
  · intro z hz
    have hz' : ‖z‖ < R := by simpa only [mem_ball,dist_zero_right] using hz
    simpa only [scalarCoordinateSlope_eq_deriv (hF eta heta z hz')] using hb eta heta z hz'

theorem commonScalarInverse_left {F : E × ℂ → ℂ} {U : Set E} {R : ℝ}
    (hF : ∀ eta ∈ U, ∀ z : ℂ, ‖z‖ < R → AnalyticAt ℂ F (eta,z))
    (hb : ∀ eta ∈ U, ∀ z : ℂ, ‖z‖ < R → ‖scalarCoordinateSlope F (eta,z)-1‖ ≤ 1/4)
    {eta : E} (heta : eta ∈ U) {z : ℂ} (hz : ‖z‖ < R) :
    commonScalarInverse F R (eta,F (eta,z)) = z :=
  (scalar_family_disk_injOn hF hb heta).leftInvOn_invFunOn
    (by simpa only [mem_ball,dist_zero_right] using hz)

theorem commonScalarInverse_axis {F : E × ℂ → ℂ} {U : Set E} {R : ℝ} (hR : 0 < R)
    (hF : ∀ eta ∈ U, ∀ z : ℂ, ‖z‖ < R → AnalyticAt ℂ F (eta,z))
    (hb : ∀ eta ∈ U, ∀ z : ℂ, ‖z‖ < R → ‖scalarCoordinateSlope F (eta,z)-1‖ ≤ 1/4)
    (hF0 : ∀ eta ∈ U, F (eta,0) = 0) {eta : E} (heta : eta ∈ U) :
    commonScalarInverse F R (eta,0) = 0 := by
  have hh := commonScalarInverse_left hF hb heta (z := 0) (by simpa only [norm_zero] using hR)
  simpa only [hF0 eta heta] using hh

theorem commonScalarInverse_hasDerivAt_axis [CompleteSpace E]
    {F : E × ℂ → ℂ} {U : Set E} {R : ℝ} (hU : IsOpen U) (hR : 0 < R)
    (hF : ∀ eta ∈ U, ∀ z : ℂ, ‖z‖ < R → AnalyticAt ℂ F (eta,z))
    (hb : ∀ eta ∈ U, ∀ z : ℂ, ‖z‖ < R → ‖scalarCoordinateSlope F (eta,z)-1‖ ≤ 1/4)
    (hF0 : ∀ eta ∈ U, F (eta,0) = 0) {eta : E} (heta : eta ∈ U)
    (hFder : HasDerivAt (fun z : ℂ => F (eta,z)) 1 0) :
    HasDerivAt (fun z : ℂ => commonScalarInverse F R (eta,z)) 1 0 := by
  have hA := commonScalarInverse_analyticAt hU hR hF hb hF0 (a := (eta,0)) heta
    (by simpa only [norm_zero] using (show (0 : ℝ) < R/4 by positivity))
  have hder := hA.curry_right.differentiableAt.hasDerivAt
  have hcomp := hder.comp_of_eq (0 : ℂ) hFder (hF0 eta heta).symm
  have he : (fun z : ℂ => commonScalarInverse F R (eta,F (eta,z))) =ᶠ[𝓝 0] id := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hR] with z hz
    exact commonScalarInverse_left hF hb heta (by simpa only [mem_ball,dist_zero_right] using hz)
  have hid := (hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq he
  have hvalue : deriv (fun z : ℂ => commonScalarInverse F R (eta,z)) 0 = 1 := by
    simpa only [mul_one] using hcomp.unique hid
  simpa only [hvalue] using hder

end
end BoundaryJets.Appendix


namespace BoundaryJets.Appendix
noncomputable section
open Complex Filter Set Metric
open scoped Topology
open IsingBulk.Anisotropic.NegativeNormalForm
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem coordinateHadamard_identity_cylinder {G : E × ℂ → ℂ} {U : Set E} {R : ℝ}
    (hG : ∀ eta ∈ U, ∀ z : ℂ, ‖z‖ < R → AnalyticAt ℂ G (eta,z))
    (hG0 : ∀ eta ∈ U, G (eta,0) = 0) {eta : E} (heta : eta ∈ U)
    {z : ℂ} (hz : ‖z‖ < R) : G (eta,z) = z*coordinateHadamard G (eta,z) := by
  have hseg (s : ℝ) (hs : s ∈ Icc 0 1) :
      AnalyticAt ℂ G (coordinateContraction s (eta,z)) := by
    rw [coordinateContraction_apply]
    apply hG eta heta ((s : ℂ)*z)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) hs.2).trans_lt hz
  simpa only [hG0 eta heta,sub_zero] using coordinateHadamard_identity_on_segment (eta,z) hseg

end
end BoundaryJets.Appendix


namespace BoundaryJets.Appendix
noncomputable section
open Complex Filter Set Metric
open scoped Topology
open IsingBulk.Anisotropic.NegativeNormalForm
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def inverseRadialFactor (R : E × ℂ → ℂ) : E × ℂ → ℂ := coordinateHadamard R

theorem inverseRadialFactor_analyticAt_axis {R : E × ℂ → ℂ} {eta : E}
    (hR : AnalyticAt ℂ R (eta,0)) : AnalyticAt ℂ (inverseRadialFactor R) (eta,0) :=
  coordinateHadamard_analyticAt_axis eta hR

theorem inverseRadialFactor_center {R : E × ℂ → ℂ} {eta : E}
    (hR : AnalyticAt ℂ R (eta,0))
    (hRder : HasDerivAt (fun z : ℂ => R (eta,z)) 1 0) :
    inverseRadialFactor R (eta,0) = 1 := by
  rw [inverseRadialFactor,coordinateHadamard_axis_value]
  change scalarCoordinateSlope R (eta,0) = 1
  rw [scalarCoordinateSlope_eq_deriv hR]
  exact hRder.deriv

theorem inverseRadialFactor_identity {R : E × ℂ → ℂ} {U : Set E} {r : ℝ}
    (hR : ∀ eta ∈ U, ∀ z : ℂ, ‖z‖<r → AnalyticAt ℂ R (eta,z))
    (hR0 : ∀ eta ∈ U, R (eta,0)=0) {eta : E} (heta : eta∈U)
    {z : ℂ} (hz : ‖z‖<r) : R (eta,z)=z*inverseRadialFactor R (eta,z) :=
  coordinateHadamard_identity_cylinder hR hR0 heta hz

/-- The density after factoring out the entire radial monomial.  The two
complex scalars are respectively the external parameter and inverse radius. -/
def inverseRadialDensity (A unit : ℂ × E → ℂ) (R : E × ℂ → ℂ)
    (m : ℕ) (w : E × (ℂ × ℂ)) : ℂ :=
  A (w.2.1,R (w.1,w.2.2) • w.1) / unit (w.2.1,R (w.1,w.2.2) • w.1) *
    inverseRadialFactor R (w.1,w.2.2)^m * scalarCoordinateSlope R (w.1,w.2.2)

theorem inverseRadialDensity_analyticAt_axis {A unit : ℂ × E → ℂ}
    {R : E × ℂ → ℂ} {eta : E} (m : ℕ)
    (hA : AnalyticAt ℂ A (0,0)) (hunit : AnalyticAt ℂ unit (0,0))
    (hunit0 : unit (0,0) ≠ 0) (hR : AnalyticAt ℂ R (eta,0)) (hR0 : R (eta,0)=0) :
    AnalyticAt ℂ (inverseRadialDensity A unit R m) (eta,(0,0)) := by
  have hi : AnalyticAt ℂ (fun w : E × (ℂ × ℂ) => (w.1,w.2.2)) (eta,(0,0)) :=
    analyticAt_fst.prod (analyticAt_snd.comp analyticAt_snd)
  have hr : AnalyticAt ℂ (fun w : E × (ℂ × ℂ) => R (w.1,w.2.2)) (eta,(0,0)) := hR.comp_of_eq hi rfl
  have hp : AnalyticAt ℂ (fun w : E × (ℂ × ℂ) =>
      (w.2.1,R (w.1,w.2.2) • w.1)) (eta,(0,0)) :=
    (analyticAt_fst.comp analyticAt_snd).prod (hr.smul analyticAt_fst)
  have hp0 : (fun w : E × (ℂ × ℂ) =>
      (w.2.1,R (w.1,w.2.2) • w.1)) (eta,(0,0)) = (0,0) := by simp only [hR0,zero_smul]
  have hau := (hA.div hunit hunit0).comp_of_eq hp hp0
  exact (hau.mul (((inverseRadialFactor_analyticAt_axis hR).comp_of_eq hi rfl).pow m)).mul
    ((scalarCoordinateSlope_analyticAt hR).comp_of_eq hi rfl)

theorem inverseRadialDensity_center {A unit : ℂ × E → ℂ} {R : E × ℂ → ℂ}
    {eta : E} (m : ℕ) (hR : AnalyticAt ℂ R (eta,0)) (hR0 : R (eta,0)=0)
    (hRder : HasDerivAt (fun z : ℂ => R (eta,z)) 1 0) :
    inverseRadialDensity A unit R m (eta,(0,0)) = A (0,0)/unit (0,0) := by
  have hs : scalarCoordinateSlope R (eta,0) = 1 := by
    rw [scalarCoordinateSlope_eq_deriv hR]
    exact hRder.deriv
  simp only [inverseRadialDensity,hR0,zero_smul,inverseRadialFactor_center hR hRder,
    one_pow,mul_one,hs]

/-- The literal quotient identity after the change of radial variable. -/
theorem inverseRadialDensity_integrand {A unit D : ℂ × E → ℂ}
    {omega : E → ℂ} {R : E × ℂ → ℂ} {U : Set E} {r : ℝ}
    (hR : ∀ eta ∈ U, ∀ z : ℂ, ‖z‖<r → AnalyticAt ℂ R (eta,z))
    (hR0 : ∀ eta ∈ U, R (eta,0)=0) {eta : E} (heta : eta∈U)
    {z xi c : ℂ} (hxi : ‖xi‖<r) (m : ℕ)
    (hfactor : D (z,R (eta,xi) • eta) =
      (z-omega (R (eta,xi) • eta))*unit (z,R (eta,xi) • eta))
    (homega : omega (R (eta,xi) • eta) = -c*xi^2) :
    A (z,R (eta,xi) • eta) / D (z,R (eta,xi) • eta) *
      R (eta,xi)^m * scalarCoordinateSlope R (eta,xi) =
    xi^m * inverseRadialDensity A unit R m (eta,(z,xi)) / (z+c*xi^2) := by
  dsimp only [inverseRadialDensity]
  rw [hfactor,homega,inverseRadialFactor_identity hR hR0 heta hxi]
  simp only [neg_mul,sub_neg_eq_add,div_eq_mul_inv,mul_inv_rev,mul_pow]
  ring

end
end BoundaryJets.Appendix


namespace BoundaryJets.Appendix
noncomputable section
open Complex Filter Set Metric
open scoped Topology
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [NormedSpace ℂ E] in
theorem compact_axis_uniform_parameter {F : Type*} [NormedAddCommGroup F]
    {K : Set E} (hK : IsCompact K) {P : E × F → Prop}
    (hP : ∀ eta∈K,∀ᶠ w : E × F in 𝓝 (eta,0),P w) :
    ∃ U : Set E,IsOpen U ∧ K⊆U ∧ ∃ r : ℝ,0<r ∧
      ∀ eta∈U,∀ z : F,‖z‖<r → P (eta,z) := by
  have hp : {w : E × F | P w} ∈ (𝓝ˢ K) ×ˢ (𝓝 (0 : F)) := by
    apply hK.mem_nhdsSet_prod_of_forall
    intro eta heta
    rw [← nhds_prod_eq]
    exact hP eta heta
  obtain ⟨U,hU,V,hV,hUV⟩ := Filter.mem_prod_iff.mp hp
  obtain ⟨U0,hU0,hKU0,hU0U⟩ := mem_nhdsSet_iff_exists.mp hU
  obtain ⟨r,hr,hVr⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨U0,hU0,hKU0,r,hr,?_⟩
  intro eta heta z hz
  exact hUV ⟨hU0U heta,hVr (by simpa only [mem_ball,dist_zero_right] using hz)⟩

theorem uniform_inverse_density {A unit : ℂ × E → ℂ} {R : E × ℂ → ℂ}
    {K U : Set E} {r : ℝ} (hK : IsCompact K) (hU : IsOpen U) (hKU : K⊆U) (hr : 0<r)
    (hA : AnalyticAt ℂ A (0,0)) (hunit : AnalyticAt ℂ unit (0,0))
    (hunit0 : unit (0,0)≠0)
    (hR : ∀ eta∈U,∀ xi : ℂ,‖xi‖<r → AnalyticAt ℂ R (eta,xi))
    (hR0 : ∀ eta∈U,R (eta,0)=0) (m : ℕ) :
    ∃ V : Set E,IsOpen V ∧ K⊆V ∧ V⊆U ∧ ∃ rho : ℝ,0<rho ∧ rho≤r ∧
      ∀ eta∈V,∀ z xi : ℂ,‖z‖<rho → ‖xi‖<rho →
        AnalyticAt ℂ (inverseRadialDensity A unit R m) (eta,(z,xi)) ∧
        unit (z,R (eta,xi) • eta)≠0 := by
  let P : E × (ℂ × ℂ) → Prop := fun w =>
    w.1∈U ∧ AnalyticAt ℂ (inverseRadialDensity A unit R m) w ∧
      unit (w.2.1,R (w.1,w.2.2) • w.1)≠0
  have hP (eta : E) (heta : eta∈K) : ∀ᶠ w : E × (ℂ × ℂ) in 𝓝 (eta,0),P w := by
    have hReta := hR eta (hKU heta) 0 (by simpa only [norm_zero] using hr)
    have hzero := hR0 eta (hKU heta)
    have hden := inverseRadialDensity_analyticAt_axis m hA hunit hunit0 hReta hzero
    have hi : AnalyticAt ℂ (fun w : E × (ℂ × ℂ) => (w.1,w.2.2)) (eta,(0,0)) :=
      analyticAt_fst.prod (analyticAt_snd.comp analyticAt_snd)
    have hrr : AnalyticAt ℂ (fun w : E × (ℂ × ℂ) => R (w.1,w.2.2)) (eta,(0,0)) :=
      hReta.comp_of_eq hi rfl
    have hp : AnalyticAt ℂ (fun w : E × (ℂ × ℂ) =>
        (w.2.1,R (w.1,w.2.2) • w.1)) (eta,(0,0)) :=
      (analyticAt_fst.comp analyticAt_snd).prod (hrr.smul analyticAt_fst)
    have huc := hunit.comp_of_eq hp (by simp only [hzero,zero_smul])
    have hne : ∀ᶠ w : E × (ℂ × ℂ) in 𝓝 (eta,(0,0)),
        unit (w.2.1,R (w.1,w.2.2) • w.1)≠0 :=
      huc.continuousAt.eventually_ne (by simpa only [Function.comp_def,hzero,zero_smul] using hunit0)
    have hetaU : ∀ᶠ w : E × (ℂ × ℂ) in 𝓝 (eta,(0,0)),w.1∈U :=
      continuousAt_fst.eventually (hU.mem_nhds (hKU heta))
    exact hetaU.and (hden.eventually_analyticAt.and hne)
  obtain ⟨V,hV,hKV,rho,hrho,huniform⟩ := compact_axis_uniform_parameter hK hP
  refine ⟨V,hV,hKV,?_,min rho r,lt_min hrho hr,min_le_right _ _,?_⟩
  · intro eta heta
    exact (huniform eta heta 0 (by simpa only [norm_zero] using hrho)).1
  · intro eta heta z xi hz hxi
    exact (huniform eta heta (z,xi) (by
      rw [Prod.norm_def,max_lt_iff]
      exact ⟨hz.trans_le (min_le_left _ _),hxi.trans_le (min_le_left _ _)⟩)).2

end
end BoundaryJets.Appendix


namespace BoundaryJets.Appendix
noncomputable section
open Complex Filter Set Metric
open scoped Topology
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem radialStraightening_reflection {omega : E → ℂ} {c : ℂ} (hc : c≠0)
    (eta : E) (r : ℂ)
    (hpos : omega (r • eta)=-c*(radialStraightening omega c (eta,r))^2)
    (hneg : omega ((-r) • (-eta))=-c*(radialStraightening omega c (-eta,-r))^2) :
    radialStraightening omega c (-eta,-r)=-radialStraightening omega c (eta,r) := by
  by_cases hr : r=0
  · simp only [hr,neg_zero,radialStraightening_axis,neg_zero]
  · have hs (z : ℂ) : Complex.sqrt z^2=z :=
      Complex.cpow_nat_inv_pow z (n := 2) (by decide)
    have hneg' : omega (r • eta)=-c*(radialStraightening omega c (-eta,-r))^2 := by
      simpa only [neg_smul,smul_neg,neg_neg] using hneg
    have hn : (-c*r^2)*normalizedRadialSquare omega c (-eta,-r)=
        (-c*r^2)*normalizedRadialSquare omega c (eta,r) := by
      simpa only [radialStraightening,mul_pow,hs,neg_sq,mul_assoc] using
        hneg'.symm.trans hpos
    have hsq := mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr hc) (pow_ne_zero 2 hr)) hn
    simp only [radialStraightening,hsq,neg_mul]

theorem common_radial_inverse_reflection {omega : E → ℂ} {c : ℂ} (hc : c≠0)
    {U : Set E} {r : ℝ} (hr : 0<r)
    (hF : ∀ eta∈U,∀ z : ℂ,‖z‖<r → AnalyticAt ℂ (radialStraightening omega c) (eta,z))
    (hb : ∀ eta∈U,∀ z : ℂ,‖z‖<r →
      ‖scalarCoordinateSlope (radialStraightening omega c) (eta,z)-1‖≤1/4)
    (hquad : ∀ eta∈U,∀ z : ℂ,‖z‖<r →
      omega (z • eta)=-c*(radialStraightening omega c (eta,z))^2)
    {eta : E} (heta : eta∈U) (hnegEta : -eta∈U) {z : ℂ} (hz : ‖z‖<r/4) :
    commonScalarInverse (radialStraightening omega c) r (-eta,-z)=
      -commonScalarInverse (radialStraightening omega c) r (eta,z) := by
  let F := radialStraightening omega c
  let R := commonScalarInverse F r
  have hzero : ∀ eta∈U,F (eta,0)=0 := fun eta _ => radialStraightening_axis omega c eta
  obtain ⟨hpos,hposEq⟩ := commonScalarInverse_right hr hF hb hzero (w := (eta,z)) heta hz
  obtain ⟨hneg,hnegEq⟩ := commonScalarInverse_right hr hF hb hzero (w := (-eta,-z)) hnegEta
    (by simpa only [norm_neg] using hz)
  have hposN : ‖R (eta,z)‖<r := by simpa only [mem_ball,dist_zero_right] using hpos
  have hreflect := radialStraightening_reflection hc eta (R (eta,z))
    (hquad eta heta _ hposN) (hquad (-eta) hnegEta _ (by simpa only [norm_neg] using hposN))
  apply scalar_family_disk_injOn hF hb hnegEta hneg
    (by simpa only [mem_ball,dist_zero_right,norm_neg] using hposN)
  exact hnegEq.trans ((hreflect.trans (congrArg Neg.neg hposEq)).symm)

theorem scalarCoordinateSlope_reflection {R : E × ℂ → ℂ} {U : Set E} {r : ℝ}
    (hR : ∀ eta∈U,∀ z : ℂ,‖z‖<r → AnalyticAt ℂ R (eta,z))
    (hsym : ∀ eta∈U,∀ z : ℂ,‖z‖<r → R (-eta,-z)=-R (eta,z))
    {eta : E} (heta : eta∈U) (hnegEta : -eta∈U) {z : ℂ} (hz : ‖z‖<r) :
    scalarCoordinateSlope R (-eta,-z)=scalarCoordinateSlope R (eta,z) := by
  have hp := hR eta heta z hz
  have hn := hR (-eta) hnegEta (-z) (by simpa only [norm_neg] using hz)
  have he : (fun t : ℂ => R (-eta,-t))=ᶠ[𝓝 z] fun t => -R (eta,t) := by
    have hzmem : z∈ball (0 : ℂ) r := by simpa only [mem_ball,dist_zero_right] using hz
    filter_upwards [isOpen_ball.mem_nhds hzmem] with t ht
    exact hsym eta heta t (by simpa only [mem_ball,dist_zero_right] using ht)
  have hd1 := hn.curry_right.differentiableAt.hasDerivAt.comp z (hasDerivAt_neg z)
  have hd2 := hp.curry_right.differentiableAt.hasDerivAt.neg
  have hh := hd1.unique (hd2.congr_of_eventuallyEq he)
  rw [scalarCoordinateSlope_eq_deriv hn,scalarCoordinateSlope_eq_deriv hp]
  simpa only [mul_neg_one,neg_neg] using congrArg Neg.neg hh

theorem inverseRadialFactor_reflection {R : E × ℂ → ℂ} {U : Set E} {r : ℝ} (hr : 0<r)
    (hR : ∀ eta∈U,∀ z : ℂ,‖z‖<r → AnalyticAt ℂ R (eta,z))
    (hR0 : ∀ eta∈U,R (eta,0)=0)
    (hsym : ∀ eta∈U,∀ z : ℂ,‖z‖<r → R (-eta,-z)=-R (eta,z))
    {eta : E} (heta : eta∈U) (hnegEta : -eta∈U) {z : ℂ} (hz : ‖z‖<r) :
    inverseRadialFactor R (-eta,-z)=inverseRadialFactor R (eta,z) := by
  by_cases hz0 : z=0
  · subst z
    have hh := scalarCoordinateSlope_reflection hR hsym heta hnegEta
      (by simpa only [norm_zero] using hr : ‖(0 : ℂ)‖<r)
    simpa only [neg_zero,inverseRadialFactor,coordinateHadamard_axis_value,scalarCoordinateSlope] using hh
  · have hh := hsym eta heta z hz
    rw [inverseRadialFactor_identity hR hR0 hnegEta (by simpa only [norm_neg] using hz),
      inverseRadialFactor_identity hR hR0 heta hz] at hh
    have he : (-z)*inverseRadialFactor R (-eta,-z)=(-z)*inverseRadialFactor R (eta,z) := by
      simpa only [neg_mul] using hh
    exact mul_left_cancel₀ (neg_ne_zero.mpr hz0) he

theorem inverseRadialDensity_reflection {A unit : ℂ × E → ℂ} {R : E × ℂ → ℂ}
    {U : Set E} {r : ℝ} (hr : 0<r)
    (hR : ∀ eta∈U,∀ z : ℂ,‖z‖<r → AnalyticAt ℂ R (eta,z))
    (hR0 : ∀ eta∈U,R (eta,0)=0)
    (hsym : ∀ eta∈U,∀ z : ℂ,‖z‖<r → R (-eta,-z)=-R (eta,z))
    {eta : E} (heta : eta∈U) (hnegEta : -eta∈U) {xi : ℂ} (hxi : ‖xi‖<r)
    (z : ℂ) (m : ℕ) :
    inverseRadialDensity A unit R m (-eta,(z,-xi))=
      inverseRadialDensity A unit R m (eta,(z,xi)) := by
  simp only [inverseRadialDensity,hsym eta heta xi hxi,
    neg_smul,smul_neg,neg_neg,inverseRadialFactor_reflection hr hR hR0 hsym heta hnegEta hxi,
    scalarCoordinateSlope_reflection hR hsym heta hnegEta hxi]

end
end BoundaryJets.Appendix


namespace BoundaryJets.Appendix
noncomputable section
open Complex Filter Set Metric MeasureTheory
open IsingBulk.AnisoF002.RegularTail.C03
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem analyticAt_integral_of_compact_measurable_parameter
    {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [MeasurableSpace E] [BorelSpace E]
    {mu : Measure X} [IsFiniteMeasure mu] {g : X → E} {K : Set E}
    (hg : AEMeasurable g mu) (hK : IsCompact K) (hmu : ∀ᵐ x ∂mu,g x∈K)
    {F : ℂ × E → ℂ} {z0 : ℂ} (hF : ∀ v∈K,AnalyticAt ℂ F (z0,v)) :
    AnalyticAt ℂ (fun z : ℂ => ∫ x,F (z,g x) ∂mu) z0 := by
  have hnu : ∀ᵐ v ∂mu.map g,v∈K := (ae_map_iff hg hK.isClosed.measurableSet).2 hmu
  have hI := analyticAt_integral_of_joint_analytic (μ := mu.map g)
    (f := F) (g := id) hK hnu continuous_id hF
  obtain ⟨r,hr,hnear⟩ := joint_analytic_compact_parameter_disk (g := id) hK continuous_id hF
  apply hI.congr
  filter_upwards [Metric.closedBall_mem_nhds z0 hr] with z hz
  have hcont : ContinuousOn (fun v => F (z,v)) K := by
    intro v hv
    exact ((hnear z hz v hv).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  exact integral_map hg (integrable_of_carried_compact hK hnu hcont).aestronglyMeasurable

end
end BoundaryJets.Appendix


namespace BoundaryJets.Appendix
noncomputable section
open Complex Filter Set Metric MeasureTheory
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem analyticAt_compact_integral_bounded_weight
    {X E : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [MeasurableSpace E] [BorelSpace E]
    {mu : Measure X} [IsFiniteMeasure mu] {K : Set X} {g : X → E}
    (hK : IsCompact K) (hmu : ∀ᵐ x ∂mu,x∈K) (hg : Continuous g)
    {chi : X → ℂ} (hchi : AEMeasurable chi mu) {M : ℝ}
    (hbound : ∀ᵐ x ∂mu,‖chi x‖≤M)
    {F : ℂ × E → ℂ} {z0 : ℂ} (hF : ∀ x∈K,AnalyticAt ℂ F (z0,g x)) :
    AnalyticAt ℂ (fun z : ℂ => ∫ x,chi x*F (z,g x) ∂mu) z0 := by
  let G : X → E × ℂ := fun x => (g x,chi x)
  let L : Set (E × ℂ) := (g '' K) ×ˢ closedBall (0 : ℂ) M
  have hL : IsCompact L := (hK.image hg).prod (isCompact_closedBall _ _)
  have hG : AEMeasurable G mu := hg.measurable.aemeasurable.prodMk hchi
  have hmuL : ∀ᵐ x ∂mu,G x∈L := by
    filter_upwards [hmu,hbound] with x hx hb
    exact ⟨⟨x,hx,rfl⟩,by simpa only [mem_closedBall,dist_zero_right] using hb⟩
  let H : ℂ × (E × ℂ) → ℂ := fun w => w.2.2*F (w.1,w.2.1)
  have hH (w : E × ℂ) (hw : w∈L) : AnalyticAt ℂ H (z0,w) := by
    obtain ⟨x,hx,he⟩ := hw.1
    have hf : AnalyticAt ℂ F (z0,w.1) := by rw [← he];exact hF x hx
    exact (analyticAt_snd.comp analyticAt_snd).mul
      (hf.comp_of_eq (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)) rfl)
  exact analyticAt_integral_of_compact_measurable_parameter hG hL hmuL hH

end
end BoundaryJets.Appendix


namespace BoundaryJets.Appendix
noncomputable section
open Complex Filter Set Metric MeasureTheory Asymptotics
open IsingBulk.AnisoF002.NegativeHT.Angular
open IsingBulk.AnisoF002.NegativeHT
open scoped Topology BigOperators
set_option backward.isDefEq.respectTransparency false

def planeCollisionQuadratic (d : ℕ) (v : zeroSumDisplacements (d+1)) : ℂ :=
  ∑ i,(v : Fin (d+1) → ℂ) i^2

theorem planeCollisionQuadratic_smul (d : ℕ) (r : ℂ) (v : zeroSumDisplacements (d+1)) :
    planeCollisionQuadratic d (r • v)=r^2*planeCollisionQuadratic d v := by
  change (∑ i,(r*(v : Fin (d+1) → ℂ) i)^2)=_
  simp only [planeCollisionQuadratic,mul_pow,Finset.mul_sum]

theorem planeCollisionQuadratic_norm_le (d : ℕ) (v : zeroSumDisplacements (d+1)) :
    ‖planeCollisionQuadratic d v‖≤((d+1 : ℕ) : ℝ)*‖v‖^2 := by
  calc
    _ ≤ ∑ i,‖(v : Fin (d+1) → ℂ) i^2‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin (d+1),‖v‖^2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (v : Fin (d+1) → ℂ) i) 2
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem planeCollisionQuadratic_isBigO (d : ℕ) :
    planeCollisionQuadratic d=O[𝓝 0] (fun v : zeroSumDisplacements (d+1) => ‖v‖^2) := by
  apply IsBigO.of_bound ((d+1 : ℕ) : ℝ)
  exact Eventually.of_forall fun v => by
    simpa only [Real.norm_eq_abs,abs_pow,abs_norm] using planeCollisionQuadratic_norm_le d v

theorem complexPlaneEmbedding_quadratic {d : ℕ} (v : constrainedPlane d) :
    planeCollisionQuadratic d (complexPlaneEmbedding v)=(‖v‖^2 : ℝ) := by
  rw [constrained_norm_sq]
  simp only [planeCollisionQuadratic,complexPlaneEmbedding,← Complex.ofReal_pow,← Complex.ofReal_sum]

theorem complexPlaneEmbedding_norm_le {d : ℕ} (v : constrainedPlane d) :
    ‖complexPlaneEmbedding v‖≤‖v‖ := by
  change ‖(fun i : Fin (d+1) => ((v : Ambient d) i : ℂ))‖≤‖v‖
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr
  intro i
  rw [Complex.norm_real]
  exact PiLp.norm_apply_le (v : Ambient d) i

@[simp] theorem complexPlaneEmbedding_zero (d : ℕ) :
    complexPlaneEmbedding (0 : constrainedPlane d)=0 := by
  apply Subtype.ext
  funext i
  exact Complex.ofReal_zero

theorem complexPlaneEmbedding_angular_quadratic {d : ℕ} (theta : AngularSphere d) :
    planeCollisionQuadratic d (complexPlaneEmbedding theta.val)=1 := by
  rw [complexPlaneEmbedding_quadratic]
  have hn : ‖theta.val‖=1 := by simpa only [mem_sphere,dist_zero_right] using theta.property
  simp only [hn,one_pow,Complex.ofReal_one]

theorem collision_real_plane_nonzero_near {dim : ℕ}
    {D : ℂ × zeroSumDisplacements (dim+1) → ℂ} {d h : ℂ} (hh : h≠0)
    (herr : (fun p => D p-d*p.1-h*planeCollisionQuadratic dim p.2)=O[𝓝 0]
      collisionRemainderWeight) :
    ∃ delta : ℝ,0<delta ∧ ∀ v : constrainedPlane dim,0<‖v‖ → ‖v‖<delta →
      D (0,complexPlaneEmbedding v)≠0 := by
  obtain ⟨C,hC,hbound⟩ := herr.exists_pos
  have ht : Tendsto (fun v : constrainedPlane dim => ((0 : ℂ),complexPlaneEmbedding v))
      (𝓝 0) (𝓝 (0 : ℂ × zeroSumDisplacements (dim+1))) := by
    simpa only [complexPlaneEmbedding_zero,Prod.zero_eq_mk] using
      (continuous_const.prodMk (continuous_complexPlaneEmbedding dim)).continuousAt.tendsto
        (x := (0 : constrainedPlane dim))
  obtain ⟨r,hr,hnear⟩ := Metric.eventually_nhds_iff.mp (ht.eventually hbound.bound)
  let delta := min r (‖h‖/(2*(C+1)))
  have hn : 0<‖h‖ := norm_pos_iff.mpr hh
  have hden : 0<2*(C+1) := by positivity
  refine ⟨delta,lt_min hr (div_pos hn hden),?_⟩
  intro v hv hvd hzero
  have hvnear : dist v 0<r := by
    simpa only [dist_zero_right] using hvd.trans_le (min_le_left _ _)
  have hb := hnear hvnear
  have hb' : ‖D (0,complexPlaneEmbedding v)-h*(‖v‖^2 : ℝ)‖≤C*‖v‖^3 := by
    have hb0 : ‖D (0,complexPlaneEmbedding v)-h*(‖v‖^2 : ℝ)‖≤C*‖complexPlaneEmbedding v‖^3 := by
      simpa only [zero_mul,mul_zero,sub_zero,complexPlaneEmbedding_quadratic,collisionRemainderWeight,
        norm_zero,zero_pow (by decide : 2≠0),zero_add,Real.norm_eq_abs,abs_pow,abs_norm] using hb
    exact hb0.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (complexPlaneEmbedding_norm_le v) 3) hC.le)
  have hCv : C*‖v‖<‖h‖ := by
    have hh' := (lt_div_iff₀ hden).mp (hvd.trans_le (min_le_right _ _))
    nlinarith
  have hstrict := mul_lt_mul_of_pos_right hCv (sq_pos_of_pos hv)
  rw [hzero,zero_sub,norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_pow,abs_norm] at hb'
  nlinarith

theorem collision_real_annulus_regular {dim : ℕ}
    {A D : ℂ × zeroSumDisplacements (dim+1) → ℂ} {d h : ℂ}
    (hA : AnalyticAt ℂ A (0,0)) (hD : AnalyticAt ℂ D (0,0)) (hh : h≠0)
    (herr : (fun p => D p-d*p.1-h*planeCollisionQuadratic dim p.2)=O[𝓝 0]
      collisionRemainderWeight) :
    ∃ delta : ℝ,0<delta ∧ ∀ v : constrainedPlane dim,0<‖v‖ → ‖v‖<delta →
      AnalyticAt ℂ A (0,complexPlaneEmbedding v) ∧
      AnalyticAt ℂ D (0,complexPlaneEmbedding v) ∧ D (0,complexPlaneEmbedding v)≠0 := by
  obtain ⟨r,hr,hne⟩ := collision_real_plane_nonzero_near hh herr
  have ht : Tendsto (fun v : constrainedPlane dim => ((0 : ℂ),complexPlaneEmbedding v))
      (𝓝 0) (𝓝 (0,0)) := by
    simpa only [complexPlaneEmbedding_zero] using
      (continuous_const.prodMk (continuous_complexPlaneEmbedding dim)).continuousAt.tendsto
        (x := (0 : constrainedPlane dim))
  obtain ⟨s,hs,ha⟩ := Metric.eventually_nhds_iff.mp
    (ht.eventually (hA.eventually_analyticAt.and hD.eventually_analyticAt))
  refine ⟨min r s,lt_min hr hs,?_⟩
  intro v hv hvm
  have had := ha (by simpa only [dist_zero_right] using hvm.trans_le (min_le_right _ _))
  exact ⟨had.1,had.2,hne v hv (hvm.trans_le (min_le_left _ _))⟩

end
end BoundaryJets.Appendix


namespace BoundaryJets.Appendix
noncomputable section
open Complex Filter Set Metric MeasureTheory
open IsingBulk.AnisoF002.NegativeHT.Angular
open IsingBulk.AnisoF002.RegularTail.C03
open scoped Topology
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def angularIntervalIntegral (d : ℕ) (F : ℂ × (E × ℂ) → ℂ)
    (g : AngularSphere d → E) (a b : ℝ) (z : ℂ) : ℂ :=
  ∫ t : ℝ in a..b,∫ theta : AngularSphere d,F (z,(g theta,(t : ℂ))) ∂angularLaw d

theorem angularIntervalIntegral_analyticAt {d : ℕ} (hd : 0<d)
    {F : ℂ × (E × ℂ) → ℂ} {g : AngularSphere d → E} (hg : Continuous g)
    {a b : ℝ} (hab : a≤b) {z0 : ℂ}
    (hF : ∀ t∈Icc a b,∀ theta : AngularSphere d,AnalyticAt ℂ F (z0,(g theta,(t : ℂ)))) :
    AnalyticAt ℂ (angularIntervalIntegral d F g a b) z0 := by
  let : IsProbabilityMeasure (angularLaw d) := angularLaw_isProbability hd
  let mu : Measure (ℝ × AngularSphere d) := (volume.restrict (Icc a b)).prod (angularLaw d)
  let K : Set (ℝ × AngularSphere d) := (Icc a b) ×ˢ univ
  let G : ℝ × AngularSphere d → E × ℂ := fun p => (g p.2,(p.1 : ℂ))
  have hK : IsCompact K := isCompact_Icc.prod isCompact_univ
  have hG : Continuous G := (hg.comp continuous_snd).prodMk
    (Complex.continuous_ofReal.comp continuous_fst)
  have hmu : ∀ᵐ p ∂mu,p∈K := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)] with p hp
    exact ⟨hp,mem_univ _⟩
  have hf : ∀ p∈K,AnalyticAt ℂ F (z0,G p) := fun p hp => hF p.1 hp.1 p.2
  have hI := analyticAt_integral_of_joint_analytic (μ := mu) hK hmu hG hf
  obtain ⟨r,hr,hnear⟩ := joint_analytic_compact_parameter_disk hK hG hf
  apply hI.congr
  filter_upwards [Metric.closedBall_mem_nhds z0 hr] with z hz
  have hcont : ContinuousOn (fun p => F (z,G p)) K := by
    intro p hp
    exact ((hnear z hz p hp).continuousAt.comp
      (f := fun p : ℝ × AngularSphere d => (z,G p))
      (continuousAt_const.prodMk hG.continuousAt)).continuousWithinAt
  have hi := integrable_of_carried_compact hK hmu hcont
  have he := integral_prod (μ := volume.restrict (Icc a b)) (ν := angularLaw d)
    (fun p : ℝ × AngularSphere d => F (z,G p)) hi
  rw [angularIntervalIntegral,intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc]
  exact he

end
end BoundaryJets.Appendix


namespace BoundaryJets.Appendix.CommonHalfPlaneBeta
noncomputable section
open Set Metric

theorem slit_ratio_common_half_plane {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    InCommonOpenHalfPlane z 1 := by
  rcases Complex.mem_slitPlane_iff.mp hz with hr | hi
  · exact ⟨1, by simpa using hr, by norm_num⟩
  · let u : ℂ := 1 + (((z.re - 1) / z.im : ℝ) : ℂ) * Complex.I
    refine ⟨u, ?_, ?_⟩
    · have he : (u * z).re = 1 := by
        simp only [u, Complex.mul_re, Complex.add_re, Complex.one_re,
          Complex.ofReal_re, Complex.I_re, mul_zero, add_zero, Complex.add_im,
          Complex.one_im, Complex.mul_im, Complex.I_im, Complex.ofReal_im,
          mul_one, zero_add]
        field_simp
        ring
      rw [he]
      norm_num
    · simp [u]

/-- One fixed half-plane works on a complex neighborhood of every point
of the slit plane, with a lower bound on the entire positive real radius. -/
theorem slit_denominator_neighborhood {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧
      ∀ w ∈ ball z r, ∀ q : ℝ, 0 ≤ q → c * (1 + q) ≤ ‖w + q‖ := by
  obtain ⟨u, huz, hu⟩ := slit_ratio_common_half_plane hz
  have hu' : 0 < u.re := by simpa using hu
  have hu0 : u ≠ 0 := by intro he; simp [he] at hu'
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  let η := min (u * z).re u.re / 2
  have hη : 0 < η := half_pos (lt_min huz hu')
  have hηz : 2 * η ≤ (u * z).re := by dsimp [η]; linarith [min_le_left (u * z).re u.re]
  have hηu : 2 * η ≤ u.re := by dsimp [η]; linarith [min_le_right (u * z).re u.re]
  refine ⟨η / ‖u‖, η / ‖u‖, div_pos hη hn, div_pos hη hn, ?_⟩
  intro w hw q hq
  have hnw : ‖u * (w - z)‖ < η := by
    rw [norm_mul]
    have hw' : ‖w - z‖ < η / ‖u‖ := by simpa only [mem_ball, dist_eq_norm] using hw
    simpa only [mul_comm] using (lt_div_iff₀ hn).mp hw'
  have hre : η ≤ (u * w).re := by
    have he := Complex.abs_re_le_norm (u * (w - z))
    rw [mul_sub, Complex.sub_re] at he
    rw [mul_sub] at hnw
    have hh := (abs_le.mp he).1
    linarith
  have hbound : η * (1 + q) ≤ ‖u‖ * ‖w + (q : ℂ)‖ := by
    calc
      η * (1 + q) ≤ (u * (w + (q : ℂ))).re := by
        have he : (u * (w + (q : ℂ))).re = (u * w).re + u.re * q := by
          simp [mul_add]
        rw [he]
        nlinarith [mul_le_mul_of_nonneg_right (show η ≤ u.re by linarith) hq]
      _ ≤ ‖u * (w + (q : ℂ))‖ := Complex.re_le_norm _
      _ = _ := norm_mul _ _
  rw [div_mul_eq_mul_div, div_le_iff₀ hn]
  simpa only [mul_comm] using hbound

end
end BoundaryJets.Appendix.CommonHalfPlaneBeta


namespace BoundaryJets.Appendix
noncomputable section
open Complex Filter Set MeasureTheory
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem primitive_curve_integral {S : Set ℂ} {f G : ℂ → ℂ}
    (hG : ∀ z∈S,HasDerivWithinAt G (f z) S z)
    {gamma gamma' : ℝ → ℂ} {a b : ℝ} (hab : a≤b)
    (hgamma : ∀ t∈Icc a b,HasDerivWithinAt gamma (gamma' t) (Icc a b) t)
    (hmaps : MapsTo gamma (Icc a b) S)
    (hint : IntervalIntegrable (fun t : ℝ => gamma' t*f (gamma t)) volume a b) :
    (∫ t : ℝ in a..b,gamma' t*f (gamma t))=G (gamma b)-G (gamma a) := by
  have hchain (t : ℝ) (ht : t∈Icc a b) :
      HasDerivWithinAt (G ∘ gamma) (gamma' t*f (gamma t)) (Icc a b) t := by
    have hh := ((hG _ (hmaps ht)).hasFDerivWithinAt.restrictScalars ℝ).comp_hasDerivWithinAt
      t (hgamma t ht) hmaps
    change HasDerivWithinAt (G ∘ gamma) (gamma' t • f (gamma t)) (Icc a b) t at hh
    simpa only [smul_eq_mul] using hh
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (HasDerivWithinAt.continuousOn hchain)
    (fun t ht => (hchain t ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)) hint

theorem convex_curve_integral_endpoint_deformation {S : Set ℂ} (hS : Convex ℝ S)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f S)
    {gamma gamma' : ℝ → ℂ} (hgamma0 : gamma 0=0)
    (hgamma : ∀ t∈Icc (0 : ℝ) 1,HasDerivAt gamma (gamma' t) t)
    (hgamma' : ContinuousOn gamma' (Icc (0 : ℝ) 1))
    (hmaps : MapsTo gamma (Icc (0 : ℝ) 1) S)
    {b : ℂ} (hb : b∈S) :
    (∫ t : ℝ in 0..1,gamma' t*f (gamma t))=
      (∫ t : ℝ in 0..1,b*f (AffineMap.lineMap (0 : ℂ) b t))+
      (∫ t : ℝ in 0..1,(gamma 1-b)*f (AffineMap.lineMap b (gamma 1) t)) := by
  obtain ⟨G,hG⟩ := hS.exists_forall_hasDerivWithinAt hf
  have hzero : (0 : ℂ)∈S := hgamma0 ▸ hmaps ⟨le_rfl,zero_le_one⟩
  have hone : gamma 1∈S := hmaps ⟨zero_le_one,le_rfl⟩
  have hline1 : MapsTo (AffineMap.lineMap (0 : ℂ) b) (Icc (0 : ℝ) 1) S :=
    fun _ ht => hS.lineMap_mem hzero hb ht
  have hline2 : MapsTo (AffineMap.lineMap b (gamma 1)) (Icc (0 : ℝ) 1) S :=
    fun _ ht => hS.lineMap_mem hb hone ht
  have hgint : IntervalIntegrable (fun t : ℝ => gamma' t*f (gamma t)) volume 0 1 :=
    (hgamma'.mul (hf.continuousOn.comp (HasDerivAt.continuousOn hgamma) hmaps)).intervalIntegrable_of_Icc zero_le_one
  have hli1 : IntervalIntegrable
      (fun t : ℝ => b*f (AffineMap.lineMap (0 : ℂ) b t)) volume 0 1 :=
    (continuousOn_const.mul (hf.continuousOn.comp (by fun_prop) hline1)).intervalIntegrable_of_Icc zero_le_one
  have hli2 : IntervalIntegrable
      (fun t : ℝ => (gamma 1-b)*f (AffineMap.lineMap b (gamma 1) t)) volume 0 1 :=
    (continuousOn_const.mul (hf.continuousOn.comp (by fun_prop) hline2)).intervalIntegrable_of_Icc zero_le_one
  have h1 := primitive_curve_integral hG zero_le_one
    (fun t ht => (hgamma t ht).hasDerivWithinAt) hmaps hgint
  have h2 := primitive_curve_integral hG zero_le_one
    (gamma := AffineMap.lineMap (0 : ℂ) b) (gamma' := fun _ => b)
    (fun _ _ => by simpa only [sub_zero] using
      (AffineMap.hasDerivAt_lineMap (a := (0 : ℂ)) (b := b)).hasDerivWithinAt) hline1 hli1
  have h3 := primitive_curve_integral hG zero_le_one
    (gamma := AffineMap.lineMap b (gamma 1)) (gamma' := fun _ => gamma 1-b)
    (fun _ _ => AffineMap.hasDerivAt_lineMap.hasDerivWithinAt) hline2 hli2
  rw [h1,h2,h3,hgamma0,AffineMap.lineMap_apply_zero,AffineMap.lineMap_apply_one,
    AffineMap.lineMap_apply_zero,AffineMap.lineMap_apply_one]
  ring

end
end BoundaryJets.Appendix

