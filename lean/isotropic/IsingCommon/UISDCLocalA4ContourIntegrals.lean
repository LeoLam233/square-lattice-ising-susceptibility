import IsingCommon.UISDCLocalA4WedgeRegularity

/-! Original-route support for the local collision period. The declaration-level source ranges and roles are recorded in a4-reuse-declarations.tsv. -/

namespace BoundaryJets.Appendix
noncomputable section
open Complex Set Metric
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def positiveRadialWedge (q : ℝ) : Set ℂ := {xi | 0≤xi.re ∧ |xi.im|≤q*xi.re}

theorem positiveRadialWedge_convex (q : ℝ) : Convex ℝ (positiveRadialWedge q) := by
  intro x hx y hy a b ha hb _
  change 0≤(a • x+b • y).re ∧ |(a • x+b • y).im|≤q*(a • x+b • y).re
  simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),?_⟩
  calc
    |a*x.im+b*y.im|≤|a*x.im|+|b*y.im| := abs_add_le _ _
    _ = a*|x.im|+b*|y.im| := by rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
    _ ≤ a*(q*x.re)+b*(q*y.re) := add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
      (mul_le_mul_of_nonneg_left hy.2 hb)
    _ = q*(a*x.re+b*y.re) := by ring

theorem positiveRadialWedge_real {q t : ℝ} (hq : 0≤q) (ht : 0≤t) :
    (t : ℂ)∈positiveRadialWedge q := by
  exact ⟨ht,by simpa only [Complex.ofReal_im,abs_zero,Complex.ofReal_re] using mul_nonneg hq ht⟩

theorem positiveRadialWedge_mul_real {q t : ℝ} {z : ℂ} (ht : 0≤t)
    (hz : z∈positiveRadialWedge q) : (t : ℂ)*z∈positiveRadialWedge q := by
  change 0≤((t : ℂ)*z).re ∧ |((t : ℂ)*z).im|≤q*((t : ℂ)*z).re
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,add_zero,abs_mul,abs_of_nonneg ht]
  refine ⟨mul_nonneg ht hz.1,?_⟩
  calc
    t*|z.im|≤t*(q*z.re) := mul_le_mul_of_nonneg_left hz.2 ht
    _ = q*(t*z.re) := by ring

theorem near_one_mem_positiveRadialWedge {q e : ℝ} (hq : 0<q) (hehalf : e≤1/2)
    (heq : e≤q/2) {z : ℂ} (hz : ‖z-1‖<e) : z∈positiveRadialWedge q := by
  have hre := Complex.abs_re_le_norm (z-1)
  have him := Complex.abs_im_le_norm (z-1)
  simp only [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,sub_zero] at hre him
  have hzr : 1/2<z.re := by have := (abs_le.mp hre).1;linarith
  refine ⟨by linarith,?_⟩
  have hh : q/2≤q*z.re := by nlinarith
  exact (him.trans hz.le).trans (heq.trans hh)

theorem quadratic_real_nonneg_on_wedge {v : ℂ} (hv : 0<v.re)
    {q : ℝ} (hq : 0≤q) (hqhalf : q≤1/2)
    (hqv : 2*|v.im| *q≤v.re/2) {xi : ℂ}
    (hxi : xi∈positiveRadialWedge q) : 0≤(v*xi^2).re := by
  have hq2 : q^2≤1/4 := by nlinarith
  have hsq : xi.im^2≤q^2*xi.re^2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg xi.im) hxi.2 2
    simpa only [sq_abs,mul_pow] using hh
  have hcross : v.im*(2*xi.re*xi.im)≤2*|v.im| *q*xi.re^2 := by
    calc
      _ ≤ |v.im*(2*xi.re*xi.im)| := le_abs_self _
      _ = 2*|v.im| *xi.re*|xi.im| := by
        rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ)≤2),abs_of_nonneg hxi.1]
        ring
      _ ≤ 2*|v.im| *xi.re*(q*xi.re) :=
        mul_le_mul_of_nonneg_left hxi.2
          (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) hxi.1)
      _ = _ := by ring
  have hcoef : 0≤v.re*(1-q^2)-2*|v.im| *q := by
    have hh := mul_le_mul_of_nonneg_left hq2 hv.le
    linarith
  have hb : 0≤(v.re*(1-q^2)-2*|v.im| *q)*xi.re^2 := mul_nonneg hcoef (sq_nonneg _)
  have hsq' := mul_le_mul_of_nonneg_left hsq hv.le
  simp only [pow_two,Complex.mul_re,Complex.mul_im] at ⊢
  nlinarith

theorem exists_positiveRadialWedge {v : ℂ} (hv : 0<v.re) :
    ∃ q : ℝ,0<q ∧ q≤1/2 ∧ ∀ xi∈positiveRadialWedge q,0≤(v*xi^2).re := by
  let q := min (1/2) (v.re/(4*(|v.im|+1)))
  have hd : 0<4*(|v.im|+1) := by positivity
  have hq : 0<q := lt_min (by norm_num) (div_pos hv hd)
  have hqhalf : q≤1/2 := min_le_left _ _
  have hqd : q≤v.re/(4*(|v.im|+1)) := min_le_right _ _
  have hprod := (le_div_iff₀ hd).mp hqd
  have hqv : 2*|v.im| *q≤v.re/2 := by nlinarith
  exact ⟨q,hq,hqhalf,fun xi hxi => quadratic_real_nonneg_on_wedge hv hq.le hqhalf hqv hxi⟩

theorem common_half_plane_wedge_pole_exclusion {tau c : ℂ}
    (hplane : CommonHalfPlaneBeta.InCommonOpenHalfPlane tau c) :
    ∃ u : ℂ,∃ q e : ℝ,0<q ∧ 0<e ∧ e≤1/2 ∧ e≤q/2 ∧
      0<(u*tau).re ∧ 0<(u*c).re ∧
      (∀ z : ℂ,0<(u*z).re → z/c∈slitPlane) ∧
      ∀ z : ℂ,0<(u*z).re → ∀ xi∈positiveRadialWedge q,z+c*xi^2≠0 := by
  obtain ⟨u,htau,hc⟩ := hplane
  obtain ⟨q,hq,_,hquad⟩ := exists_positiveRadialWedge hc
  let e := min (1/2) (q/2)
  refine ⟨u,q,e,hq,lt_min (by norm_num) (half_pos hq),min_le_left _ _,min_le_right _ _,
    htau,hc,fun z hz => (CommonHalfPlaneBeta.common_half_plane_ratio_slit ⟨u,hz,hc⟩).2,?_⟩
  intro z hz xi hxi he
  have hh : 0<(u*(z+c*xi^2)).re := by
    rw [mul_add,← mul_assoc,Complex.add_re]
    exact add_pos_of_pos_of_nonneg hz (hquad xi hxi)
  simp only [he,mul_zero,Complex.zero_re] at hh
  exact (lt_irrefl 0) hh

end
end BoundaryJets.Appendix


namespace BoundaryJets.Appendix
noncomputable section
open Complex Filter Set Metric
open scoped Topology
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem commonScalarInverse_left_jacobian {F : E × ℂ → ℂ} {U : Set E} {r : ℝ}
    (hU : IsOpen U) (hr : 0<r)
    (hF : ∀ eta∈U,∀ z : ℂ,‖z‖<r → AnalyticAt ℂ F (eta,z))
    (hb : ∀ eta∈U,∀ z : ℂ,‖z‖<r → ‖scalarCoordinateSlope F (eta,z)-1‖≤1/4)
    (hF0 : ∀ eta∈U,F (eta,0)=0) {eta : E} (heta : eta∈U)
    {z : ℂ} (hz : ‖z‖<r) (himage : ‖F (eta,z)‖<r/4) :
    scalarCoordinateSlope (commonScalarInverse F r) (eta,F (eta,z))*
      scalarCoordinateSlope F (eta,z)=1 := by
  have hf := hF eta heta z hz
  have hi := commonScalarInverse_analyticAt hU hr hF hb hF0
    (a := (eta,F (eta,z))) heta himage
  have he : (fun t : ℂ => commonScalarInverse F r (eta,F (eta,t)))=ᶠ[𝓝 z] id := by
    have hzm : z∈ball (0 : ℂ) r := by simpa only [mem_ball,dist_zero_right] using hz
    filter_upwards [isOpen_ball.mem_nhds hzm] with t ht
    exact commonScalarInverse_left hF hb heta (by simpa only [mem_ball,dist_zero_right] using ht)
  have hcomp := hi.curry_right.differentiableAt.hasDerivAt.comp z
    hf.curry_right.differentiableAt.hasDerivAt
  have hid := (hasDerivAt_id z).congr_of_eventuallyEq he
  rw [scalarCoordinateSlope_eq_deriv hi,scalarCoordinateSlope_eq_deriv hf]
  exact hcomp.unique hid

theorem inverseRadialDensity_forward_integrand {A unit D : ℂ × E → ℂ}
    {omega : E → ℂ} {c : ℂ} {U : Set E} {r : ℝ}
    (hU : IsOpen U) (hr : 0<r)
    (hF : ∀ eta∈U,∀ z : ℂ,‖z‖<r → AnalyticAt ℂ (radialStraightening omega c) (eta,z))
    (hb : ∀ eta∈U,∀ z : ℂ,‖z‖<r →
      ‖scalarCoordinateSlope (radialStraightening omega c) (eta,z)-1‖≤1/4)
    {eta : E} (heta : eta∈U) {z s : ℂ} (hs : ‖s‖<r)
    (himage : ‖radialStraightening omega c (eta,s)‖<r/4)
    (hfactor : D (z,s • eta)=(z-omega (s • eta))*unit (z,s • eta))
    (hquad : omega (s • eta)=-c*(radialStraightening omega c (eta,s))^2)
    (m : ℕ) :
    let Phi := radialStraightening omega c
    let R := commonScalarInverse Phi r
    scalarCoordinateSlope Phi (eta,s)*
      (Phi (eta,s)^m*inverseRadialDensity A unit R m (eta,(z,Phi (eta,s)))/
        (z+c*Phi (eta,s)^2))=s^m*A (z,s • eta)/D (z,s • eta) := by
  let Phi := radialStraightening omega c
  let R := commonScalarInverse Phi r
  have hF0 : ∀ eta∈U,Phi (eta,0)=0 := fun eta _ => radialStraightening_axis omega c eta
  have hRa : ∀ eta∈U,∀ xi : ℂ,‖xi‖<r/4 → AnalyticAt ℂ R (eta,xi) :=
    fun eta heta xi hxi => commonScalarInverse_analyticAt hU hr hF hb hF0 heta hxi
  have hR0 : ∀ eta∈U,R (eta,0)=0 := fun eta heta => commonScalarInverse_axis hr hF hb hF0 heta
  have hleft : R (eta,Phi (eta,s))=s := commonScalarInverse_left hF hb heta hs
  have hj := commonScalarInverse_left_jacobian hU hr hF hb hF0 heta hs himage
  have hid := inverseRadialDensity_integrand (A := A) (unit := unit) (D := D)
    (omega := omega) (R := R) (z := z) (xi := Phi (eta,s)) (c := c) hRa hR0 heta himage m
    (by simpa only [hleft] using hfactor) (by simpa only [hleft] using hquad)
  change A (z,R (eta,Phi (eta,s)) • eta)/D (z,R (eta,Phi (eta,s)) • eta)*
    R (eta,Phi (eta,s))^m*scalarCoordinateSlope R (eta,Phi (eta,s))=_ at hid
  rw [hleft] at hid
  change scalarCoordinateSlope Phi (eta,s)*
    (Phi (eta,s)^m*inverseRadialDensity A unit R m (eta,(z,Phi (eta,s)))/
      (z+c*Phi (eta,s)^2))=s^m*A (z,s • eta)/D (z,s • eta)
  rw [← hid]
  calc
    _ = (s^m*A (z,s • eta)/D (z,s • eta))*
        (scalarCoordinateSlope R (eta,Phi (eta,s))*scalarCoordinateSlope Phi (eta,s)) := by ring
    _ = _ := by rw [hj,mul_one]

end
end BoundaryJets.Appendix


namespace BoundaryJets.Appendix
noncomputable section
open Complex Filter Set Metric MeasureTheory
open scoped Topology
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def radialImagePath (Phi : E × ℂ → ℂ) (eta : E) (a t : ℝ) : ℂ :=
  Phi (eta,((a*t : ℝ) : ℂ))

def radialImageVelocity (Phi : E × ℂ → ℂ) (eta : E) (a t : ℝ) : ℂ :=
  (a : ℂ)*scalarCoordinateSlope Phi (eta,((a*t : ℝ) : ℂ))

theorem radialImagePath_hasDerivAt {Phi : E × ℂ → ℂ} {eta : E} {a t : ℝ}
    (hPhi : AnalyticAt ℂ Phi (eta,((a*t : ℝ) : ℂ))) :
    HasDerivAt (radialImagePath Phi eta a) (radialImageVelocity Phi eta a t) t := by
  have hd : HasDerivAt (fun s : ℂ => Phi (eta,s))
      (scalarCoordinateSlope Phi (eta,((a*t : ℝ) : ℂ))) ((a : ℂ)*(t : ℂ)) := by
    rw [← ofReal_mul,scalarCoordinateSlope_eq_deriv hPhi]
    exact hPhi.curry_right.differentiableAt.hasDerivAt
  have hc := (hd.comp (t : ℂ) ((hasDerivAt_id (t : ℂ)).const_mul (a : ℂ))).comp_ofReal
  change HasDerivAt (fun x : ℝ => Phi (eta,((a*x : ℝ) : ℂ)))
    ((a : ℂ)*scalarCoordinateSlope Phi (eta,((a*t : ℝ) : ℂ))) t
  simpa only [Function.comp_def,ofReal_mul,mul_one,mul_comm] using hc

theorem radialImageVelocity_continuousOn {Phi : E × ℂ → ℂ} {eta : E} {a : ℝ}
    (hPhi : ∀ t∈Icc (0 : ℝ) 1,AnalyticAt ℂ Phi (eta,((a*t : ℝ) : ℂ))) :
    ContinuousOn (radialImageVelocity Phi eta a) (Icc (0 : ℝ) 1) := by
  intro t ht
  have hc := (scalarCoordinateSlope_analyticAt (hPhi t ht)).continuousAt.comp
    (f := fun t : ℝ => (eta,((a*t : ℝ) : ℂ))) (by fun_prop)
  exact (continuousAt_const.mul hc).continuousWithinAt

theorem radialStraightening_path_wedge {omega : E → ℂ} {c : ℂ} {eta : E}
    {q e a t : ℝ} (hq : 0<q) (hehalf : e≤1/2) (heq : e≤q/2)
    (ha : 0<a) (ht : t∈Icc (0 : ℝ) 1)
    (hroot : ‖Complex.sqrt (normalizedRadialSquare omega c (eta,((a*t : ℝ) : ℂ)))-1‖<e) :
    radialImagePath (radialStraightening omega c) eta a t∈positiveRadialWedge q ∧
      ‖radialImagePath (radialStraightening omega c) eta a t‖<2*a := by
  have hat : 0≤a*t := mul_nonneg ha.le ht.1
  have hta : a*t≤a := by nlinarith [ht.2]
  let root := Complex.sqrt (normalizedRadialSquare omega c (eta,((a*t : ℝ) : ℂ)))
  have hw : root∈positiveRadialWedge q := near_one_mem_positiveRadialWedge hq hehalf heq hroot
  have hnroot : ‖root‖<3/2 := by
    have hh : ‖root‖≤‖root-1‖+1 := by simpa only [sub_add_cancel,norm_one] using norm_add_le (root-1) 1
    linarith
  change ((a*t : ℝ) : ℂ)*root∈positiveRadialWedge q ∧ ‖((a*t : ℝ) : ℂ)*root‖<2*a
  refine ⟨positiveRadialWedge_mul_real hat hw,?_⟩
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hat]
  calc
    (a*t)*‖root‖≤a*‖root‖ := mul_le_mul_of_nonneg_right hta (norm_nonneg _)
    _ < a*(3/2) := mul_lt_mul_of_pos_left hnroot ha
    _ < 2*a := by linarith

theorem radial_image_contour_deformation {omega : E → ℂ} {c : ℂ} {eta : E}
    {a R q e : ℝ} (ha : 0<a) (hR : 2*a<R) (hq : 0<q)
    (hehalf : e≤1/2) (heq : e≤q/2)
    (hPhi : ∀ t∈Icc (0 : ℝ) 1,
      AnalyticAt ℂ (radialStraightening omega c) (eta,((a*t : ℝ) : ℂ)))
    (hroot : ∀ t∈Icc (0 : ℝ) 1,
      ‖Complex.sqrt (normalizedRadialSquare omega c (eta,((a*t : ℝ) : ℂ)))-1‖<e)
    {H : ℂ × ℂ → ℂ} {z : ℂ} (m : ℕ)
    (hH : ∀ xi : ℂ,‖xi‖<R → AnalyticAt ℂ H (z,xi))
    (hpoles : ∀ xi∈positiveRadialWedge q,z+c*xi^2≠0) :
    let Phi := radialStraightening omega c
    let gamma := radialImagePath Phi eta a
    let velocity := radialImageVelocity Phi eta a
    let f := fun xi : ℂ => xi^m*H (z,xi)/(z+c*xi^2)
    (∫ t : ℝ in 0..1,velocity t*f (gamma t))=
      (∫ t : ℝ in 0..1,(a : ℂ)*f (AffineMap.lineMap (0 : ℂ) (a : ℂ) t))+
      (∫ t : ℝ in 0..1,(gamma 1-(a : ℂ))*f (AffineMap.lineMap (a : ℂ) (gamma 1) t)) := by
  let S : Set ℂ := positiveRadialWedge q ∩ closedBall 0 (2*a)
  have hS : Convex ℝ S := (positiveRadialWedge_convex q).inter (convex_closedBall _ _)
  have hf : DifferentiableOn ℂ (fun xi : ℂ => xi^m*H (z,xi)/(z+c*xi^2)) S := by
    intro xi hxi
    have hn : ‖xi‖<R := (show ‖xi‖≤2*a by simpa only [mem_closedBall,dist_zero_right] using hxi.2).trans_lt hR
    exact (((analyticAt_id.pow m).mul (hH xi hn).curry_right).div
      (analyticAt_const.add (analyticAt_const.mul (analyticAt_id.pow 2)))
      (hpoles xi hxi.1)).differentiableAt.differentiableWithinAt
  have hg0 : radialImagePath (radialStraightening omega c) eta a 0=0 := by
    simp only [radialImagePath,mul_zero,ofReal_zero,radialStraightening_axis]
  have hgmap : MapsTo (radialImagePath (radialStraightening omega c) eta a)
      (Icc (0 : ℝ) 1) S := by
    intro t ht
    obtain ⟨hw,hn⟩ := radialStraightening_path_wedge hq hehalf heq ha ht (hroot t ht)
    exact ⟨hw,by simpa only [mem_closedBall,dist_zero_right] using hn.le⟩
  have hb : (a : ℂ)∈S := ⟨positiveRadialWedge_real hq.le ha.le,by
    simpa only [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha] using
      (show a≤2*a by linarith)⟩
  exact convex_curve_integral_endpoint_deformation hS hf hg0
    (fun t ht => radialImagePath_hasDerivAt (hPhi t ht))
    (radialImageVelocity_continuousOn hPhi) hgmap hb

end
end BoundaryJets.Appendix


namespace BoundaryJets.Appendix
noncomputable section
open Complex Filter Set Metric MeasureTheory
open IsingBulk.AnisoF002.NegativeHT.Angular
open scoped Topology
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def radialEndpoint (Phi : E × ℂ → ℂ) (a : ℝ) (w : E × ℂ) : ℂ :=
  (a : ℂ)+w.2*(Phi (w.1,(a : ℂ))-(a : ℂ))

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem radialEndpoint_eq_lineMap (Phi : E × ℂ → ℂ) (eta : E) (a t : ℝ) :
    radialEndpoint Phi a (eta,(t : ℂ))=
      AffineMap.lineMap (a : ℂ) (Phi (eta,(a : ℂ))) t := by
  simp only [radialEndpoint,AffineMap.lineMap_apply,Complex.real_smul,vsub_eq_sub,vadd_eq_add]
  ring

theorem radialEndpoint_analyticAt {Phi : E × ℂ → ℂ} {eta : E} {a : ℝ} (t : ℂ)
    (hPhi : AnalyticAt ℂ Phi (eta,(a : ℂ))) :
    AnalyticAt ℂ (radialEndpoint Phi a) (eta,t) := by
  exact analyticAt_const.add (analyticAt_snd.mul
    ((hPhi.comp_of_eq (analyticAt_fst.prod analyticAt_const) rfl).sub analyticAt_const))

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem radialEndpoint_bounds {Phi : E × ℂ → ℂ} {eta : E} {a t : ℝ}
    (ha : 0<a) (ht : t∈Icc (0 : ℝ) 1)
    (hclose : ‖Phi (eta,(a : ℂ))-(a : ℂ)‖<a/2) :
    0<(radialEndpoint Phi a (eta,(t : ℂ))).re ∧
      ‖radialEndpoint Phi a (eta,(t : ℂ))‖<2*a := by
  have hnear : ‖radialEndpoint Phi a (eta,(t : ℂ))-(a : ℂ)‖<a/2 := by
    rw [radialEndpoint,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans_lt (by simpa only [one_mul] using hclose)
  have hre := Complex.abs_re_le_norm (radialEndpoint Phi a (eta,(t : ℂ))-(a : ℂ))
  simp only [Complex.sub_re,Complex.ofReal_re] at hre
  have hn : ‖radialEndpoint Phi a (eta,(t : ℂ))‖≤
      ‖radialEndpoint Phi a (eta,(t : ℂ))-(a : ℂ)‖+a := by
    simpa only [sub_add_cancel,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha] using
      norm_add_le (radialEndpoint Phi a (eta,(t : ℂ))-(a : ℂ)) (a : ℂ)
  exact ⟨by have := (abs_le.mp hre).1;linarith,by linarith⟩

def angularEndpointIntegrand (H : E × (ℂ × ℂ) → ℂ) (Phi : E × ℂ → ℂ)
    (a : ℝ) (c : ℂ) (m : ℕ) (w : ℂ × (E × ℂ)) : ℂ :=
  (Phi (w.2.1,(a : ℂ))-(a : ℂ))*radialEndpoint Phi a w.2^m*
    H (w.2.1,(w.1,radialEndpoint Phi a w.2))/(w.1+c*radialEndpoint Phi a w.2^2)

theorem angularEndpointIntegrand_analyticAt {H : E × (ℂ × ℂ) → ℂ}
    {Phi : E × ℂ → ℂ} {eta : E} {a : ℝ} {c z t : ℂ} (m : ℕ)
    (hPhi : AnalyticAt ℂ Phi (eta,(a : ℂ)))
    (hH : AnalyticAt ℂ H (eta,(z,radialEndpoint Phi a (eta,t))))
    (hne : z+c*radialEndpoint Phi a (eta,t)^2≠0) :
    AnalyticAt ℂ (angularEndpointIntegrand H Phi a c m) (z,(eta,t)) := by
  have hx : AnalyticAt ℂ (fun w : ℂ × (E × ℂ) => radialEndpoint Phi a w.2) (z,(eta,t)) :=
    (radialEndpoint_analyticAt t hPhi).comp_of_eq analyticAt_snd rfl
  have hp : AnalyticAt ℂ (fun w : ℂ × (E × ℂ) => Phi (w.2.1,(a : ℂ))-(a : ℂ))
      (z,(eta,t)) :=
    (hPhi.comp_of_eq ((analyticAt_fst.comp analyticAt_snd).prod analyticAt_const) rfl).sub analyticAt_const
  have hh := hH.comp_of_eq
    ((analyticAt_fst.comp analyticAt_snd).prod (analyticAt_fst.prod hx)) rfl
  exact ((hp.mul (hx.pow m)).mul hh).div
    (analyticAt_fst.add (analyticAt_const.mul (hx.pow 2))) hne

theorem angularEndpointIntegral_analyticAt {d : ℕ} (hd : 0<d)
    {H : E × (ℂ × ℂ) → ℂ} {Phi : E × ℂ → ℂ} {g : AngularSphere d → E}
    (hg : Continuous g) {a R : ℝ} (ha : 0<a) (hR : 2*a<R) {c : ℂ} (hc : c≠0)
    (m : ℕ) (hPhi : ∀ theta,AnalyticAt ℂ Phi (g theta,(a : ℂ)))
    (hclose : ∀ theta,‖Phi (g theta,(a : ℂ))-(a : ℂ)‖<a/2)
    (hH : ∀ theta,∀ xi : ℂ,‖xi‖<R → AnalyticAt ℂ H (g theta,(0,xi))) :
    AnalyticAt ℂ (angularIntervalIntegral d (angularEndpointIntegrand H Phi a c m) g 0 1) 0 := by
  apply angularIntervalIntegral_analyticAt hd hg zero_le_one
  intro t ht theta
  have hb := radialEndpoint_bounds ha ht (hclose theta)
  have hn : radialEndpoint Phi a (g theta,(t : ℂ))≠0 := by
    intro he
    simpa only [he,Complex.zero_re,lt_self_iff_false] using hb.1
  have hx : AnalyticAt ℂ (fun w : ℂ × (E × ℂ) => radialEndpoint Phi a w.2)
      (0,(g theta,(t : ℂ))) :=
    (radialEndpoint_analyticAt (t : ℂ) (hPhi theta)).comp_of_eq analyticAt_snd rfl
  have hp : AnalyticAt ℂ (fun w : ℂ × (E × ℂ) => Phi (w.2.1,(a : ℂ))-(a : ℂ))
      (0,(g theta,(t : ℂ))) :=
    ((hPhi theta).comp_of_eq
      ((analyticAt_fst.comp analyticAt_snd).prod analyticAt_const) rfl).sub analyticAt_const
  have hh := (hH theta _ (hb.2.trans hR)).comp_of_eq
    ((analyticAt_fst.comp analyticAt_snd).prod (analyticAt_fst.prod hx)) rfl
  exact ((hp.mul (hx.pow m)).mul hh).div
    (analyticAt_fst.add (analyticAt_const.mul (hx.pow 2)))
    (by simpa only [zero_add] using mul_ne_zero hc (pow_ne_zero 2 hn))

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

theorem angularInterval_product_integrable {d : ℕ} (hd : 0<d)
    {F : ℂ × (E × ℂ) → ℂ} {g : AngularSphere d → E} (hg : Continuous g)
    {a b : ℝ} {z : ℂ}
    (hF : ∀ t∈Icc a b,∀ theta : AngularSphere d,AnalyticAt ℂ F (z,(g theta,(t : ℂ)))) :
    Integrable (fun p : ℝ × AngularSphere d => F (z,(g p.2,(p.1 : ℂ))))
      ((volume.restrict (Icc a b)).prod (angularLaw d)) := by
  let : IsProbabilityMeasure (angularLaw d) := angularLaw_isProbability hd
  let K : Set (ℝ × AngularSphere d) := Icc a b ×ˢ univ
  have hmu : ∀ᵐ p ∂(volume.restrict (Icc a b)).prod (angularLaw d),p∈K := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)] with p hp
    exact ⟨hp,mem_univ _⟩
  apply integrable_of_carried_compact (isCompact_Icc.prod isCompact_univ) hmu
  intro p hp
  apply ((hF p.1 hp.1 p.2).continuousAt.comp
    (f := fun p : ℝ × AngularSphere d => (z,(g p.2,(p.1 : ℂ))))
    (continuousAt_const.prodMk ((hg.continuousAt.comp continuousAt_snd).prodMk
      (Complex.continuous_ofReal.continuousAt.comp continuousAt_fst)))).continuousWithinAt

theorem angularIntervalIntegral_eq_product {d : ℕ} (hd : 0<d)
    {F : ℂ × (E × ℂ) → ℂ} {g : AngularSphere d → E} (hg : Continuous g)
    {a b : ℝ} (hab : a≤b) {z : ℂ}
    (hF : ∀ t∈Icc a b,∀ theta : AngularSphere d,AnalyticAt ℂ F (z,(g theta,(t : ℂ)))) :
    angularIntervalIntegral d F g a b z=
      ∫ p : ℝ × AngularSphere d,F (z,(g p.2,(p.1 : ℂ)))
        ∂(volume.restrict (Icc a b)).prod (angularLaw d) := by
  let : IsProbabilityMeasure (angularLaw d) := angularLaw_isProbability hd
  rw [integral_prod _ (angularInterval_product_integrable hd hg hF),
    angularIntervalIntegral,intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc]

theorem angularIntervalIntegral_add {d : ℕ} (hd : 0<d)
    {F G : ℂ × (E × ℂ) → ℂ} {g : AngularSphere d → E} (hg : Continuous g)
    {a b : ℝ} (hab : a≤b) {z : ℂ}
    (hF : ∀ t∈Icc a b,∀ theta : AngularSphere d,AnalyticAt ℂ F (z,(g theta,(t : ℂ))))
    (hG : ∀ t∈Icc a b,∀ theta : AngularSphere d,AnalyticAt ℂ G (z,(g theta,(t : ℂ)))) :
    angularIntervalIntegral d (F+G) g a b z=
      angularIntervalIntegral d F g a b z+angularIntervalIntegral d G g a b z := by
  rw [angularIntervalIntegral_eq_product hd hg hab (fun t ht theta => (hF t ht theta).add (hG t ht theta)),
    angularIntervalIntegral_eq_product hd hg hab hF,angularIntervalIntegral_eq_product hd hg hab hG]
  exact integral_add (angularInterval_product_integrable hd hg hF)
    (angularInterval_product_integrable hd hg hG)

theorem angularIntervalIntegral_eq_angle_first {d : ℕ} (hd : 0<d)
    {F : ℂ × (E × ℂ) → ℂ} {g : AngularSphere d → E} (hg : Continuous g)
    {a b : ℝ} (hab : a≤b) {z : ℂ}
    (hF : ∀ t∈Icc a b,∀ theta : AngularSphere d,AnalyticAt ℂ F (z,(g theta,(t : ℂ)))) :
    angularIntervalIntegral d F g a b z=
      ∫ theta : AngularSphere d,(∫ t : ℝ in a..b,F (z,(g theta,(t : ℂ)))) ∂angularLaw d := by
  let : IsProbabilityMeasure (angularLaw d) := angularLaw_isProbability hd
  rw [angularIntervalIntegral_eq_product hd hg hab hF,
    integral_prod_symm _ (angularInterval_product_integrable hd hg hF)]
  apply integral_congr_ae
  exact Eventually.of_forall fun theta => by
    change (∫ t : ℝ in Icc a b,F (z,(g theta,(t : ℂ))))=
      ∫ t : ℝ in a..b,F (z,(g theta,(t : ℂ)))
    rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc]

theorem angularIntervalIntegral_deformation {d : ℕ} (hd : 0<d)
    {F G H : ℂ × (E × ℂ) → ℂ} {g : AngularSphere d → E} (hg : Continuous g)
    {a b : ℝ} (hab : a≤b) {z : ℂ}
    (hF : ∀ t∈Icc a b,∀ theta : AngularSphere d,AnalyticAt ℂ F (z,(g theta,(t : ℂ))))
    (hG : ∀ t∈Icc a b,∀ theta : AngularSphere d,AnalyticAt ℂ G (z,(g theta,(t : ℂ))))
    (hH : ∀ t∈Icc a b,∀ theta : AngularSphere d,AnalyticAt ℂ H (z,(g theta,(t : ℂ))))
    (he : ∀ theta : AngularSphere d,
      (∫ t : ℝ in a..b,F (z,(g theta,(t : ℂ))))=
        (∫ t : ℝ in a..b,G (z,(g theta,(t : ℂ))))+
        (∫ t : ℝ in a..b,H (z,(g theta,(t : ℂ))))) :
    angularIntervalIntegral d F g a b z=
      angularIntervalIntegral d G g a b z+angularIntervalIntegral d H g a b z := by
  have hpoint (theta : AngularSphere d) :
      (∫ t : ℝ in a..b,F (z,(g theta,(t : ℂ))))=
        ∫ t : ℝ in a..b,(G+H) (z,(g theta,(t : ℂ))) := by
    have hi (J : ℂ × (E × ℂ) → ℂ)
        (hJ : ∀ t∈Icc a b,AnalyticAt ℂ J (z,(g theta,(t : ℂ)))) :
        IntervalIntegrable (fun t : ℝ => J (z,(g theta,(t : ℂ)))) volume a b := by
      apply ContinuousOn.intervalIntegrable_of_Icc hab
      intro t ht
      exact ((hJ t ht).continuousAt.comp
        (f := fun t : ℝ => (z,(g theta,(t : ℂ)))) (by fun_prop)).continuousWithinAt
    rw [he theta]
    exact (intervalIntegral.integral_add (hi G (fun t ht => hG t ht theta))
      (hi H (fun t ht => hH t ht theta))).symm
  calc
    _ = angularIntervalIntegral d (G+H) g a b z := by
      rw [angularIntervalIntegral_eq_angle_first hd hg hab hF,
        angularIntervalIntegral_eq_angle_first hd hg hab
          (fun t ht theta => (hG t ht theta).add (hH t ht theta))]
      exact integral_congr_ae (Eventually.of_forall hpoint)
    _ = _ := angularIntervalIntegral_add hd hg hab hG hH

end
end BoundaryJets.Appendix


namespace BoundaryJets.Appendix
noncomputable section
open Complex Set Metric Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

def stieltjesAmplitude (B : ℂ × ℂ → ℂ) (c z : ℂ) : ℂ := B (z,-z/c)

theorem stieltjesAmplitude_analyticAt {B : ℂ × ℂ → ℂ} {c : ℂ}
    (hB : AnalyticAt ℂ B 0) : AnalyticAt ℂ (stieltjesAmplitude B c) 0 := by
  exact hB.comp_of_eq (analyticAt_id.prod (analyticAt_id.neg.div_const)) (by simp)

@[simp] theorem stieltjesAmplitude_zero (B : ℂ × ℂ → ℂ) (c : ℂ) :
    stieltjesAmplitude B c 0=B 0 := by simp [stieltjesAmplitude,Prod.zero_eq_mk]

theorem exists_stieltjes_graph_division {B : ℂ × ℂ → ℂ} {c : ℂ}
    (hB : AnalyticAt ℂ B 0) :
    ∃ Q : ℂ × ℂ → ℂ,AnalyticAt ℂ Q 0 ∧
      ∀ᶠ p : ℂ × ℂ in 𝓝 0,
        B p-stieltjesAmplitude B c p.1=(p.2+p.1/c)*Q p := by
  have hg : AnalyticAt ℂ (fun z : ℂ => -z/c) 0 := analyticAt_id.neg.div_const
  have hf : AnalyticAt ℂ B ((0 : ℂ),-(0 : ℂ)/c) := by
    simpa only [neg_zero,zero_div,Prod.zero_eq_mk] using hB
  obtain ⟨Q,hQ,_,he⟩ := exists_joint_moving_graph_division hf hg
  refine ⟨Q,by simpa only [neg_zero,zero_div,Prod.zero_eq_mk] using hQ,?_⟩
  simpa only [neg_zero,zero_div,Prod.zero_eq_mk,stieltjesAmplitude,
    neg_div,sub_neg_eq_add] using he

def stieltjesRegularRemainder (Q : ℂ × ℂ → ℂ) (c : ℂ) (m : ℕ) (b : ℝ)
    (z : ℂ) : ℂ := ∫ t : ℝ in 0..b,(2/c)*(t : ℂ)^m*Q (z,(t : ℂ)^2)

/-- A small real radial segment is produced from joint analyticity alone.
The actual regular remainder integral is analytic at zero for every
smaller cutoff and every natural radial weight. -/
theorem stieltjesRegularRemainder_analyticAt {Q : ℂ × ℂ → ℂ}
    (hQ : AnalyticAt ℂ Q 0) (c : ℂ) (m : ℕ) :
    ∃ delta : ℝ,0<delta ∧ ∀ b : ℝ,0≤b → b<delta →
      AnalyticAt ℂ (stieltjesRegularRemainder Q c m b) 0 := by
  have ht : Tendsto (fun t : ℝ => ((0 : ℂ),(t : ℂ)^2)) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => ((0 : ℂ),(t : ℂ)^2)) := by fun_prop
    simpa only [ofReal_zero,zero_pow (by norm_num : 2≠0),Prod.zero_eq_mk] using
      hc.continuousAt.tendsto (x := (0 : ℝ))
  obtain ⟨delta,hd,hnear⟩ := Metric.eventually_nhds_iff.mp
    (ht.eventually hQ.eventually_analyticAt)
  refine ⟨delta,hd,?_⟩
  intro b hb hbd
  let f : ℂ × ℂ → ℂ := fun p => (2/c)*p.2^m*Q (p.1,p.2^2)
  have hf (t : ℝ) (ht : t∈Icc 0 b) : AnalyticAt ℂ f (0,(t : ℂ)) := by
    have hqt : AnalyticAt ℂ Q ((0 : ℂ),(t : ℂ)^2) := hnear
      (by simpa only [Real.dist_eq,sub_zero,abs_of_nonneg ht.1] using ht.2.trans_lt hbd)
    exact (analyticAt_const.mul (analyticAt_snd.pow m)).mul
      (hqt.comp (f := fun p : ℂ × ℂ => (p.1,p.2^2))
        (analyticAt_fst.prod (analyticAt_snd.pow 2)))
  have hi := IsingBulk.AnisoF002.RegularTail.C03.analyticAt_integral_of_joint_analytic
    (μ := volume.restrict (Icc 0 b)) (f := f) (g := fun t : ℝ => (t : ℂ))
    isCompact_Icc (ae_restrict_mem measurableSet_Icc) Complex.continuous_ofReal hf
  have he : (fun z : ℂ => ∫ t : ℝ in Icc 0 b,f (z,(t : ℂ)))=
      stieltjesRegularRemainder Q c m b := by
    funext z
    rw [stieltjesRegularRemainder,intervalIntegral.integral_of_le hb,
      integral_Icc_eq_integral_Ioc]
  rwa [he] at hi

end
end BoundaryJets.Appendix


namespace IsingBulk.AnisoF002.NegativeHT.Angular
noncomputable section
open MeasureTheory Set Filter
open scoped Topology

theorem integrable_real_inverse_quadratic {τ b : ℝ} (hτ : 0 < τ) (hb : 0 < b) :
    Integrable (fun x : ℝ => (τ + b * x ^ 2)⁻¹) := by
  let c := min τ b
  have hc : 0 < c := lt_min hτ hb
  apply ((integrable_inv_one_add_sq).const_mul c⁻¹).mono'
  · apply Continuous.aestronglyMeasurable
    apply Continuous.inv₀ (by fun_prop)
    intro x
    positivity
  · filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity : 0 < τ + b * x ^ 2)),
      ← mul_inv]
    apply inv_anti₀ (by positivity)
    have hcτ : c ≤ τ := min_le_left _ _
    have hcb : c ≤ b := min_le_right _ _
    nlinarith [mul_le_mul_of_nonneg_right hcb (sq_nonneg x)]

def quadraticLaplace (τ : ℝ) (h : ℂ) (x t : ℝ) : ℂ :=
  Complex.exp (-((τ : ℂ) + h * (x : ℂ) ^ 2) * t)

theorem quadraticLaplace_norm (τ : ℝ) (h : ℂ) (x t : ℝ) :
    ‖quadraticLaplace τ h x t‖ = Real.exp (-(τ + h.re * x ^ 2) * t) := by
  simp [quadraticLaplace, Complex.norm_exp, ← Complex.ofReal_pow,
    Complex.mul_re, Complex.mul_im]

theorem quadraticLaplace_integral_time {τ : ℝ} {h : ℂ}
    (hτ : 0 < τ) (hh : 0 < h.re) (x : ℝ) :
    (∫ t in Ioi (0 : ℝ), quadraticLaplace τ h x t) =
      ((τ : ℂ) + h * (x : ℂ) ^ 2)⁻¹ := by
  have hp : 0 < ((τ : ℂ) + h * (x : ℂ) ^ 2).re := by
    simpa only [Complex.ofReal_pow] using radial_denominator_re_pos hτ hh (sq_nonneg x)
  unfold quadraticLaplace
  rw [integral_exp_mul_complex_Ioi (show (-((τ : ℂ) + h * (x : ℂ) ^ 2)).re < 0 by
    rw [Complex.neg_re]
    exact neg_lt_zero.mpr hp)]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [neg_div_neg_eq, one_div]

theorem quadraticLaplace_integral_norm_time {τ : ℝ} {h : ℂ}
    (hτ : 0 < τ) (hh : 0 < h.re) (x : ℝ) :
    (∫ t in Ioi (0 : ℝ), ‖quadraticLaplace τ h x t‖) =
      (τ + h.re * x ^ 2)⁻¹ := by
  simp_rw [quadraticLaplace_norm]
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr (by positivity : 0 < τ + h.re * x ^ 2))]
  simp only [mul_zero, Real.exp_zero]
  rw [neg_div_neg_eq, one_div]

theorem quadraticLaplace_integrable {τ : ℝ} {h : ℂ}
    (hτ : 0 < τ) (hh : 0 < h.re) :
    Integrable (Function.uncurry (quadraticLaplace τ h))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  apply (integrable_prod_iff (by
    exact (show Continuous (Function.uncurry (quadraticLaplace τ h)) by
      unfold quadraticLaplace Function.uncurry; fun_prop).aestronglyMeasurable)).mpr
  constructor
  · filter_upwards with x
    change IntegrableOn (fun t : ℝ =>
      Complex.exp (-((τ : ℂ) + h * (x : ℂ) ^ 2) * t)) (Ioi 0)
    apply integrableOn_exp_mul_complex_Ioi
    have hp := radial_denominator_re_pos hτ hh (sq_nonneg x)
    simpa only [Complex.neg_re, Complex.ofReal_pow, neg_lt_zero] using hp
  · have hi : Integrable (fun x : ℝ => (τ + h.re * x ^ 2)⁻¹)
        (volume.restrict (Ioi 0)) := (integrable_real_inverse_quadratic hτ hh).integrableOn
    simpa only [Function.uncurry_apply_pair, quadraticLaplace_integral_norm_time hτ hh] using hi

theorem quadraticLaplace_integral_radius {τ : ℝ} {h : ℂ}
    (hh : 0 < h.re) {t : ℝ} (ht : 0 < t) :
    (∫ x in Ioi (0 : ℝ), quadraticLaplace τ h x t) =
      (Real.exp (-τ * t) : ℂ) * ((Real.pi / (h * t)) ^ (1 / 2 : ℂ) / 2) := by
  have he : (fun x : ℝ => quadraticLaplace τ h x t) =
      (fun x : ℝ => (Real.exp (-τ * t) : ℂ) *
        Complex.exp (-(h * t) * (x : ℂ) ^ 2)) := by
    funext x
    unfold quadraticLaplace
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he, integral_const_mul, integral_gaussian_complex_Ioi]
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero] using mul_pos hh ht

theorem complex_cpow_positive_real_mul {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0)
    (w : ℂ) : ((r : ℂ) * z) ^ w = (r : ℂ) ^ w * z ^ w := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr0 hz),
    Complex.log_ofReal_mul hr hz, add_mul, Complex.exp_add,
    Complex.cpow_def_of_ne_zero hr0, Complex.cpow_def_of_ne_zero hz,
    Complex.ofReal_log hr.le]

theorem gaussian_complex_radius_factor {h : ℂ} (hh : 0 < h.re)
    {t : ℝ} (ht : 0 < t) :
    (Real.pi / (h * t)) ^ (1 / 2 : ℂ) =
      (t ^ (-(1 / 2) : ℝ) : ℝ) * (Real.pi / h) ^ (1 / 2 : ℂ) := by
  have hh0 : h ≠ 0 := by intro he; simp [he] at hh
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [show (Real.pi : ℂ) / (h * t) = (t⁻¹ : ℝ) * (Real.pi / h) by
    push_cast; ring,
    complex_cpow_positive_real_mul (inv_pos.mpr ht) (div_ne_zero hp hh0)]
  congr 1
  calc
    ((t⁻¹ : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((t⁻¹ ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
      convert (Complex.ofReal_cpow (inv_pos.mpr ht).le (1 / 2 : ℝ)).symm using 1
      norm_num
    _ = _ := by rw [Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]

theorem integral_inverse_sqrt_laplace {τ : ℝ} (hτ : 0 < τ) :
    (∫ t in Ioi (0 : ℝ), t ^ (-(1 / 2) : ℝ) * Real.exp (-τ * t)) =
      Real.sqrt τ⁻¹ * Real.sqrt Real.pi := by
  have he := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (show (0 : ℝ) < 1 / 2 by norm_num) hτ
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num,
    Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow] at he
  simpa only [neg_mul, one_div] using he

/-- The half-integer base period, with the principal complex Gaussian phase. -/
theorem integral_inverse_complex_quadratic {τ : ℝ} {h : ℂ}
    (hτ : 0 < τ) (hh : 0 < h.re) :
    (∫ x in Ioi (0 : ℝ), ((τ : ℂ) + h * (x : ℂ) ^ 2)⁻¹) =
      (Real.pi / h) ^ (1 / 2 : ℂ) / 2 *
        ((Real.sqrt τ⁻¹ * Real.sqrt Real.pi : ℝ) : ℂ) := by
  calc
    _ = ∫ x in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), quadraticLaplace τ h x t := by
      simp_rw [quadraticLaplace_integral_time hτ hh]
    _ = ∫ t in Ioi (0 : ℝ), ∫ x in Ioi (0 : ℝ), quadraticLaplace τ h x t :=
      integral_integral_swap (quadraticLaplace_integrable hτ hh)
    _ = ∫ t in Ioi (0 : ℝ), (Real.pi / h) ^ (1 / 2 : ℂ) / 2 *
        ((t ^ (-(1 / 2) : ℝ) * Real.exp (-τ * t) : ℝ) : ℂ) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only
      rw [quadraticLaplace_integral_radius hh ht,
        gaussian_complex_radius_factor hh ht, Complex.ofReal_mul]
      ring
    _ = _ := by
      rw [integral_const_mul]
      congr 1
      calc
        _ = ((∫ t in Ioi (0 : ℝ), t ^ (-(1 / 2) : ℝ) * Real.exp (-τ * t) : ℝ) : ℂ) := by
          exact integral_ofReal
        _ = _ := by rw [integral_inverse_sqrt_laplace hτ]

end
end IsingBulk.AnisoF002.NegativeHT.Angular

