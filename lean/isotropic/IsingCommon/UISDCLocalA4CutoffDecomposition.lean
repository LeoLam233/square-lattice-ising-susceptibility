import IsingCommon.UISDCLocalA4AveragedStieltjes

/-! Original-route support for the local collision period. The declaration-level source ranges and roles are recorded in a4-reuse-declarations.tsv. -/

namespace BoundaryJets.Appendix
noncomputable section
open Complex Filter Set Metric MeasureTheory
open IsingBulk.AnisoF002.NegativeHT.Angular
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

def angularCollisionKernel (A D : ℂ × E → ℂ) (m : ℕ) (w : ℂ × (E × ℂ)) : ℂ :=
  w.2.2^m*A (w.1,w.2.2 • w.2.1)/D (w.1,w.2.2 • w.2.1)

def angularCollisionScaledKernel (A D : ℂ × E → ℂ) (a : ℝ) (m : ℕ)
    (w : ℂ × (E × ℂ)) : ℂ :=
  (a : ℂ)*angularCollisionKernel A D m (w.1,(w.2.1,(a : ℂ)*w.2.2))

omit [CompleteSpace E] in
theorem angularCollisionScaledKernel_integral (d : ℕ) (A D : ℂ × E → ℂ)
    (g : AngularSphere d → E) (a : ℝ) (m : ℕ) (z : ℂ) :
    angularIntervalIntegral d (angularCollisionScaledKernel A D a m) g 0 1 z=
      angularIntervalIntegral d (angularCollisionKernel A D m) g 0 a z := by
  simp only [angularIntervalIntegral,angularCollisionScaledKernel,integral_const_mul,
    intervalIntegral.integral_const_mul]
  have hh := intervalIntegral.smul_integral_comp_mul_left
    (fun r : ℝ => ∫ theta : AngularSphere d,angularCollisionKernel A D m (z,(g theta,(r : ℂ))) ∂angularLaw d)
    (a := 0) (b := 1) a
  simpa only [Complex.real_smul,ofReal_mul,mul_zero,mul_one] using hh

theorem collision_radial_integral_deformation {dim : ℕ} (hdim : 0<dim)
    {A unit D : ℂ × E → ℂ} {omega : E → ℂ} {c : ℂ}
    {g : AngularSphere dim → E} (hg : Continuous g) {U : Set E} {r : ℝ}
    (hU : IsOpen U) (hr : 0<r) (hgU : ∀ theta,g theta∈U)
    (hF : ∀ eta∈U,∀ s : ℂ,‖s‖<r → AnalyticAt ℂ (radialStraightening omega c) (eta,s))
    (hb : ∀ eta∈U,∀ s : ℂ,‖s‖<r →
      ‖scalarCoordinateSlope (radialStraightening omega c) (eta,s)-1‖≤1/4)
    {a rho q e : ℝ} (ha : 0<a) (har : a<r/8) (hR : 2*a<rho) (hq : 0<q)
    (hehalf : e≤1/2) (heq : e≤q/2)
    (hroot : ∀ theta,∀ t∈Icc (0 : ℝ) 1,
      ‖Complex.sqrt (normalizedRadialSquare omega c (g theta,((a*t : ℝ) : ℂ)))-1‖<e)
    {z : ℂ} (m : ℕ)
    (hfactor : ∀ theta,∀ t∈Icc (0 : ℝ) 1,
      D (z,((a*t : ℝ) : ℂ) • g theta)=
        (z-omega (((a*t : ℝ) : ℂ) • g theta))*unit (z,((a*t : ℝ) : ℂ) • g theta))
    (hquad : ∀ theta,∀ t∈Icc (0 : ℝ) 1,
      omega (((a*t : ℝ) : ℂ) • g theta)=
        -c*(radialStraightening omega c (g theta,((a*t : ℝ) : ℂ)))^2)
    (hH : ∀ theta,∀ xi : ℂ,‖xi‖<rho → AnalyticAt ℂ
      (inverseRadialDensity A unit (commonScalarInverse (radialStraightening omega c) r) m)
        (g theta,(z,xi)))
    (hpoles : ∀ xi∈positiveRadialWedge q,z+c*xi^2≠0) :
    let Phi := radialStraightening omega c
    let R := commonScalarInverse Phi r
    let H := inverseRadialDensity A unit R m
    angularIntervalIntegral dim (angularCollisionKernel A D m) g 0 a z=
      angularIntervalIntegral dim (angularRadialKernel H c m) g 0 a z+
      angularIntervalIntegral dim (angularEndpointIntegrand H Phi a c m) g 0 1 z := by
  let Phi := radialStraightening omega c
  let R := commonScalarInverse Phi r
  let H := inverseRadialDensity A unit R m
  have hnorm (t : ℝ) (ht : t∈Icc (0 : ℝ) 1) : ‖((a*t : ℝ) : ℂ)‖<r := by
    have hat : 0≤a*t := mul_nonneg ha.le ht.1
    have hh : a*t<r := by nlinarith [ht.2]
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hat] using hh
  have hPhi : ∀ theta,∀ t∈Icc (0 : ℝ) 1,AnalyticAt ℂ Phi (g theta,((a*t : ℝ) : ℂ)) :=
    fun theta t ht => hF _ (hgU theta) _ (hnorm t ht)
  have he : angularIntervalIntegral dim (angularCollisionScaledKernel A D a m) g 0 1 z=
      angularIntervalIntegral dim (angularForwardKernel H Phi a c m) g 0 1 z := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t∈Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
    apply integral_congr_ae
    apply Eventually.of_forall
    intro theta
    have hp := (radialStraightening_path_wedge hq hehalf heq ha ht' (hroot theta t ht')).2
    have himage : ‖Phi (g theta,((a*t : ℝ) : ℂ))‖<r/4 :=
      hp.trans (by linarith)
    have hj := inverseRadialDensity_forward_integrand (A := A) hU hr hF hb (hgU theta)
      (hnorm t ht') himage (hfactor theta t ht') (hquad theta t ht') m
    change scalarCoordinateSlope Phi (g theta,((a*t : ℝ) : ℂ))*
      angularRadialKernel H c m (z,(g theta,Phi (g theta,((a*t : ℝ) : ℂ))))=
        angularCollisionKernel A D m (z,(g theta,((a*t : ℝ) : ℂ))) at hj
    change angularCollisionScaledKernel A D a m (z,(g theta,(t : ℂ)))=
      angularForwardKernel H Phi a c m (z,(g theta,(t : ℂ)))
    dsimp only [angularCollisionScaledKernel,angularForwardKernel]
    rw [← ofReal_mul,← hj]
    ring
  rw [angularCollisionScaledKernel_integral] at he
  exact he.trans (angular_radial_contour_deformation hdim hg ha hR hq hehalf heq hPhi hroot m hH hpoles)

end
end BoundaryJets.Appendix


namespace BoundaryJets.Appendix
noncomputable section
open Complex Filter Set Metric
open scoped Topology
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem uniform_collision_regular_factor {A D unit : ℂ × E → ℂ} {omega : E → ℂ}
    {K : Set E} (hK : IsCompact K) (hA : AnalyticAt ℂ A (0,0)) (hD : AnalyticAt ℂ D (0,0))
    (hfactor : ∀ᶠ p : ℂ × E in 𝓝 (0,0),unit p≠0 ∧ D p=(p.1-omega p.2)*unit p) :
    ∃ U : Set E,IsOpen U ∧ K⊆U ∧ ∃ delta : ℝ,0<delta ∧
      ∀ eta∈U,∀ z s : ℂ,‖z‖<delta → ‖s‖<delta →
        AnalyticAt ℂ A (z,s • eta) ∧ AnalyticAt ℂ D (z,s • eta) ∧
        unit (z,s • eta)≠0 ∧ D (z,s • eta)=(z-omega (s • eta))*unit (z,s • eta) := by
  have hp (eta : E) (_heta : eta∈K) : ∀ᶠ w : E × (ℂ × ℂ) in 𝓝 (eta,(0,0)),
      AnalyticAt ℂ A (w.2.1,w.2.2 • w.1) ∧ AnalyticAt ℂ D (w.2.1,w.2.2 • w.1) ∧
      unit (w.2.1,w.2.2 • w.1)≠0 ∧
        D (w.2.1,w.2.2 • w.1)=(w.2.1-omega (w.2.2 • w.1))*unit (w.2.1,w.2.2 • w.1) := by
    have ht : Tendsto (fun w : E × (ℂ × ℂ) => (w.2.1,w.2.2 • w.1))
        (𝓝 (eta,(0,0))) (𝓝 (0,0)) := by
      simpa only [zero_smul] using
        (show ContinuousAt (fun w : E × (ℂ × ℂ) => (w.2.1,w.2.2 • w.1))
          (eta,(0,0)) by fun_prop).tendsto
    exact ht.eventually (hA.eventually_analyticAt.and (hD.eventually_analyticAt.and hfactor))
  obtain ⟨U,hU,hKU,r,hr,h⟩ := compact_axis_uniform_parameter hK hp
  exact ⟨U,hU,hKU,r,hr,fun eta heta z s hz hs => h eta heta (z,s)
    (by simpa only [Prod.norm_def,max_lt_iff] using And.intro hz hs)⟩

end
end BoundaryJets.Appendix


namespace BoundaryJets.Appendix
noncomputable section
open Complex Filter Set Metric MeasureTheory
open IsingBulk.AnisoF002.NegativeHT.Angular
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem full_angular_square_profile {dim : ℕ} (hdim : 0<dim)
    {H : E × (ℂ × ℂ) → ℂ} {g : AngularSphere dim → E} (hg : Continuous g)
    (hgneg : ∀ theta,g (angularAntipode dim theta)=-g theta)
    {r : ℝ} (hr : 0<r) (hH : ∀ theta, ∀ z xi : ℂ, ‖z‖≤r → ‖xi‖≤r →
      AnalyticAt ℂ H (g theta,(z,xi)))
    (hreflect : ∀ theta, ∀ z xi : ℂ, ‖z‖<r → ‖xi‖<r →
      H (-g theta,(z,-xi))=H (g theta,(z,xi)))
    {A : ℂ} (hcenter : ∀ theta,H (g theta,(0,0))=A) :
    ∃ B : ℂ × ℂ → ℂ, AnalyticAt ℂ B 0 ∧ B 0=A ∧
      ∀ z xi : ℂ, ‖z‖<r → ‖xi‖<r → B (z,xi^2)=∫ theta,H (g theta,(z,xi)) ∂angularLaw dim := by
  let : IsProbabilityMeasure (angularLaw dim) := angularLaw_isProbability hdim
  obtain ⟨B,hB,he⟩ := LinIsing.UISDC.ResolventAverage.joint_angular_square_average (angularLaw dim) hr hg hH
  have hid (z xi : ℂ) (hz : ‖z‖<r) (hxi : ‖xi‖<r) :
      B (z,xi^2)=∫ theta,H (g theta,(z,xi)) ∂angularLaw dim := by
    have hneg : ‖-xi‖<r := by simpa only [norm_neg] using hxi
    have hc (w : ℂ) (hw : ‖w‖<r) : Continuous (fun theta => H (g theta,(z,w))) := by
      apply continuous_iff_continuousAt.mpr
      intro theta
      exact (hH theta z w hz.le hw.le).continuousAt.comp (f:=fun s => (g s,(z,w))) (hg.continuousAt.prodMk continuousAt_const)
    have hi (w : ℂ) (hw : ‖w‖<r) : Integrable (fun theta => H (g theta,(z,w))) (angularLaw dim) :=
      LinIsing.UISDC.ResolventAverage.int_cont (angularLaw dim) ⟨_,hc w hw⟩
    have hflip : (∫ theta,H (g theta,(z,-xi)) ∂angularLaw dim)=∫ theta,H (g theta,(z,xi)) ∂angularLaw dim := by
      have hh := (angularLaw_antipode dim).integral_comp (angularAntipode dim).measurableEmbedding
        (fun theta => H (g theta,(z,-xi)))
      rw [←hh]
      apply integral_congr_ae
      exact Eventually.of_forall fun theta => by
        change H (g (angularAntipode dim theta),(z,-xi))=H (g theta,(z,xi))
        rw [hgneg theta,hreflect theta z xi hz hxi]
    rw [he z xi hz hxi]
    simp_rw [div_eq_mul_inv]
    rw [integral_mul_const,integral_add (hi xi hxi) (hi (-xi) hneg),hflip]
    ring
  refine ⟨B,hB,?_,hid⟩
  have h0 := hid 0 0 (by simpa only [norm_zero] using hr) (by simpa only [norm_zero] using hr)
  change B (0,0)=A
  simpa [hcenter] using h0

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem averaged_radial_stieltjes {dim : ℕ} {g : AngularSphere dim → E} {H : E × (ℂ × ℂ) → ℂ}
    {B : ℂ × ℂ → ℂ} {r : ℝ} (hB : ∀ z xi : ℂ, ‖z‖<r → ‖xi‖<r →
      B (z,xi^2)=∫ theta,H (g theta,(z,xi)) ∂angularLaw dim)
    (c : ℂ) (m : ℕ) {a : ℝ} (ha : 0≤a) (har : a<r) {z : ℂ} (hz : ‖z‖<r) :
    angularIntervalIntegral dim (angularRadialKernel H c m) g 0 a z=
      weightedRadialStieltjes (fun y => B y/2) c m a z := by
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le ha] at ht
  have htn : ‖(t:ℂ)‖<r := by simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1] using ht.2.trans_lt har
  have eqn : (fun theta => angularRadialKernel H c m (z,(g theta,(t:ℂ)))) =
      fun theta => ((t:ℂ)^m/(z+c*(t:ℂ)^2))*H (g theta,(z,(t:ℂ))) := by
    funext theta
    dsimp [angularRadialKernel]
    ring
  change (∫ theta,angularRadialKernel H c m (z,(g theta,(t:ℂ))) ∂angularLaw dim)=_
  rw [eqn,integral_const_mul,←hB z t hz htn]
  ring

end
end BoundaryJets.Appendix


namespace BoundaryJets.Appendix
noncomputable section
open Complex Filter Set Metric MeasureTheory Asymptotics
open IsingBulk.AnisoF002.NegativeHT.Angular
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem collision_angular_stieltjes_reduction {dim : ℕ} (hdim : 0<dim)
    {A D : ℂ × E → ℂ} {Q : E → ℂ} {d h tau : ℂ}
    (hA : AnalyticAt ℂ A (0,0)) (hD : AnalyticAt ℂ D (0,0)) (hd : d≠0) (hh : h≠0)
    (hQb : Q=O[𝓝 0] (fun v : E => ‖v‖^2))
    (hQ : ∀ (s : ℂ) (v : E),Q (s • v)=s^2*Q v)
    (herr : (fun p : ℂ × E => D p-d*p.1-h*Q p.2)=O[𝓝 0] collisionRemainderWeight)
    {g : AngularSphere dim → E} (hg : Continuous g)
    (hgneg : ∀ theta,g (angularAntipode dim theta)=-g theta)
    (hgQ : ∀ theta,Q (g theta)=1)
    (hplane : CommonHalfPlaneBeta.InCommonOpenHalfPlane tau (h/d)) (m : ℕ) :
    ∃ (u : ℂ) (B : ℂ × ℂ → ℂ) (delta : ℝ),
      0<(u*tau).re ∧ 0<(u*(h/d)).re ∧ AnalyticAt ℂ B 0 ∧
      B 0=A (0,0)/(2*d) ∧ 0<delta ∧
      (∀ z : ℂ,‖z‖<delta → 0<(u*z).re → ∀ theta,∀ s : ℝ,0≤s → s<delta →
        AnalyticAt ℂ A (z,(s : ℂ) • g theta) ∧ AnalyticAt ℂ D (z,(s : ℂ) • g theta) ∧
          D (z,(s : ℂ) • g theta)≠0) ∧
      ∀ a : ℝ,0<a → a<delta → ∃ P : ℂ → ℂ,AnalyticAt ℂ P 0 ∧
        ∀ z : ℂ,‖z‖<delta → 0<(u*z).re →
          angularIntervalIntegral dim (angularCollisionKernel A D m) g 0 a z=
            P z+weightedRadialStieltjes B (h/d) m a z := by
  let c := h/d
  have hc : c≠0 := div_ne_zero hh hd
  obtain ⟨u,q,e,hq,he,hehalf,heq,hutau,huc,hslit,hpoles⟩ :=
    common_half_plane_wedge_pole_exclusion hplane
  obtain ⟨omega,unit,homega,hzero,hflat,herror,hunit,hunit0,hunitne,hfactor⟩ :=
    collision_preparation_with_cubic_error hD hd hQb herr
  let K : Set E := Set.range g
  have hK : IsCompact K := by simpa only [K,Set.image_univ] using isCompact_univ.image hg
  have hKQ : ∀ eta∈K,Q eta=1 := by rintro eta ⟨theta,rfl⟩;exact hgQ theta
  obtain ⟨U,hU,hKU,r,hr,hs⟩ := uniform_radial_straightening hc homega hzero hflat hQ herror hK hKQ he
  let V : Set E := U ∩ Neg.neg ⁻¹' U
  have hV : IsOpen V := hU.inter (hU.preimage continuous_neg)
  have hKV : K⊆V := by
    rintro eta ⟨theta,rfl⟩
    refine ⟨hKU ⟨theta,rfl⟩,?_⟩
    change -g theta∈U
    rw [← hgneg theta]
    exact hKU ⟨_,rfl⟩
  have hgU : ∀ theta,g theta∈U := fun theta => hKU ⟨theta,rfl⟩
  have hgV : ∀ theta,g theta∈V := fun theta => hKV ⟨theta,rfl⟩
  let Phi := radialStraightening omega c
  let R := commonScalarInverse Phi r
  let H := inverseRadialDensity A unit R m
  have hF : ∀ eta∈U,∀ s : ℂ,‖s‖<r → AnalyticAt ℂ Phi (eta,s) :=
    fun eta heta s hs' => (hs eta heta s hs').1
  have hFb : ∀ eta∈U,∀ s : ℂ,‖s‖<r → ‖scalarCoordinateSlope Phi (eta,s)-1‖≤1/4 :=
    fun eta heta s hs' => (hs eta heta s hs').2.1.le
  have hF0 : ∀ eta∈U,Phi (eta,0)=0 := fun eta _ => radialStraightening_axis omega c eta
  have hquad : ∀ eta∈U,∀ s : ℂ,‖s‖<r → omega (s • eta)=-c*Phi (eta,s)^2 :=
    fun eta heta s hs' => (hs eta heta s hs').2.2.2
  have hR0 : ∀ eta∈V,R (eta,0)=0 := fun eta heta => commonScalarInverse_axis hr hF hFb hF0 heta.1
  have hRa : ∀ eta∈V,∀ xi : ℂ,‖xi‖<r/4 → AnalyticAt ℂ R (eta,xi) :=
    fun eta heta xi hxi => commonScalarInverse_analyticAt hU hr hF hFb hF0 heta.1 hxi
  have hRsym : ∀ eta∈V,∀ xi : ℂ,‖xi‖<r/4 → R (-eta,-xi)=-R (eta,xi) :=
    fun eta heta xi hxi => common_radial_inverse_reflection hc hr hF hFb hquad heta.1 heta.2 hxi
  have hRder : ∀ theta,HasDerivAt (fun xi : ℂ => R (g theta,xi)) 1 0 := by
    intro theta
    apply commonScalarInverse_hasDerivAt_axis hU hr hF hFb hF0 (hgU theta)
    exact radialStraightening_hasDerivAt_axis homega
      (normalizedRadialSquare_center hc homega hzero hflat hQ herror (hgQ theta))
  have hr4 : 0<r/4 := by positivity
  obtain ⟨W,_,hKW,_,rho,hrho,_,hdensity⟩ := uniform_inverse_density hK hV hKV hr4
    hA hunit (hunit0 ▸ hd) hRa hR0 m
  let s := min rho (r/4) / 2
  have hspos : 0<s := half_pos (lt_min hrho hr4)
  have hsρ : s<rho := (half_lt_self (lt_min hrho hr4)).trans_le (min_le_left _ _)
  have hsr : s<r/4 := (half_lt_self (lt_min hrho hr4)).trans_le (min_le_right _ _)
  have hHall (z : ℂ) (hz : ‖z‖<rho) (theta : AngularSphere dim) (xi : ℂ) (hxi : ‖xi‖<rho) :
      AnalyticAt ℂ H (g theta,(z,xi)) := (hdensity _ (hKW ⟨theta,rfl⟩) z xi hz hxi).1
  have haxis : ∀ theta,H (g theta,(0,0))=A (0,0)/d := fun theta =>
    (inverseRadialDensity_center m (hRa _ (hgV theta) 0 (by simpa only [norm_zero] using hr4))
      (hR0 _ (hgV theta)) (hRder theta)).trans (by rw [hunit0])
  obtain ⟨profile,hprofileA,hprofile0,hprofile⟩ := full_angular_square_profile hdim hg hgneg hspos
    (H:=H) (fun theta z xi hz hx => hHall z (hz.trans_lt hsρ) theta xi (hx.trans_lt hsρ))
    (fun theta z xi _ hx => inverseRadialDensity_reflection hr4 hRa hR0 hRsym (hgV theta)
      (show -g theta∈V by rw [←hgneg theta]; exact hgV _) (hx.trans hsr) z m) haxis
  obtain ⟨Uf,_,hKUf,fR,hfR,hfac⟩ := uniform_collision_regular_factor hK hA hD (hunitne.and hfactor)
  let delta := min (r/16) (min (rho/4) (min fR s))
  have hdelt : 0<delta := lt_min (by positivity) (lt_min (by positivity) (lt_min hfR hspos))
  have hdr : delta≤r/16 := min_le_left _ _
  have hdρ : delta≤rho/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hdf : delta≤fR := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hds : delta≤s := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let B : ℂ × ℂ → ℂ := fun w => profile w/2
  have hBA : AnalyticAt ℂ B 0 := hprofileA.div_const
  have hB0 : B 0=A (0,0)/(2*d) := by
    dsimp only [B]
    rw [hprofile0,div_div]
    congr 1
    ring
  refine ⟨u,B,delta,hutau,huc,hBA,hB0,hdelt,?_,?_⟩
  · intro z hz hzp theta t ht htd
    have htn : ‖(t : ℂ)‖<r := by
      simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht] using
        (show t<r by linarith [htd.trans_le hdr])
    have htf : ‖(t : ℂ)‖<fR := by
      simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht] using htd.trans_le hdf
    obtain ⟨ha',hd',hu',hf'⟩ := hfac _ (hKUf ⟨theta,rfl⟩) z (t : ℂ) (hz.trans_le hdf) htf
    have hw : Phi (g theta,(t : ℂ))∈positiveRadialWedge q :=
      positiveRadialWedge_mul_real ht
        (near_one_mem_positiveRadialWedge hq hehalf heq (hs _ (hgU theta) _ htn).2.2.1)
    refine ⟨ha',hd',?_⟩
    rw [hf',hquad _ (hgU theta) _ htn,neg_mul,sub_neg_eq_add]
    exact mul_ne_zero (hpoles z hzp _ hw) hu'
  intro a ha had
  have har : a<r/8 := by linarith [had.trans_le hdr]
  have haρ : 2*a<rho := by linarith [had.trans_le hdρ]
  have has : a<s := had.trans_le hds
  let Pend : ℂ → ℂ := angularIntervalIntegral dim (angularEndpointIntegrand H Phi a c m) g 0 1
  have han : ‖(a : ℂ)‖<r := by simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha] using (show a<r by linarith)
  have hPhiA : ∀ theta,AnalyticAt ℂ Phi (g theta,(a : ℂ)) := fun theta => hF _ (hgU theta) _ han
  have hclose : ∀ theta,‖Phi (g theta,(a : ℂ))-(a : ℂ)‖<a/2 := fun theta =>
    radialStraightening_endpoint_close ha hehalf (hs _ (hgU theta) _ han).2.2.1
  have hPend : AnalyticAt ℂ Pend 0 := angularEndpointIntegral_analyticAt hdim hg ha haρ hc m
    hPhiA hclose (hHall 0 (by simpa only [norm_zero] using hrho))
  refine ⟨Pend,hPend,?_⟩
  intro z hz hzp
  have hzρ : ‖z‖<rho := by linarith [hz.trans_le hdρ]
  have hat (t : ℝ) (ht : t∈Icc (0 : ℝ) 1) : ‖((a*t : ℝ) : ℂ)‖≤a := by
    have h0 : 0≤a*t := mul_nonneg ha.le ht.1
    have h1 : a*t≤a := by nlinarith [ht.2]
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h0] using h1
  have hroot : ∀ theta,∀ t∈Icc (0 : ℝ) 1,
      ‖Complex.sqrt (normalizedRadialSquare omega c (g theta,((a*t : ℝ) : ℂ)))-1‖<e :=
    fun theta t ht => (hs _ (hgU theta) _ ((hat t ht).trans_lt (by linarith : a<r))).2.2.1
  have hfac' : ∀ theta,∀ t∈Icc (0 : ℝ) 1,
      D (z,((a*t : ℝ) : ℂ) • g theta)=
        (z-omega (((a*t : ℝ) : ℂ) • g theta))*unit (z,((a*t : ℝ) : ℂ) • g theta) :=
    fun theta t ht => (hfac _ (hKUf ⟨theta,rfl⟩) z _ (hz.trans_le hdf)
      ((hat t ht).trans_lt (had.trans_le hdf))).2.2.2
  have hquad' : ∀ theta,∀ t∈Icc (0 : ℝ) 1,
      omega (((a*t : ℝ) : ℂ) • g theta)=-c*Phi (g theta,((a*t : ℝ) : ℂ))^2 :=
    fun theta t ht => hquad _ (hgU theta) _ ((hat t ht).trans_lt (by linarith : a<r))
  have hcontour := collision_radial_integral_deformation hdim hg hU hr hgU hF hFb ha har haρ hq
    hehalf heq hroot m hfac' hquad' (hHall z hzρ) (hpoles z hzp)
  have heq := averaged_radial_stieltjes hprofile c m ha.le has (hz.trans_le hds)
  change angularIntervalIntegral dim (angularCollisionKernel A D m) g 0 a z=
    Pend z+weightedRadialStieltjes B c m a z
  rw [hcontour,heq]
  exact add_comm _ _

end
end BoundaryJets.Appendix


namespace BoundaryJets.Appendix
noncomputable section
open Complex Filter Set Metric MeasureTheory Asymptotics
open IsingBulk.AnisoF002.NegativeHT IsingBulk.AnisoF002.NegativeHT.Angular
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem complexPlaneEmbedding_real_smul {dim : ℕ} (r : ℝ) (v : constrainedPlane dim) :
    complexPlaneEmbedding (r • v)=(r : ℂ) • complexPlaneEmbedding v := by
  apply Subtype.ext
  funext i
  exact Complex.ofReal_mul r ((v : Ambient dim) i)

theorem constrainedPlane_polar_representation {dim : ℕ} (hdim : 0<dim)
    (v : constrainedPlane dim) :
    ∃ theta : AngularSphere dim,v=‖v‖ • theta.val := by
  by_cases hv : v=0
  · have := angularLaw_isProbability hdim
    obtain ⟨theta⟩ := nonempty_of_isProbabilityMeasure (angularLaw dim)
    exact ⟨theta,by simp [hv]⟩
  · have hn : ‖v‖≠0 := norm_ne_zero_iff.mpr hv
    let theta : AngularSphere dim := ⟨‖v‖⁻¹ • v,by
      simp only [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,
        inv_mul_cancel₀ hn]⟩
    refine ⟨theta,?_⟩
    dsimp only [theta]
    rw [smul_smul,mul_inv_cancel₀ hn,one_smul]

theorem collision_quotient_continuousOn_real_ball {dim : ℕ} (hdim : 0<dim)
    {A D : ℂ × zeroSumDisplacements (dim+1) → ℂ} {z : ℂ} {a delta : ℝ}
    (ha : a<delta)
    (hregular : ∀ theta : AngularSphere dim,∀ s : ℝ,0≤s → s<delta →
      AnalyticAt ℂ A (z,(s : ℂ) • complexPlaneEmbedding theta.val) ∧
      AnalyticAt ℂ D (z,(s : ℂ) • complexPlaneEmbedding theta.val) ∧
      D (z,(s : ℂ) • complexPlaneEmbedding theta.val)≠0) :
    ContinuousOn (fun v : constrainedPlane dim =>
      A (z,complexPlaneEmbedding v)/D (z,complexPlaneEmbedding v)) (closedBall 0 a) := by
  intro v hv
  have hn : ‖v‖<delta := (show ‖v‖≤a by simpa only [mem_closedBall,dist_zero_right] using hv).trans_lt ha
  obtain ⟨theta,he⟩ := constrainedPlane_polar_representation hdim v
  have hpoint : complexPlaneEmbedding v=(‖v‖ : ℂ) • complexPlaneEmbedding theta.val := by
    calc
      _ = complexPlaneEmbedding (‖v‖ • theta.val) := congrArg complexPlaneEmbedding he
      _ = _ := complexPlaneEmbedding_real_smul _ _
  have hr := hregular theta ‖v‖ (norm_nonneg v) hn
  rw [← hpoint] at hr
  exact ((hr.1.div hr.2.1 hr.2.2).continuousAt.comp
    (f := fun w : constrainedPlane dim => (z,complexPlaneEmbedding w))
    (continuousAt_const.prodMk (continuous_complexPlaneEmbedding dim).continuousAt)).continuousWithinAt

theorem common_half_plane_collision_ratio {d h tau : ℂ} (hd : d≠0)
    (hplane : CommonHalfPlaneBeta.InCommonOpenHalfPlane (d*tau) h) :
    CommonHalfPlaneBeta.InCommonOpenHalfPlane tau (h/d) := by
  obtain ⟨u,hu,hv⟩ := hplane
  refine ⟨u*d,by simpa only [mul_assoc] using hu,?_⟩
  convert hv using 1
  congr 1
  field_simp

end
end BoundaryJets.Appendix


namespace BoundaryJets.Appendix
noncomputable section
open Complex Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

/-- The exact half-integral branch of the scalar local-period lemma,
before the harmless substitution u=t^2.  The analytic amplitude is the
literal value of the original numerator at the moving pole. -/
theorem weightedRadialStieltjes_even_decomposition
    {B : ℂ × ℂ → ℂ} {c : ℂ} (hB : AnalyticAt ℂ B 0) (hc : c≠0) (j : ℕ) :
    ∃ delta : ℝ,0<delta ∧ ∀ b : ℝ,0<b → b<delta →
      ∃ P : ℂ → ℂ,AnalyticAt ℂ P 0 ∧
        ∀ z : ℂ,‖z‖<delta → z/c∈slitPlane →
          weightedRadialStieltjes B c (2*j) b z=P z+
            (stieltjesAmplitude B c z/c)*
              ((-1 : ℂ)^j*(z/c)^j*((Real.pi : ℂ)/Complex.sqrt (z/c))) := by
  obtain ⟨delta,hd,h⟩ := exists_weightedRadialStieltjes_split hB hc (2*j)
  refine ⟨delta,hd,?_⟩
  intro b hb hbd
  obtain ⟨R,hR,he⟩ := h b hb hbd
  let P : ℂ → ℂ := fun z => R z+(stieltjesAmplitude B c z/c)*
    stieltjesEvenAnalytic b j (z/c)
  have hreg : AnalyticAt ℂ (fun z : ℂ => stieltjesEvenAnalytic b j (z/c)) 0 :=
    (stieltjesEvenAnalytic_analyticAt hb j).comp_of_eq analyticAt_id.div_const (by simp)
  refine ⟨P,hR.add ((stieltjesAmplitude_analyticAt hB).div_const.mul hreg),?_⟩
  intro z hz hslit
  rw [he z hz hslit,radialStieltjes_even_decomposition hb j hslit]
  dsimp [P]
  ring

/-- The exact integral branch, with the principal logarithm and original
sign (-1)^a.  No asymptotic-error hypothesis is used. -/
theorem weightedRadialStieltjes_odd_decomposition
    {B : ℂ × ℂ → ℂ} {c : ℂ} (hB : AnalyticAt ℂ B 0) (hc : c≠0) (j : ℕ) :
    ∃ delta : ℝ,0<delta ∧ ∀ b : ℝ,0<b → b<delta →
      ∃ P : ℂ → ℂ,AnalyticAt ℂ P 0 ∧
        ∀ z : ℂ,‖z‖<delta → z/c∈slitPlane →
          weightedRadialStieltjes B c (2*j+1) b z=P z+
            (stieltjesAmplitude B c z/c)*
              ((-1 : ℂ)^(j+1)*(z/c)^j*Complex.log (z/c)) := by
  obtain ⟨delta,hd,h⟩ := exists_weightedRadialStieltjes_split hB hc (2*j+1)
  refine ⟨delta,hd,?_⟩
  intro b hb hbd
  obtain ⟨R,hR,he⟩ := h b hb hbd
  let P : ℂ → ℂ := fun z => R z+(stieltjesAmplitude B c z/c)*
    stieltjesOddAnalytic b j (z/c)
  have hreg : AnalyticAt ℂ (fun z : ℂ => stieltjesOddAnalytic b j (z/c)) 0 :=
    (stieltjesOddAnalytic_analyticAt hb j).comp_of_eq analyticAt_id.div_const (by simp)
  refine ⟨P,hR.add ((stieltjesAmplitude_analyticAt hB).div_const.mul hreg),?_⟩
  intro z hz hslit
  rw [he z hz hslit,radialStieltjes_odd_decomposition hb j hslit]
  dsimp [P]
  ring

end
end BoundaryJets.Appendix


namespace BoundaryJets.Appendix
noncomputable section
open Complex Set Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

def scalarStieltjes (B : ℂ × ℂ → ℂ) (c : ℂ) (a b : ℝ) (z : ℂ) : ℂ :=
  ∫ u : ℝ in 0..b, (u^(a-1) : ℝ)*B (z,(u : ℂ))/(z+c*(u : ℂ))

theorem general_weighted_square_substitution (B : ℂ × ℂ → ℂ) (c : ℂ)
    (m : ℕ) {b : ℝ} (hb : 0≤b) (z : ℂ) :
    weightedRadialStieltjes B c m b z=scalarStieltjes B c (((m:ℝ)+1)/2) (b^2) z :=
  LinIsing.UISDC.ScalarPeriod.square_substitution B c z m hb

theorem weightedRadialStieltjes_eq_scalar (B : ℂ × ℂ → ℂ) (c : ℂ)
    (m : ℕ) (_hm : 0<m) {b : ℝ} (hb : 0≤b) (z : ℂ) :
    weightedRadialStieltjes B c m b z=
      scalarStieltjes B c (((m : ℝ)+1)/2) (b^2) z :=
  general_weighted_square_substitution B c m hb z

end
end BoundaryJets.Appendix


namespace BoundaryJets.Appendix
noncomputable section
open Complex Filter Set Metric MeasureTheory Asymptotics
open IsingBulk.AnisoF002.NegativeHT IsingBulk.AnisoF002.NegativeHT.Angular
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

def collisionPlaneKernel (dim : ℕ) (A D : ℂ × zeroSumDisplacements (dim+1) → ℂ)
    (z : ℂ) (v : constrainedPlane dim) : ℂ :=
  (planeVandermonde v : ℂ)*A (z,complexPlaneEmbedding v)/D (z,complexPlaneEmbedding v)

def collisionCutoffIntegral (dim : ℕ) (A D : ℂ × zeroSumDisplacements (dim+1) → ℂ)
    (chi : constrainedPlane dim → ℂ) (z : ℂ) : ℂ :=
  ∫ v,chi v*collisionPlaneKernel dim A D z v ∂independentMeasure dim

def collisionPolarConstant (dim : ℕ) : ℂ :=
  (2*constrainedGaussianIntegral dim/Real.Gamma (radialShape dim) : ℝ)

theorem collision_ball_polar {dim : ℕ} (hdim : 0<dim)
    {A D : ℂ × zeroSumDisplacements (dim+1) → ℂ} {z : ℂ} {a : ℝ} (ha : 0≤a)
    (hcont : ContinuousOn (fun v : constrainedPlane dim =>
      A (z,complexPlaneEmbedding v)/D (z,complexPlaneEmbedding v)) (closedBall 0 a)) :
    Integrable ((closedBall (0 : constrainedPlane dim) a).indicator
      (collisionPlaneKernel dim A D z)) (independentMeasure dim) ∧
      (∫ v,(closedBall (0 : constrainedPlane dim) a).indicator
        (collisionPlaneKernel dim A D z) v ∂independentMeasure dim)=
        collisionPolarConstant dim * angularIntervalIntegral dim
          (angularCollisionKernel A D (radialPower dim))
          (fun theta => complexPlaneEmbedding theta.val) 0 a z := by
  let f : constrainedPlane dim → ℂ := fun v => A (z,complexPlaneEmbedding v)/D (z,complexPlaneEmbedding v)
  have hid : (closedBall (0 : constrainedPlane dim) a).indicator (collisionPlaneKernel dim A D z)=
      fun v => planeVandermonde v • (closedBall (0 : constrainedPlane dim) a).indicator f v := by
    funext v
    by_cases hv : v∈closedBall (0 : constrainedPlane dim) a
    · simp only [Set.indicator_of_mem hv,collisionPlaneKernel,f,Complex.real_smul,mul_div_assoc]
    · simp only [Set.indicator_of_notMem hv,smul_zero]
  rw [hid]
  refine ⟨small_ball_vandermonde_integrable a hcont,?_⟩
  rw [small_ball_vandermonde_polar hdim ha hcont,Complex.real_smul]
  congr 1
  apply intervalIntegral.integral_congr
  intro r _
  change r^radialPower dim • (∫ theta : AngularSphere dim,f (r • theta.val) ∂angularLaw dim)=_
  rw [Complex.real_smul,← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun theta => by
    change ((r^radialPower dim : ℝ) : ℂ)*f (r • theta.val)=
      angularCollisionKernel A D (radialPower dim)
        (z,(complexPlaneEmbedding theta.val,(r : ℂ)))
    simp only [f,angularCollisionKernel,complexPlaneEmbedding_real_smul,Complex.ofReal_pow,mul_div_assoc]

theorem weightedRadialStieltjes_const_mul (B : ℂ × ℂ → ℂ) (C c : ℂ)
    (m : ℕ) (a : ℝ) (z : ℂ) :
    C*weightedRadialStieltjes B c m a z=
      weightedRadialStieltjes (fun w => C*B w) c m a z := by
  unfold weightedRadialStieltjes
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  ring

theorem collision_radialPower_pos {dim : ℕ} (hdim : 0<dim) : 0<radialPower dim := by
  have hch : 0<(dim+1).choose 2 := Nat.choose_pos (by omega)
  unfold radialPower
  omega

end
end BoundaryJets.Appendix


namespace BoundaryJets.Appendix
noncomputable section
open Complex Filter Set Metric MeasureTheory
open IsingBulk.AnisoF002.RegularTail.C03
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

theorem cutoff_ball_analytic_remainder
    {X E : Type*} [NormedAddCommGroup X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [MeasurableSpace E] [BorelSpace E]
    {mu : Measure X} [IsFiniteMeasureOnCompacts mu]
    {g : X → E} (hg : Continuous g) {W : X → ℂ} (hW : Continuous W)
    {chi : X → ℂ} (hchi : Measurable chi) {M : ℝ} (hM : 0≤M)
    (hbound : ∀ x,‖chi x‖≤M) {a R : ℝ} (_ha : 0<a) (_haR : a≤R)
    (hone : ∀ x∈closedBall (0 : X) a,chi x=1)
    (hsupport : ∀ x∉closedBall (0 : X) R,chi x=0)
    {F : ℂ × E → ℂ}
    (hF : ∀ x∈closedBall (0 : X) R \ ball 0 a,AnalyticAt ℂ F (0,g x)) :
    ∃ P : ℂ → ℂ,AnalyticAt ℂ P 0 ∧
      ∀ᶠ z : ℂ in 𝓝 0,
        Integrable ((closedBall (0 : X) a).indicator (fun x => W x*F (z,g x))) mu →
          Integrable (fun x => chi x*W x*F (z,g x)) mu ∧
          (∫ x,chi x*W x*F (z,g x) ∂mu)=
            (∫ x,(closedBall (0 : X) a).indicator (fun x => W x*F (z,g x)) x ∂mu)+P z := by
  let K : Set X := closedBall 0 R \ ball 0 a
  have hK : IsCompact K := (isCompact_closedBall (0 : X) R).diff isOpen_ball
  let psi : X → ℂ := fun x => chi x-(closedBall (0 : X) a).indicator (fun _ => 1) x
  have hpsi : Measurable psi := hchi.sub (measurable_const.indicator measurableSet_closedBall)
  have hpsi0 (x : X) (hx : x∉K) : psi x=0 := by
    by_cases hxa : x∈closedBall (0 : X) a
    · simp only [psi,Set.indicator_of_mem hxa,hone x hxa,sub_self]
    · have hxb : x∉ball (0 : X) a := fun hb => hxa (ball_subset_closedBall hb)
      have hxR : x∉closedBall (0 : X) R := fun hr => hx ⟨hr,hxb⟩
      simp only [psi,Set.indicator_of_notMem hxa,hsupport x hxR,sub_self]
  have hpb (x : X) : ‖psi x‖≤M+1 := by
    calc
      _ ≤ ‖chi x‖+‖(closedBall (0 : X) a).indicator (fun _ => (1 : ℂ)) x‖ := norm_sub_le _ _
      _ ≤ M+1 := by
        apply add_le_add (hbound x)
        by_cases hx : x∈closedBall (0 : X) a <;> simp [hx]
  obtain ⟨L,hL⟩ := hK.exists_bound_of_continuousOn hW.continuousOn
  let C : ℝ := (M+1)*max L 0
  have hweight (x : X) (hx : x∈K) : ‖psi x*W x‖≤C := by
    rw [norm_mul]
    exact mul_le_mul (hpb x) ((hL x hx).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
  have hmu : ∀ᵐ x ∂mu.restrict K,x∈K := ae_restrict_mem hK.measurableSet
  have : IsFiniteMeasure (mu.restrict K) := ⟨by simpa using hK.measure_lt_top (μ := mu)⟩
  let P : ℂ → ℂ := fun z => ∫ x in K,(psi x*W x)*F (z,g x) ∂mu
  have hP : AnalyticAt ℂ P 0 := analyticAt_compact_integral_bounded_weight hK hmu hg
    (hpsi.mul hW.measurable).aemeasurable (hmu.mono fun x hx => hweight x hx) hF
  have hpint (z : ℂ) : (∫ x,(psi x*W x)*F (z,g x) ∂mu)=P z := by
    change _=∫ x in K,(psi x*W x)*F (z,g x) ∂mu
    rw [← integral_indicator hK.measurableSet]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      by_cases hx : x∈K
      · simp only [Set.indicator_of_mem hx]
      · simp only [Set.indicator_of_notMem hx,hpsi0 x hx,zero_mul]
  obtain ⟨r,hr,hnear⟩ := joint_analytic_compact_parameter_disk hK hg hF
  refine ⟨P,hP,?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) hr] with z hz
  have hcont : ContinuousOn (fun x => F (z,g x)) K := by
    intro x hx
    exact ((hnear z hz x hx).continuousAt.comp
      (f := fun y => (z,g y)) (continuousAt_const.prodMk hg.continuousAt)).continuousWithinAt
  have hiK : Integrable (fun x => (psi x*W x)*F (z,g x)) (mu.restrict K) :=
    (integrable_of_carried_compact hK hmu hcont).bdd_mul
      (hpsi.mul hW.measurable).aestronglyMeasurable (hmu.mono fun x hx => hweight x hx)
  have hian : Integrable (fun x => (psi x*W x)*F (z,g x)) mu := by
    have hi := (integrable_indicator_iff hK.measurableSet).2 hiK
    apply hi.congr
    exact Eventually.of_forall fun x => by
      by_cases hx : x∈K
      · simp only [Set.indicator_of_mem hx]
      · simp only [Set.indicator_of_notMem hx,hpsi0 x hx,zero_mul]
  have heq : (fun x => chi x*W x*F (z,g x))=
      (fun x => (closedBall (0 : X) a).indicator (fun y => W y*F (z,g y)) x+
        (psi x*W x)*F (z,g x)) := by
    funext x
    by_cases hx : x∈closedBall (0 : X) a
    · simp only [psi,Set.indicator_of_mem hx]
      ring
    · simp only [psi,Set.indicator_of_notMem hx,sub_zero,zero_add]
  intro hib
  rw [heq]
  exact ⟨hib.add hian,by rw [integral_add hib hian,hpint]⟩

end
end BoundaryJets.Appendix

