import IsingCommon.UISDCEqualProofScalarSymmetry

/-! UISDC 1834–1855, 1969–1994. Dense prime outward obstructions
on the whole normalized unit circle. The prescribed low-temperature
negation and the complex conjugation on both phases are used on
genuine smooth outward paths. Axis and endpoint points follow by closure.
-/
namespace LinIsing.UISDC.Radial.Chart
noncomputable section
open Set Filter Complex Metric ISO EqualRatio Targets Arithmetic
open IsingManuscript.UISDC
open scoped Topology ContDiff ComplexConjugate
set_option maxHeartbeats 1300000

def scalarBlocked (p : LinIsing.UISDC.Phase) :=
  {z∈frontier (scalarDomain p) | ¬Extends (scalarDomain p) (isoReduced p) z}

theorem scalar_blocked_closed (p : LinIsing.UISDC.Phase) : IsClosed (scalarBlocked p) := by
  apply closure_subset_iff_isClosed.mp
  intro z hz
  have hf : z∈frontier (scalarDomain p):=closure_minimal (fun _ h => h.1) isClosed_frontier hz
  refine ⟨hf,?_⟩
  intro he
  obtain ⟨V,hV,hzV,G,hG,hmatch⟩:=Components.extension_full_side (scalar_inward_component p) hf he
  obtain ⟨q,hqV,hq⟩:=mem_closure_iff.mp hz V hV hzV
  exact hq.2 (Components.component_extension_of_full_side (scalar_inward_component _) hq.1 hV hqV hG hmatch)

theorem signed_prime_obstruction {D : PrimeFamily} (hD : Admissible D) (n b : Bool)
    (hn : n=true→physicalPhaseLong D.high=.low) :
    signedScalar n b (primeScalarRay D 0)∈scalarBlocked (physicalPhaseLong D.high) := by
  let p:=physicalPhaseLong D.high
  let k:=radialDerivativeOrder (particle D)
  let S:=signedScalar n b
  let c:=scalarReflect b
  let h:=fun t : ℝ => primeScalarRay D (t:ℂ)
  let w:=S (h 0)
  have hc : ContDiff ℝ ∞ c:=scalar_reflect_smooth b
  have hS : ContDiff ℝ ∞ S:=signed_scalar_smooth n b
  have hA:=prime_scalar_ray_analytic D
  have hh : ContDiffAt ℝ ∞ h 0:=by
    exact ((hA.contDiffAt (n:=∞)).restrict_scalars ℝ).comp_of_eq (f:=fun t : ℝ => (t:ℂ)) 0 Complex.ofRealCLM.contDiff.contDiffAt (by simp) (by simp)
  have hm : ContDiffAt ℝ ∞ (S ∘ h) 0:=hS.contDiffAt.comp _ hh
  have hq : w∈frontier (scalarDomain p):=by
    rw [scalar_frontier]
    change ‖signedScalar n b _‖=1
    rw [signed_scalar_norm]
    have H:=prime_scalar_boundary D
    rw [scalar_frontier] at H
    change ‖primeScalarRay D 0‖=1 at H
    simpa only [h,ofReal_zero] using H
  have h₀ : h 0=primeScalarRay D 0:=by simp [h]
  change signedScalar n b (primeScalarRay D 0)∈scalarBlocked p
  rw [←h₀]
  refine ⟨hq,?_⟩
  intro he
  obtain ⟨V,hV,hqV,G,hG,hEq⟩:=Components.extension_full_side (scalar_inward_component p) hq he
  let F:=c ∘ G ∘ S ∘ h
  have hG' : ContDiffAt ℝ ∞ G w:=((hG.analyticAt (hV.mem_nhds hqV)).contDiffAt (n:=∞)).restrict_scalars ℝ
  have hmid : ContDiffAt ℝ ∞ (G ∘ S ∘ h) 0:=hG'.comp (f:=S ∘ h) 0 hm
  have hF : ContDiffAt ℝ k F 0:=(hc.contDiffAt.comp (f:=G ∘ S ∘ h) 0 hmid).of_le (by simp)
  apply manuscript_prime_no_real_extension hD ⟨F,hF,?_⟩
  have ht:=hm.continuousAt.tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),ht.eventually (hV.mem_nhds hqV)] with t hpos hv
  obtain ⟨hd,he⟩:=prime_scalar_ray_inside D hpos
  have hne : h t≠0 := by
    have hρ:=positive_outward_norm D hpos
    have hn₀ : outward (zeta D) (t:ℂ)≠0:=norm_pos_iff.mp (by have hp : 0<t:=hpos;linarith)
    cases H:D.high <;> simp [h,primeScalarRay,H,hn₀]
  exact he.trans ((signed_scalar_observable p n b hn hd hne).trans
    (congrArg c (hEq ⟨signed_scalar_inside p n b hd,hv⟩).symm))

theorem unit_angle_conj (t : ℝ) : conj (unitAngle t)=unitAngle (-t) := by
  simp only [unitAngle,←exp_conj,map_mul,conj_ofReal,conj_I,ofReal_neg,mul_neg,neg_mul]

theorem unit_angle_inv (t : ℝ) : (unitAngle t)⁻¹=conj (unitAngle t) := by
  rw [unit_angle_conj];simp only [unitAngle,ofReal_neg,neg_mul,exp_neg]

theorem prime_ray_zero (D : PrimeFamily) : primeScalarRay D 0=scalarReflect D.high (zeta D) := by
  cases h:D.high
  · simp [primeScalarRay,h,outward,scalarReflect]
  · simpa [primeScalarRay,h,outward,scalarReflect,zeta,unitAngle] using unit_angle_inv (theta D)

theorem signed_prime_angle_dense (high n b : Bool) (hn : n=true→physicalPhaseLong high=.low)
    {θ : ℝ} (hθ : 0<θ) (hπ : θ<Real.pi) (hside : θ<Real.pi/2 ∨ high=true ∧ Real.pi/2<θ) :
    signedScalar n b (unitAngle θ)∈scalarBlocked (physicalPhaseLong high) := by
  let d:=if high then !b else b
  let F:=fun z : ℂ => signedScalar n d (scalarReflect high z)
  have hc : Continuous F:=(signed_scalar_smooth n d).continuous.comp (scalar_reflect_smooth high).continuous
  have eq (z : ℂ) : F z=signedScalar n b z:=by cases high <;> cases b <;> cases n <;> simp [F,d,signedScalar,scalarReflect]
  have m : MapsTo F {z | ∃ D : PrimeFamily,Admissible D ∧ D.high=high ∧ 0≤D.p ∧ z=zeta D}
      (scalarBlocked (physicalPhaseLong high)) := by
    rintro _ ⟨D,hD,he,_,rfl⟩
    have H:=signed_prime_obstruction hD n d (by simpa only [he] using hn)
    rw [prime_ray_zero,he] at H
    exact H
  rw [←eq]
  exact (scalar_blocked_closed _).closure_subset (m.closure hc (dense_prime_arc high hθ hπ hside 0))

theorem physical_closed_arc (high n b : Bool) (hn : n=true→physicalPhaseLong high=.low)
    {a d : ℝ} (ha : a<d) (hI : ∀ t∈Ioo a d,0<t ∧ t<Real.pi ∧ (t<Real.pi/2 ∨ high=true ∧ Real.pi/2<t)) :
    MapsTo (fun t => signedScalar n b (unitAngle t)) (Icc a d) (scalarBlocked (physicalPhaseLong high)) := by
  let F:=fun t : ℝ => signedScalar n b (unitAngle t)
  have H : MapsTo F (Ioo a d) (scalarBlocked (physicalPhaseLong high)):=by
    intro t ht
    obtain ⟨h₁,h₂,h₃⟩:=hI t ht
    exact signed_prime_angle_dense high n b hn h₁ h₂ h₃
  have hC : Continuous F:=(signed_scalar_smooth n b).continuous.comp (by unfold unitAngle;fun_prop)
  intro t ht
  exact (scalar_blocked_closed _).closure_subset (H.closure hC (by rwa [closure_Ioo ha.ne]))

theorem blocked_upper_circle (high b : Bool) {θ : ℝ} (hθ : θ∈Icc 0 Real.pi) :
    scalarReflect b (unitAngle θ)∈scalarBlocked (physicalPhaseLong high) := by
  have hπ:=Real.pi_pos
  have acute (n b' : Bool) (hn : n=true→physicalPhaseLong high=.low) :
      MapsTo (fun t => signedScalar n b' (unitAngle t)) (Icc 0 (Real.pi/2)) (scalarBlocked (physicalPhaseLong high)) :=
    physical_closed_arc high n b' hn (by linarith) (fun t ht => ⟨ht.1,by linarith [ht.2],Or.inl ht.2⟩)
  by_cases h : θ≤Real.pi/2
  · exact acute false b (by simp) ⟨hθ.1,h⟩
  cases hi:high
  · have H:=acute true (!b) (by simp [physicalPhaseLong,hi]) (show Real.pi-θ∈Icc 0 (Real.pi/2) from ⟨by linarith [hθ.2],by linarith⟩)
    rw [hi] at H
    have hR:=reflected_unit_angle θ
    rw [unit_angle_inv] at hR
    simpa [signedScalar,scalarReflect,hR] using (by cases b <;> simpa [signedScalar,scalarReflect,hR] using H :
      scalarReflect b (unitAngle θ)∈scalarBlocked (physicalPhaseLong false))
  · have H:=physical_closed_arc true false b (by simp) (a:=Real.pi/2) (d:=Real.pi) (by linarith)
      (fun t ht => ⟨by linarith [ht.1],ht.2,Or.inr ⟨rfl,ht.1⟩⟩) (show θ∈Icc (Real.pi/2) Real.pi from ⟨le_of_not_ge h,hθ.2⟩)
    exact H

theorem manuscript_equal_scalar_boundary (p : LinIsing.UISDC.Phase) : naturalBoundary (scalarDomain p) (isoReduced p) := by
  intro z hz
  rw [scalar_frontier] at hz
  have hnorm : ‖z‖=1:=hz
  let high:=decide (p=.high)
  have he : physicalPhaseLong high=p:=by cases p <;> rfl
  have hu : unitAngle z.arg=z:=by simpa only [unitAngle,hnorm,ofReal_one,one_mul] using norm_mul_exp_arg_mul_I z
  have h : z∈scalarBlocked (physicalPhaseLong high):=by
    rcases le_total 0 z.arg with ha|ha
    · simpa only [scalarReflect,Bool.false_eq_true,ite_false,hu] using blocked_upper_circle high false ⟨ha,arg_le_pi z⟩
    · have hc : -z.arg∈Icc 0 Real.pi:=⟨by linarith,by linarith [neg_pi_lt_arg z]⟩
      simpa only [scalarReflect,ite_true,unit_angle_conj,neg_neg,hu] using blocked_upper_circle high true hc
  rw [he] at h
  exact h.2

end
end LinIsing.UISDC.Radial.Chart
