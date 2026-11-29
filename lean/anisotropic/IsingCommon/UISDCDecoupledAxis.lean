import IsingCommon.UISDCComplexAngularSite
import IsingCommon.ISOOneParticle
import IsingCommon.ISOGeometricFlux

/-! The one-particle lattice sum, vanishing higher odd coefficients on
the axes, and the bilateral independent-chain susceptibility. -/
namespace LinIsing.UISDC.RealLattice
noncomputable section
open Complex Filter Set MeasureTheory
open scoped Topology BigOperators
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

theorem one_angular_kernel (W : ℝ→ℂ) :
    Angular.coefficient 1 false 0 W=(1+Angular.root (W 0))/(1-Angular.root (W 0))*Angular.oneBody (Angular.root (W 0)) := by
  have hbox : (pi univ (fun _ : Fin 0=>Ioc (-Real.pi) Real.pi))=univ := by ext x;simp
  have hq (x : Fin 0→ℝ) : Angular.constrainedAngles (Angular.momentAngle false) x 0=0 := by
    change @Fin.lastCases 0 (fun _=>ℝ) (0-∑ i,x i) x (Fin.last 0)=(0:ℝ)
    rw [Fin.lastCases_last];simp
  rw [show (1:ℕ)=0+1 by decide,Angular.coefficient]
  rw [hbox,setIntegral_univ,Measure.volume_pi_eq_dirac (0:Fin 0→ℝ),integral_dirac]
  simp [Angular.coefficientIntegrand,Angular.kernelSign,hq, Finset.prod_filter]

theorem site_first_nonzero_axis (phase : Phase) {K : Coupling} (hK : K∈phaseDomain phase) (hS : S K≠0) :
    (A K-T K-S K)*fullSiteSum K 1=1 := by
  let W:=angularEnergy K 0
  let u:=Angular.root W
  have hW:=angularEnergy_offSegment (InteriorSite.phase_in_complement phase hK) hS 0
  have hρ:=ISO.diskRoot_spec hW
  have hu : ISO.solvesDispersion W u ∧ ‖u‖<1:=by
    have hh:=Angular.root_of_decaying hρ.1 hρ.2
    change ISO.solvesDispersion (angularEnergy K 0) (Angular.root (angularEnergy K 0)) ∧ _
    simpa only [u,W,hh] using hρ
  have h₁ : (1+u)/(1-u)*Angular.oneBody u=(W-1)⁻¹ := by
    have h:=ISO.particle_one_quotient (E:=W+1) .plus (u:=u) (by simpa [ISO.signValue] using hu.1) hu.2
    simpa only [ISO.signValue,one_mul,mul_one,show W+1-2=W-1 by ring,ISO.oneBody,Angular.oneBody] using h
  have hden : A K-T K-S K≠0:=by
    intro e
    apply InteriorSite.phase_in_complement phase hK
    exact ⟨1,by norm_num,1,by norm_num,by push_cast;linear_combination e⟩
  have hWone : W-1=(A K-T K-S K)/S K:=by
    dsimp [W,angularEnergy,angularNumerator];simp only [Real.cos_zero,ofReal_one,mul_one];field_simp
  have hsite:=complex_angular_site phase hK hS 1 (by decide)
  simp only [pow_one,ISO.pairCount,Nat.zero_add,pow_zero,one_mul,one_angular_kernel] at hsite
  change S K*fullSiteSum K 1=(1+u)/(1-u)*Angular.oneBody u at hsite
  rw [h₁,hWone,inv_div] at hsite
  have hh:= (eq_div_iff hden).mp hsite
  apply (mul_left_cancel₀ hS)
  linear_combination hh

theorem physical_first_lattice (phase : Phase) {K : Coupling} (hK : K∈phaseDomain phase) :
    fullSiteSum K 1=(A K-T K-S K)⁻¹ := by
  let g:=fun L : Coupling=>(A L-T L-S L)*fullSiteSum L 1
  have hop : IsOpen (phaseDomain phase):=by cases phase <;> first | exact DomainTopology.high_open | exact DomainTopology.low_open
  obtain ⟨a,b,hR⟩:=real_phase_seed phase
  have hc : IsPreconnected (phaseDomain phase) := by rw [Components.physical_component phase hR];exact isPreconnected_connectedComponentIn
  have hg : DifferentiableOn ℂ g (phaseDomain phase) := by
    intro L hl
    have ha : DifferentiableAt ℂ (fun N=>A N-T N-S N) L:=by unfold A T S z w;fun_prop
    exact (ha.mul (InteriorSite.full_site_differentiable 1 (by decide) (InteriorSite.phase_in_complement phase hl))).differentiableWithinAt
  have H : g K=1 := by
    apply physical_rectangle_identity hop hc hg (differentiableOn_const (c:=(1:ℂ))) (Components.real_point_mem phase hR) _ hK
    filter_upwards [(real_phase_open phase).mem_nhds hR] with t ht
    have hs : S ((t.1:ℂ),(t.2:ℂ))≠0 := by
      change Complex.sinh (2*(t.1:ℂ))≠0
      exact_mod_cast (Real.sinh_pos_iff.mpr (mul_pos two_pos ht.1)).ne'
    exact site_first_nonzero_axis phase (Components.real_point_mem phase ht) hs
  exact eq_inv_of_mul_eq_one_left (by simpa only [g,mul_comm] using H)

theorem axis_higher_particles {K : Coupling} (hp : p K=0) (k : ℕ) :
    globalParticle .high (k+1) K=0 := by simp [globalParticle,hp]

theorem physical_axis_value {K : Coupling} (hK : K∈phaseDomain .high) (hp : p K=0) :
    susceptibility .high K=(A K-T K-S K)⁻¹ := by
  unfold susceptibility
  rw [tsum_eq_single 0 (fun k hk=>by obtain ⟨l,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hk;exact axis_higher_particles hp l)]
  simpa [globalParticle,globalPrefix,particleIndex,hp] using physical_first_lattice .high hK

theorem physical_x_axis {t : ℂ} (hK : (t,0)∈phaseDomain .high) :
    susceptibility .high (t,0)=Complex.exp (2*t) := by
  have h:=physical_axis_value hK (by simp [p,T,w])
  simpa [A,T,S,z,w,Complex.cosh_sub_sinh,Complex.exp_neg] using h

theorem real_x_axis (x : ℝ) : ((x:ℂ),0)∈phaseDomain .high := by
  change _∈domainH
  simpa [domainH,z,w] using
    (show (0:ℝ)<Real.pi/2 ∧ 0<Real.pi/2 ∧ 0<1 ∧ Real.tanh |2*x|<1 from
      ⟨half_pos Real.pi_pos,half_pos Real.pi_pos,zero_lt_one,Real.tanh_lt_one _⟩)

theorem independent_chain_sum (x : ℝ) :
    HasSum (fun m : ℤ=>(Real.tanh x:ℂ)^m.natAbs) (susceptibility .high ((x:ℂ),0)) := by
  rw [physical_x_axis (real_x_axis x)]
  have h : ‖(Real.tanh x:ℂ)‖<1:=by simpa only [norm_real,Real.norm_eq_abs] using Real.abs_tanh_lt_one x
  convert ISO.two_sided_geometric h using 1
  norm_cast
  rw [Real.tanh_eq_sinh_div_cosh]
  have hc:= (Real.cosh_pos x).ne'
  have e:=Real.cosh_sub_sinh x
  have hden:(Real.cosh x-Real.sinh x)≠0:=e.trans_ne (Real.exp_ne_zero _)
  rw [show Real.exp (2*x)=Real.exp x/Real.exp (-x) by rw [←Real.exp_sub];congr 1;ring,
    ←Real.cosh_add_sinh,←e]
  field_simp

theorem axis_entire_extension : Differentiable ℂ (fun z : ℂ=>Complex.exp (2*z)) ∧
    ∀ x : ℝ,susceptibility .high ((x:ℂ),0)=Complex.exp (2*(x:ℂ)) := by
  exact ⟨by fun_prop,fun x=>physical_x_axis (real_x_axis x)⟩

end
end LinIsing.UISDC.RealLattice
