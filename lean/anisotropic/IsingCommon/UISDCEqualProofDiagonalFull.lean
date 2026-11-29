import IsingCommon.UISDCEqualProofDiagonalParticle
/-! UISDC 2013–2067. Lower regular terms, the actual first diagonal two-center
term, the higher full parity series and the physical temperature unit. -/
namespace LinIsing.UISDC.Radial.Diagonal
noncomputable section
open Set Filter Complex Metric Asymptotics ISO EqualRatio Arithmetic Chart
open IsingManuscript.UISDC
open scoped Topology BigOperators ComplexConjugate
set_option maxHeartbeats 1300000

theorem diagonal_lower_regular {d N : ℕ} {θ : ℝ} (high : Bool) (hd : 5≤d) (hd6 : d≠6)
    (hζ : IsPrimitiveRoot (unitAngle θ) d) (hθ : θ∈Ioo 0 Real.pi) (hN : 0<N)
    (hb : N<firstNumber high d) (hpar : high=false→Even N) (j : ℕ) :
    let x:=2*Real.cos θ
    let W:=energyOnRadius x (unitAngle θ)
    radialRemainder (fun t : ℝ => iteratedDeriv j (fun z => particleCoefficient .plus N (W z)) (t:ℂ)) (fun _ => 1) := by
  intro x W
  have hc:=diagonal_real_nonzero hd hd6 hζ
  have hx : x≠0:=mul_ne_zero (by norm_num) hc
  have hs:=Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hh:=strict_cos_bounds hθ.1 hθ.2
  rcases lt_or_gt_of_ne hx with hn|hp
  · let neg:=reflectedMomentum N false
    have he : -x∉signedExceptions neg N:=by
      intro he
      rcases (signed_exceptions_eq hN neg _).mp he with ⟨q,hq,H⟩|⟨q,t,hq,ht,H⟩
      · exact diagonal_reflected_endpoint hd hd6 hζ hN hq H
      · apply diagonal_lower_grid high hd hd6 hζ hN hpar hb
          ((diagonal_signed_reflection N q).mp hq) ((diagonal_signed_reflection N t).mp ht)
        rw [Real.cos_pi_sub,Real.cos_pi_sub]
        change -x=_ at H
        change x=_
        linarith
    have H:=regular_signed_particle_radial (neg_pos.mpr hn) (by dsimp [x];linarith [hh.1])
      (by simpa only [Real.sin_pi_sub] using hs : 0<Real.sin (Real.pi-θ)) N neg he j
    have hj:=reflected_radial_jets (x:=x) hs N false
    exact (conjugate_bound ((-1:ℂ)^N) H).congr' (hj.mono (fun t ht => (ht j).symm)) EventuallyEq.rfl
  · have he : x∉signedExceptions false N:=by
      intro he
      rcases (signed_exceptions_eq hN false _).mp he with ⟨q,hq,H⟩|⟨q,t,hq,ht,H⟩
      · exact (diagonal_no_endpoint hd hd6 hζ hN hq).1 H
      · exact diagonal_lower_grid high hd hd6 hζ hN hpar hb hq ht H
    exact regular_signed_particle_radial hp (by dsimp [x];linarith [hh.2]) hs N false he j

theorem physical_parity_index (high : Bool) {n : ℕ} (hn : 0<n) (hp : n%2=1 ↔ high=true) :
    ∃ i,particleNumber (physicalPhase high) i=n ∧ i≤n := by
  cases high
  · refine ⟨n/2-1,?_,by omega⟩
    change 2*(n/2-1+1)=n
    simp at hp
    omega
  · refine ⟨n/2,?_,by omega⟩
    change 2*(n/2)+1=n
    simp at hp
    omega

theorem all_parity_three_blocks (high : Bool) {n : ℕ} (hn : 0<n) (hpar : n%2=1 ↔ high=true)
    {w : ℂ} (hw : w∈slitEnergySet) :
    let p:=physicalPhase high
    fullEnergy p .plus w=lowerParticleBlock p n w+particleCoefficient .plus n w+tailEnergy p .plus n w := by
  intro p
  obtain ⟨i,hi,hbound⟩:=physical_parity_index high hn hpar
  rw [physical_head_tail_split p .plus n hw]
  congr 1
  let V := fun k => particleCoefficient .plus (particleNumber p k) w
  have u (k) : (if n<particleNumber p k then 0 else V k)=
      (if particleNumber p k<n then V k else 0)+(if k=i then particleCoefficient .plus n w else 0) := by
    by_cases h:k=i
    · subst k
      change particleNumber p i=n at hi
      simp [hi,V]
    · have hh : particleNumber p k≠n:=fun hh => h (physical_phase_order_injective p (hh.trans hi.symm))
      rcases lt_or_gt_of_ne hh with H|H <;> simp [V,h,H,not_lt.mpr H.le]
  unfold finiteParticleHead lowerParticleBlock
  change (∑ k∈Finset.range (n+1),if n<particleNumber p k then 0 else V k)=_
  simp_rw [u]
  rw [Finset.sum_add_distrib]
  have hbi : ¬ n < i :=not_lt.mpr hbound
  simp [hbi,V]

theorem diagonal_lower_block {d : ℕ} {θ : ℝ} (high : Bool) (hd : 5≤d) (hd6 : d≠6)
    (hζ : IsPrimitiveRoot (unitAngle θ) d) (hθ : θ∈Ioo 0 Real.pi) (j : ℕ) :
    let n:=firstNumber high d
    let p:=physicalPhase high
    let W:=energyOnRadius (2*Real.cos θ) (unitAngle θ)
    radialRemainder (fun t : ℝ => iteratedDeriv j (fun z => lowerParticleBlock p n (W z)) (t:ℂ)) (fun _ => 1) := by
  intro n p W
  let F := fun i z => if particleNumber p i<n then particleCoefficient .plus (particleNumber p i) (W z) else 0
  have hb (i : ℕ) (_ : i∈Finset.range (n+1)) :
      (fun t : ℝ => iteratedDeriv j (F i) (t:ℂ))=O[𝓝[>] 0] (fun _ => (1:ℝ)) := by
    by_cases H : particleNumber p i<n
    · simpa only [F,W,radialRemainder,ite_eq_left H] using diagonal_lower_regular high hd hd6 hζ hθ (physical_phase_order_positive p i) H (fun hf => by simp [p,Chart.physicalPhase,hf,particleNumber]) j
    · have hzero : F i=0 := by funext z;simp [F,H]
      simp only [hzero,iteratedDeriv_const_zero]
      exact isBigO_zero _ _
  have hSum:=IsBigO.sum (s:=Finset.range (n+1)) hb
  have hW : AnalyticAt ℂ W 0:=analyticAt_const.add (radial_energy_analytic _)
  have hs:=Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  apply hSum.congr' _ EventuallyEq.rfl
  filter_upwards [positive_cast_tendsto.eventually hW.eventually_analyticAt,(positive_radius_upper hs).eventually self_mem_nhdsWithin] with t hWt ht
  have hu : 0<(W (t:ℂ)).im:=by simpa [W,energyOnRadius,openUpper,unitAngle] using ht
  have hA (i : ℕ) : AnalyticAt ℂ (F i) (t:ℂ):=by
    by_cases H : particleNumber p i<n
    · simp only [F,ite_eq_left H]
      exact (physical_particle_slit_analytic (physical_phase_order_positive p i) .plus _ (Or.inl hu.ne')).comp hWt
    · simp only [F,ite_eq_right H]
      exact analyticAt_const
  simpa only [lowerParticleBlock,Finset.sum_apply,F] using
    (iteratedDeriv_fun_sum (I:=Finset.range (n+1)) (n:=j) (fun i _=>(hA i).contDiffAt)).symm

theorem diagonal_raw_full {d : ℕ} {θ : ℝ} (high : Bool) (hd : 5≤d) (hd6 : d≠6)
    (ho : high=true→Odd d) (hζ : IsPrimitiveRoot (unitAngle θ) d) (ha : θ∈Ioo 0 Real.pi) :
    let x:=2*Real.cos θ
    let n:=firstNumber high d
    let k:=radialDerivativeOrder n
    let ν:=(k:ℝ)+1-Negative.alpha n
    let W:=energyOnRadius x (unitAngle θ)
    let f:=fun z => fullEnergy (physicalPhase high) .plus (W z)
    let L:=diagonalAmplitude n x θ
    radialRemainder (fun t : ℝ => iteratedDeriv k f (t:ℂ)-L/(t^ν:ℝ)) (radialWeight ν) ∧
      ∀ j<k,radialRemainder (fun t : ℝ => iteratedDeriv j f (t:ℂ)) (radialWeight ν) := by
  intro x n k ν W f L
  let p:=physicalPhase high
  let low:=fun z => lowerParticleBlock p n (W z)
  let first:=fun z => particleCoefficient .plus n (W z)
  let tail:=fun z => tailEnergy p .plus n (W z)
  have hθ:=Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2
  have hn : 5≤n:=first_number_ge high hd
  have hN : 2≤n:=by omega
  have hh:=strict_cos_bounds ha.1 ha.2
  have hsign : x≠0:=mul_ne_zero (by norm_num) (diagonal_real_nonzero hd hd6 hζ)
  have hx : x∈Ioo 0 2 ∨ x∈Ioo (-2) 0:=(lt_or_gt_of_ne hsign).elim
    (fun h => Or.inr ⟨by dsimp [x];linarith [hh.1],h⟩) (fun h => Or.inl ⟨h,by dsimp [x];linarith [hh.2]⟩)
  have h₁:=(physical_diagonal_particle high hd hd6 hζ ha).2
  have hpar:=diagonal_phase_parity high ho (d:=d)
  have hT:=actual_higher_radial_jets hx hθ hN high false hpar
  have hW : AnalyticAt ℂ W 0:=analyticAt_const.add (radial_energy_analytic _)
  have hJ : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),∀ j,iteratedDeriv j f (t:ℂ)=
      iteratedDeriv j low (t:ℂ)+iteratedDeriv j first (t:ℂ)+iteratedDeriv j tail (t:ℂ) := by
    filter_upwards [positive_cast_tendsto.eventually hW.eventually_analyticAt,
      (positive_radius_upper hθ).eventually self_mem_nhdsWithin] with t hWt ht
    have hu : 0<(W (t:ℂ)).im:=by simpa [W,energyOnRadius,openUpper,unitAngle] using ht
    have hw : W (t:ℂ)∈slitEnergySet:=Or.inl hu.ne'
    have hF : AnalyticAt ℂ first (t:ℂ):=(physical_particle_slit_analytic (by omega) .plus _ hw).comp hWt
    have hT' : AnalyticAt ℂ tail (t:ℂ):=(tailEnergy_analytic p .plus n _ hw).comp hWt
    have hL : AnalyticAt ℂ low (t:ℂ):=by
      unfold low lowerParticleBlock
      apply Finset.analyticAt_fun_sum
      intro i _
      by_cases H:particleNumber p i<n
      · simp only [ite_eq_left H];exact (physical_particle_slit_analytic (physical_phase_order_positive p i) .plus _ hw).comp hWt
      · simp only [ite_eq_right H];exact analyticAt_const
    have he : f=ᶠ[𝓝 (t:ℂ)] fun z => (low z+first z)+tail z :=
      (hWt.continuousAt.tendsto.eventually (slitEnergySet_open.mem_nhds hw)).mono
        (fun _ hz => all_parity_three_blocks high (by omega) hpar hz)
    intro j
    rw [he.iteratedDeriv_eq j,iteratedDeriv_fun_add (f:=fun z => low z+first z) (g:=tail)
      (hL.add hF).contDiffAt hT'.contDiffAt,iteratedDeriv_fun_add hL.contDiffAt hF.contDiffAt]
  have hOne : (fun _ : ℝ => (1:ℝ))=O[𝓝[>] 0] radialWeight ν:=one_le_logweight (ν=1)
  constructor
  · have hb:=((diagonal_lower_block high hd hd6 hζ ha k).trans hOne).add (h₁.1.add ((hT k le_rfl).trans hOne))
    apply hb.congr' _ EventuallyEq.rfl
    filter_upwards [hJ] with t ht
    change iteratedDeriv k low (t:ℂ)+(iteratedDeriv k first (t:ℂ)-L/(t^ν:ℝ)+iteratedDeriv k tail (t:ℂ))=iteratedDeriv k f (t:ℂ)-L/(t^ν:ℝ)
    rw [ht k]
    ring
  · intro j hj
    have hD' : (fun t : ℝ => if ν=1 ∧ j+1=k then 1+|Real.log t| else (1:ℝ))=O[𝓝[>] 0] radialWeight ν := by
      change _=O[𝓝[>] 0] (fun t : ℝ => if ν=1 then 1+|Real.log t| else 1)
      by_cases h:ν=1
      · by_cases h':j+1=k
        · simpa [h,h'] using (isBigO_refl (fun t : ℝ => 1+|Real.log t|) (𝓝[>] 0))
        · simp only [h',and_false,ite_false]
          exact hOne
      · simp only [h,false_and,ite_false];exact isBigO_refl _ _
    have hb:=(((diagonal_lower_block high hd hd6 hζ ha j).trans hOne).add ((h₁.2 j hj).trans hD')).add ((hT j hj.le).trans hOne)
    apply hb.congr' _ EventuallyEq.rfl
    filter_upwards [hJ] with t ht
    change iteratedDeriv j low (t:ℂ)+iteratedDeriv j first (t:ℂ)+iteratedDeriv j tail (t:ℂ)=iteratedDeriv j f (t:ℂ)
    exact (ht j).symm

theorem primitive_unit_off_axes {d : ℕ} {θ : ℝ} (hd : 5≤d) (hζ : IsPrimitiveRoot (unitAngle θ) d) :
    offUnitAxes (unitAngle θ) := by
  refine ⟨norm_exp_ofReal_mul_I _,fun H => ?_⟩
  have hh:=Nat.le_of_dvd (by decide : 0<4) ((hζ.pow_eq_one_iff_dvd 4).mp H)
  omega

theorem true_diagonal_energy (θ : ℝ) {z : ℂ} (hz : 1+z≠0) :
    energyOnRadius (2*Real.cos θ) (unitAngle θ) z=energy (outward (unitAngle θ) z) := by
  rw [energyOnRadius,ofReal_mul,ofReal_ofNat,←unitAngle_trace]
  exact radial_energy_exact hz

theorem diagonal_outward_norm (θ : ℝ) {t : ℝ} (ht : 0<t) :
    ‖outward (unitAngle θ) (t:ℂ)‖=1+t := by
  rw [outward,norm_mul,show ‖unitAngle θ‖=1 from norm_exp_ofReal_mul_I _,mul_one,←ofReal_one,←ofReal_add,
    Complex.norm_real,Real.norm_of_nonneg (by linarith : 0≤1+t)]

def diagonalG (high : Bool) (θ : ℝ) (t : ℝ) := exteriorPhysical high (outward (unitAngle θ) (t:ℂ))

theorem diagonal_positive_ray (high : Bool) (θ : ℝ) {t : ℝ} (ht : 0<t) :
    let W:=energyOnRadius (2*Real.cos θ) (unitAngle θ)
    let f:=fun z => fullEnergy (physicalPhase high) .plus (W z)
    let a:=fun z => pFactor high (outward (unitAngle θ) z)
    AnalyticAt ℂ f (t:ℂ) ∧ AnalyticAt ℂ a (t:ℂ) ∧ diagonalG high θ t=a (t:ℂ)*f (t:ℂ) := by
  intro W f a
  let u:=outward (unitAngle θ) (t:ℂ)
  have hext : 1<‖u‖ := by rw [show ‖u‖=1+t from diagonal_outward_norm θ ht];linarith
  have hu : u≠0:=norm_pos_iff.mp (zero_lt_one.trans hext)
  have hdom : u∈complexDomain .low:=hext
  have ho : 1+(t:ℂ)≠0:=by exact_mod_cast (show 1+t≠0 by linarith)
  have hE:=true_diagonal_energy θ ho
  have hslit := energy_mem_slit hu hext.ne'
  have hΩ : AnalyticAt ℂ (energyOnRadius (2*Real.cos θ) (unitAngle θ)) (t:ℂ):=by
    unfold energyOnRadius radialDisplacement
    fun_prop (disch := exact ho)
  have hW : AnalyticAt ℂ (fullEnergy (physicalPhase high) .plus) (energyOnRadius (2*Real.cos θ) (unitAngle θ) (t:ℂ)):=
    fullEnergy_analytic _ _ _ (hE ▸ hslit)
  have hP:=multiplier_analytic high (physical_prefactor_analytic_domain .low hdom hu)
  refine ⟨hW.comp hΩ,hP.comp (f:=outward (unitAngle θ)) ((analyticAt_const.add analyticAt_id).mul analyticAt_const),?_⟩
  unfold diagonalG exteriorPhysical a f W fullEnergy
  rw [hE]
  apply congrArg (fun V : ℂ => pFactor high u*V)
  apply tsum_congr
  intro i
  exact (signed_common_coefficient hslit _ false).trans (by rw [same_parity_number];rfl)

theorem physical_diagonal_full {d : ℕ} {θ : ℝ} (high : Bool) (hd : 5≤d) (hd6 : d≠6)
    (ho : high=true→Odd d) (hζ : IsPrimitiveRoot (unitAngle θ) d) (hθ : θ∈Ioo 0 Real.pi) :
    let n:=firstNumber high d
    let k:=radialDerivativeOrder n
    let ν:=(k:ℝ)+1-Negative.alpha n
    let A:=pFactor high (unitAngle θ)*diagonalAmplitude n (2*Real.cos θ) θ
    A≠0 ∧ radialRemainder (fun t : ℝ => iteratedDeriv k (diagonalG high θ) t-A/(t^ν:ℝ)) (radialWeight ν) ∧
      ¬∃ F : ℝ→ℂ,ContDiffAt ℝ k F 0 ∧ diagonalG high θ=ᶠ[𝓝[>] 0] F := by
  intro n k ν A
  let W:=energyOnRadius (2*Real.cos θ) (unitAngle θ)
  let f:=fun z => fullEnergy (physicalPhase high) .plus (W z)
  let a:=fun z => pFactor high (outward (unitAngle θ) z)
  let L:=diagonalAmplitude n (2*Real.cos θ) θ
  have hn : 0<n:=by have h:=first_number_ge high hd;dsimp [n];omega
  have h₀:=primitive_unit_off_axes hd hζ
  have hfac:=physical_prefactor_unit .low h₀
  have hpf : pFactor high (unitAngle θ)≠0:=by rw [physical_prefactor_literal];apply mul_ne_zero;cases high;exact one_ne_zero;exact off_axes_ne_zero h₀;exact hfac.2
  have hL:=(physical_diagonal_particle high hd hd6 hζ hθ).1
  have hA : A≠0:=mul_ne_zero hpf hL
  have hpa : AnalyticAt ℂ a 0:=by
    apply AnalyticAt.comp_of_eq (multiplier_analytic high hfac.1) (f:=outward (unitAngle θ)) ((analyticAt_const.add analyticAt_id).mul analyticAt_const)
    simp [outward]
  have hraw:=diagonal_raw_full high hd hd6 ho hζ hθ
  have hf : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),AnalyticAt ℂ f (t:ℂ):=Filter.eventually_of_mem self_mem_nhdsWithin
    (fun _ ht => (diagonal_positive_ray high θ ht).1)
  have H:=regular_unit_product_top hpa k (exponent_le_one hn) L hf hraw.1 hraw.2
  have hfinal : radialRemainder (fun t : ℝ => iteratedDeriv k (diagonalG high θ) t-A/(t^ν:ℝ)) (radialWeight ν):=by
    apply H.congr' _ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht
    have he : diagonalG high θ=ᶠ[𝓝 t] (fun v : ℝ => a (v:ℂ)*f (v:ℂ)):=Filter.eventually_of_mem (Ioi_mem_nhds ht)
      (fun _ h => (diagonal_positive_ray high θ h).2.2)
    have ha:=(diagonal_positive_ray high θ ht).2.1.mul (diagonal_positive_ray high θ ht).1
    rw [he.iteratedDeriv_eq k,cast_complex_jets (fun z => a z*f z) ha k]
    simp only [a,outward,add_zero,one_mul,A,L,k,ν]
  exact ⟨hA,hfinal,nonzero_top_excludes_Ck hA (critical_exponent_positive hn) hfinal⟩

end
end LinIsing.UISDC.Radial.Diagonal
