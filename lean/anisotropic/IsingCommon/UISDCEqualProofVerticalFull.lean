import IsingCommon.UISDCEqualProofVerticalPeriod
import IsingCommon.UISDCEqualProofDiagonalFull
import IsingCommon.UISDCEqualProofZetaDerivative

/-! UISDC 2083–2097. The true transverse complex energy coordinate,
two chart amplitudes, and bounded higher parity derivatives on the
closed energy strip, before returning to the physical energy germ. -/
namespace LinIsing.UISDC.Radial.Diagonal
noncomputable section
open Set Filter Complex Metric Asymptotics ISO EqualRatio Arithmetic Chart Targets
open IsingManuscript.UISDC
open scoped Topology BigOperators
set_option maxHeartbeats 1500000

theorem vertical_enters_upper :
    Tendsto (fun t : ℝ => I*(t:ℂ)) (𝓝[>] 0) (𝓝[openUpper] 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · simpa only [mul_zero] using tendsto_const_nhds (x:=I) |>.mul positive_cast_tendsto
  · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht
    change 0<(I*(t:ℂ)).im
    simpa using ht

theorem vertical_particle_center_sum {m : ℕ} (hm : 0<m) (σ : Sign) {x : ℝ} (hx : 0<x)
    (hx' : x<2)
    (hno : ∀ t,onGrid σ (m+1) t → x≠1+Real.cos t) :
    let n:=m+1
    let k:=radialDerivativeOrder n
    let ν:=(k:ℝ)+1-Negative.alpha n
    let S:=collisionCenters σ x m
    let L:=fun q => energyChartAmplitude n (Real.pi/6) (x*(1-Real.cos q*Real.cos (boundaryPhase x q)))
    let F:=fun z : ℂ => particleCoefficient σ n ((x:ℂ)+I*z)
    ((fun t : ℝ => iteratedDeriv k F (t:ℂ)-(∑ q∈S,L q)/(t^ν:ℝ))=O[𝓝[>] 0]
       (fun t => if ν=1 then 1+|Real.log t| else (1:ℝ))) ∧
    ∀ j<k,(fun t : ℝ => iteratedDeriv j F (t:ℂ))=O[𝓝[>] 0]
      (fun t => if ν=1 ∧ j+1=k then 1+|Real.log t| else (1:ℝ)) := by
  intro n k ν S L F
  have hq (q : ℝ) (hq : q∈S) := original_vertical_point_top hm hx hx' (collisionCenters_mem.mp hq)
  obtain ⟨R,⟨G,hG,hE,hCA⟩,hper⟩:=
    ((finite_unrotated_periods hm σ hx hx' hno).and ((Filter.eventually_all_finset S).mpr hq)).exists
  let T:=fun z : ℂ => I*z
  let H:=fun z => G ((x:ℂ)+T z)
  let C:=fun q z => localChartIntegral m σ x q 1 R (T z)
  have hT : AnalyticAt ℂ T 0:=analyticAt_const.mul analyticAt_id
  have hT0 : T 0=0:=by simp [T]
  have hH : AnalyticAt ℂ H 0:=hG.comp_of_eq (analyticAt_const.add hT) (by rw [hT0,add_zero])
  have hcast : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 0) (𝓝 0):=by
    simpa only [ofReal_zero] using continuous_ofReal.continuousAt.tendsto.mono_left
      (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  have hpos:=vertical_enters_upper
  have hjet : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),∀ j,iteratedDeriv j F (t:ℂ)=
      iteratedDeriv j H (t:ℂ)+∑ q∈S,iteratedDeriv j (C q) (t:ℂ) := by
    filter_upwards [hpos.eventually hE,hpos.eventually hCA,hcast.eventually hT.eventually_analyticAt,
      hcast.eventually hH.eventually_analyticAt] with t he ha hTt hHt
    have hC (q) (hq : q∈S) : AnalyticAt ℂ (C q) (t:ℂ):=(ha q hq).comp hTt
    have he' : F=ᶠ[𝓝 (t:ℂ)] (fun z => H z+∑ q∈S,C q z):=he.comp_tendsto hTt.continuousAt.tendsto
    intro j
    rw [he'.iteratedDeriv_eq j,iteratedDeriv_fun_add hHt.contDiffAt
      (Finset.analyticAt_fun_sum _ hC).contDiffAt,iteratedDeriv_fun_sum (fun q hq => (hC q hq).contDiffAt)]
  constructor
  · have hp (q : ℝ) (hq : q∈S) :
        (fun t : ℝ => iteratedDeriv k (C q) (t:ℂ)-L q/(t^ν:ℝ))=O[𝓝[>] 0]
          (fun t => if ν=1 then 1+|Real.log t| else (1:ℝ)) := (hper q hq).1
    have hsum:=IsBigO.sum (s:=S) hp
    have he:=((regular_radial_bound hH k).trans (one_le_logweight (ν=1))).add hsum
    apply he.congr' _ EventuallyEq.rfl
    filter_upwards [hjet] with t ht
    rw [ht k]
    simp only [Finset.sum_apply,Finset.sum_sub_distrib,Finset.sum_div]
    ring
  · intro j hj
    have hp (q : ℝ) (hq : q∈S) :
        (fun t : ℝ => iteratedDeriv j (C q) (t:ℂ))=O[𝓝[>] 0]
          (fun t => if ν=1 ∧ j+1=k then 1+|Real.log t| else (1:ℝ)) := (hper q hq).2 j hj
    have hsum:=IsBigO.sum (s:=S) hp
    have he:=((regular_radial_bound hH j).trans (one_le_logweight (ν=1 ∧ j+1=k))).add hsum
    apply he.congr' _ EventuallyEq.rfl
    exact hjet.mono (fun t ht => by simpa only [Pi.add_apply,Finset.sum_apply] using (ht j).symm)

def verticalEnergy (x : ℝ) (z : ℂ) := (x:ℂ)+I*z

theorem vertical_energy_deriv (x : ℝ) (z : ℂ) : HasDerivAt (verticalEnergy x) I z := by
  change HasDerivAt (fun y : ℂ => (x:ℂ)+I*y) I z
  simpa only [id_eq,mul_one] using (((hasDerivAt_id z).const_mul I).const_add (x:ℂ))

theorem vertical_energy_jet (x : ℝ) (j : ℕ) {z : ℂ} {f : ℂ→ℂ} (hf : AnalyticAt ℂ f (verticalEnergy x z)) :
    iteratedDeriv j (fun v => f (verticalEnergy x v)) z=I^j*iteratedDeriv j f (verticalEnergy x z) := by
  induction j generalizing z with
  | zero => simp
  | succ j ih =>
    have hd:=vertical_energy_deriv x z
    have H : iteratedDeriv j (fun v => f (verticalEnergy x v))=ᶠ[𝓝 z] (fun v => I^j*iteratedDeriv j f (verticalEnergy x v)) :=
      (hd.continuousAt.tendsto.eventually hf.eventually_analyticAt).mono (fun v hv => ih hv)
    have D:=((analytic_energy_derivative hf j).differentiableAt.hasDerivAt.comp z hd).const_mul (I^j)
    rw [iteratedDeriv_succ,H.deriv_eq,iteratedDeriv_succ,pow_succ]
    simpa only [Function.comp_def,mul_assoc,mul_comm I] using D.deriv

theorem vertical_left_limit (x : ℝ) :
    Tendsto (fun t : ℝ => verticalEnergy x (t:ℂ)) (𝓝[>] 0) (𝓝 (x:ℂ)) := by
  simpa only [verticalEnergy,add_zero] using tendsto_const_nhds (x:=(x:ℂ)) |>.add (vertical_enters_upper.mono_right nhdsWithin_le_nhds)

theorem vertical_positive (x : ℝ) {t : ℝ} (ht : 0<t) : verticalEnergy x (t:ℂ)∈openUpper := by
  change 0<((x:ℂ)+I*(t:ℂ)).im
  simpa using ht

theorem vertical_higher_energy {x : ℝ} (hx : 0<x) (hx₂ : x<2) {n : ℕ} (hn : 2≤n) (hp : Even n)
    (j : ℕ) (hj : j≤radialDerivativeOrder n) :
    ∃ L : ℂ,Tendsto (fun t : ℝ => iteratedDeriv j (tailEnergy .low .plus n) (verticalEnergy x (t:ℂ))) (𝓝[>] 0) (𝓝 L) := by
  let a:=x/2
  let b:=(x+2)/2
  have ha : 0<a:=by dsimp [a];linarith
  have hax : a<x:=by dsimp [a];linarith
  have hxb : x<b:=by dsimp [b];linarith
  have hb₂ : b<2:=by dsimp [b];linarith
  obtain ⟨Y,hY,_,_,hb⟩:=manuscript_isotropic_budget a b (hax.le.trans hxb.le) (Or.inl ⟨ha,hb₂⟩) (n+2) (by omega)
  obtain ⟨_,_,hS⟩:=hb false
  obtain ⟨S,hjets,_⟩:=hS (some false)
  have hin : ∀ᶠ t : ℝ in 𝓝[>] 0,verticalEnergy x (t:ℂ)∈Collar.inside a b Y:=by
    filter_upwards [Ioo_mem_nhdsGT hY] with t ht
    exact ⟨⟨by simpa [verticalEnergy] using And.intro hax.le hxb.le,by simpa [verticalEnergy] using And.intro ht.1.le ht.2.le⟩,vertical_positive x ht.1⟩
  have hW:=tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (vertical_left_limit x) (hin.mono (fun _ h => h.1))
  have hx₀ : (x:ℂ)∈Collar.strip a b Y:=⟨⟨by simpa using hax.le,by simpa using hxb.le⟩,by simpa using And.intro (le_refl (0:ℝ)) hY.le⟩
  obtain ⟨hC,hEq,_⟩:=hjets j (hj.trans (next_cutoff_budget n hn))
  refine ⟨S j (x:ℂ),((hC _ hx₀).tendsto.comp hW).congr' ?_⟩
  filter_upwards [hin] with t ht
  have he : Collar.tail (some false) (n+2) (fun N => Angular.signedIsotropicCoefficient N false)=ᶠ[𝓝 (verticalEnergy x (t:ℂ))] tailEnergy .low .plus n:=
    Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_im).mem_nhds ht.2)
      (fun w hw => parity_tail_exact false false (by omega) (by simp [Nat.even_iff.mp hp]) (Or.inl (show 0<w.im from hw).ne'))
  exact (hEq ht).trans (he.iteratedDeriv_eq j)

theorem lower_is_head {n : ℕ} (hn : 0<n) (w : ℂ) : lowerParticleBlock .low n w=finiteParticleHead .low .plus (n-1) w := by
  simp only [lowerParticleBlock,finiteParticleHead,show n-1+1=n by omega,Finset.sum_range_succ]
  have H : ¬particleNumber .low n<n:=by simp [particleNumber];omega
  rw [ite_eq_right H,add_zero]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : particleNumber .low i<n
  · simp [hi,show ¬n-1<particleNumber .low i by omega]
  · simp [hi,show n-1<particleNumber .low i by omega]

theorem dyadic_lower_jets {θ : ℝ} {n : ℕ} (hn : 8≤n) (hζ : IsPrimitiveRoot (unitAngle θ) n)
    (hx : 0<2*Real.cos θ) (hx₂ : 2*Real.cos θ<2) (j : ℕ) :
    ∃ l : ℂ,Tendsto (fun t : ℝ => iteratedDeriv j (lowerParticleBlock .low n) (verticalEnergy (2*Real.cos θ) (t:ℂ))) (𝓝[>] 0) (𝓝 l) := by
  let x:=2*Real.cos θ
  obtain ⟨G,R,hR,hG,hE⟩:=physical_finite_head_disk false false hx hx₂ (n-1) (by
    intro N hN
    by_cases h:N=0
    · subst N;simp [signedExceptions]
    · intro hc
      rcases (signed_exceptions_eq (Nat.pos_of_ne_zero h) false _).mp hc with ⟨q,hq,H⟩|⟨q,t,hq,ht,H⟩
      · exact (diagonal_no_endpoint (by omega) (by omega) hζ (Nat.pos_of_ne_zero h) hq).1 H
      · exact diagonal_lower_grid true (by omega) (by omega) hζ (Nat.pos_of_ne_zero h) (by simp)
          (by change N<n;omega) hq ht H)
  have hU : IsOpen (ball (x:ℂ) R∩openUpper):=isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  have ht:=vertical_left_limit x
  have H:=(analytic_energy_derivative (hG _ (mem_ball_self hR)) j).continuousAt.tendsto.comp ht
  refine ⟨_,H.congr' ?_⟩
  filter_upwards [ht.eventually (ball_mem_nhds _ hR),self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t hball hpos
  have he : G=ᶠ[𝓝 (verticalEnergy x (t:ℂ))] lowerParticleBlock .low n:=Filter.eventually_of_mem
    (hU.mem_nhds ⟨hball,vertical_positive x hpos⟩) (fun w hw => (hE hw).trans (lower_is_head (by omega) w).symm)
  exact he.iteratedDeriv_eq j

def physicalVerticalEnergy (E : ℂ) :=
  let s:=temperatureChart .low E
  isoReduced .low s / (1-(s^4)⁻¹)^(1/4:ℂ)

theorem physical_vertical_germ {E : ℂ} (hE : E∈slitEnergySet) :
    physicalVerticalEnergy=ᶠ[𝓝 E] fullEnergy .low .plus := by
  filter_upwards [slitEnergySet_open.mem_nhds hE] with w hw
  let s:=temperatureChart .low w
  obtain ⟨_,hs,he,hn⟩:=physical_temperature_chart hw .low
  have hpre : (1-(s^4)⁻¹)^(1/4:ℂ)≠0:=Complex.cpow_ne_zero_iff.mpr (Or.inl (sub_ne_zero.mpr (by
    intro h
    have h₀:=congrArg norm h
    rw [norm_one,norm_inv,norm_pow] at h₀
    have H:=inv_lt_one_of_one_lt₀ (one_lt_pow₀ (show 1<‖s‖ from hs) (by decide : 4≠0))
    linarith)))
  change isoReduced .low s/((1-(s^4)⁻¹)^(1/4:ℂ))=fullEnergy .low .plus w
  have h₁ : isoReduced .low s=prefactor .low s*fullEnergy .low .plus (energy s):=
    (physical_scalar_local .low hs hn).self_of_nhds
  have h₂ : prefactor .low s=(1-(s^4)⁻¹)^(1/4:ℂ):=by simp only [prefactor,inv_pow,one_div]
  apply (div_eq_iff hpre).mpr
  exact h₁.trans ((congrArg₂ (·*·) h₂ (congrArg (fullEnergy .low .plus) he)).trans (mul_comm _ _))

theorem diagonal_vertical_limit {n : ℕ} {θ : ℝ} (hn : 8≤n) (he : Even n)
    (hζ : IsPrimitiveRoot (unitAngle θ) n) (hθ : θ∈Ioo 0 (Real.pi/2)) :
    let x:=2*Real.cos θ
    let k:=radialDerivativeOrder n
    ∃ A : ℂ,A≠0 ∧ Tendsto (fun t : ℝ => (Real.sqrt t:ℂ)*iteratedDeriv k physicalVerticalEnergy (verticalEnergy x (t:ℂ))) (𝓝[>] 0) (𝓝 A) := by
  intro x k
  have ha : θ∈Ioo 0 Real.pi:=⟨hθ.1,by linarith [hθ.2,Real.pi_pos]⟩
  have hx : 0<x:=by dsimp [x];exact mul_pos (by norm_num) (Real.cos_pos_of_mem_Ioo ⟨by linarith [ha.1,Real.pi_pos],hθ.2⟩)
  have hx₂ : x<2:=by dsimp [x];linarith [(strict_cos_bounds ha.1 ha.2).2]
  let m:=n-1
  have hm : 0<m:=by dsimp [m];omega
  have hN : n=m+1:=by dsimp [m];omega
  have hfirst : firstNumber false n=n:=even_lcm_two he
  have hC (q) : isCollision .plus x (m+1) q ↔ q=θ ∨ q= -θ:=by
    rw [←hN,←hfirst]
    have H:=reduced_diagonal_centers false (by omega) (by omega) hζ ha (by dsimp [x] at hx;linarith) q
    simpa only [hfirst] using H
  let X:=x*(1-(Real.cos θ)^2)
  let L:=2*energyChartAmplitude n (Real.pi/6) X
  have hX : X≠0:=diagonal_curvature_nonzero hx.ne' ha
  have hL : L≠0:=mul_ne_zero (by norm_num) (chart_amplitude_ne_zero (by omega) (by rw [Real.sin_pi_div_six];norm_num) hX)
  have H₁:=(vertical_particle_center_sum hm .plus hx hx₂
    (fun q hq => (diagonal_no_endpoint (by omega) (by omega) hζ (Nat.succ_pos m) hq).1)).1
  dsimp only at H₁
  rw [two_complex_constants hx hx₂ ha.1 rfl hC,←hN] at H₁
  have hν:=even_radial_exponent (by omega) he
  rw [hν] at H₁
  have hscaled:=radial_scaled_limit (by norm_num : 0<(1/2:ℝ)) (A:=L) H₁
  let F:=particleCoefficient .plus n
  have hfirstlim : Tendsto (fun t : ℝ => (t^(1/2:ℝ):ℝ)*iteratedDeriv k F (verticalEnergy x (t:ℂ))) (𝓝[>] 0) (𝓝 (L/(I^k))) := by
    apply (hscaled.div_const (I^k)).congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht
    have hA:=physical_particle_slit_analytic (by omega : 0<n) .plus _ (Or.inl (show 0<(verticalEnergy x (t:ℂ)).im from vertical_positive x ht).ne')
    change ((t^(1/2:ℝ):ℝ):ℂ)*iteratedDeriv k (fun z => F (verticalEnergy x z)) (t:ℂ)/I^k=_
    rw [vertical_energy_jet x k hA];dsimp only [F];field_simp [I_ne_zero]
  obtain ⟨l,hl⟩:=dyadic_lower_jets hn hζ hx hx₂ k
  obtain ⟨u,hu⟩:=vertical_higher_energy hx hx₂ (by omega) he k le_rfl
  have hh : Tendsto (fun t : ℝ => ((t^(1/2:ℝ):ℝ):ℂ)) (𝓝[>] 0) (𝓝 0):=by
    simpa only [ofReal_zero,Function.comp_def] using continuous_ofReal.continuousAt.tendsto.comp (positive_power_tends_zero (by norm_num : 0<(1/2:ℝ)))
  have ht:=((hh.mul hl).add hfirstlim).add (hh.mul hu)
  simp only [zero_mul,zero_add,add_zero] at ht
  refine ⟨_,div_ne_zero hL (pow_ne_zero _ I_ne_zero),ht.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht
  let w:=verticalEnergy x (t:ℂ)
  have hw : w∈slitEnergySet:=Or.inl (show 0<w.im from vertical_positive x ht).ne'
  have H : fullEnergy .low .plus=ᶠ[𝓝 w] (lowerParticleBlock .low n+F+tailEnergy .low .plus n):=
    Filter.eventually_of_mem (slitEnergySet_open.mem_nhds hw) (fun z hz =>
      all_parity_three_blocks false (by omega) (by simp [Nat.even_iff.mp he]) hz)
  have hlow : AnalyticAt ℂ (lowerParticleBlock .low n) w:=by
    have H' : lowerParticleBlock .low n=finiteParticleHead .low .plus (n-1):=funext (lower_is_head (by omega))
    rw [H'];exact physical_head_analytic .low .plus _ _ hw
  have hF:=physical_particle_slit_analytic (by omega : 0<n) .plus _ hw
  have hT:=tailEnergy_analytic .low .plus n _ hw
  rw [(physical_vertical_germ hw).iteratedDeriv_eq k,H.iteratedDeriv_eq k,
    iteratedDeriv_add (hlow.add hF).contDiffAt hT.contDiffAt,iteratedDeriv_add hlow.contDiffAt hF.contDiffAt,
    Real.sqrt_eq_rpow]
  ring

theorem manuscript_dyadic_vertical {m : ℕ} (hm : 3≤m) {θ : ℝ}
    (hζ : IsPrimitiveRoot (unitAngle θ) (2^m)) (hθ : θ∈Ioo 0 (Real.pi/2)) :
    ∃ A : ℂ,A≠0 ∧ Tendsto (fun t : ℝ => (Real.sqrt t:ℂ)*iteratedDeriv (2^(2*m-1)-1) physicalVerticalEnergy
      ((2*Real.cos θ:ℝ)+I*(t:ℂ))) (𝓝[>] 0) (𝓝 A) := by
  have hn : 8≤2^m:=by have H:=Nat.pow_le_pow_right (by decide : 0<2) hm;norm_num at H;omega
  have he : Even (2^m):=(by decide : Even 2).pow_of_ne_zero (by omega)
  have hk : radialDerivativeOrder (2^m)=2^(2*m-1)-1:=by
    rw [radialDerivativeOrder,←pow_mul,show m*2=(2*m-1)+1 by omega,pow_succ]
    omega
  simpa only [hk,verticalEnergy] using diagonal_vertical_limit hn he hζ hθ

end
end LinIsing.UISDC.Radial.Diagonal
