import IsingCommon.UISDCEqualProofZetaDerivative

/-! UISDC 1857–1871. The odd first finite particle has a genuinely
logarithmically divergent (k-1)-st derivative in the printed zeta
coordinate, with nonzero coefficient 4 zeta_* L_* and finite part.
Every smaller particle of the chosen parity has bounded true zeta jets. -/
namespace LinIsing.UISDC.Radial.Chart
noncomputable section
open Set Filter Complex Metric Asymptotics ISO EqualRatio Arithmetic RealRadialCalculus
open IsingManuscript.UISDC
open scoped Topology BigOperators ContDiff
set_option maxHeartbeats 1200000

theorem exterior_ray_particle_jets {D : PrimeFamily} {N : ℕ} (hN : 0<N) {t : ℝ} (ht : 0<t) (j : ℕ) :
    let F:=fun s : ℝ => Targets.isoCoefficient N (outward (zeta D) (s:ℂ))
    ContDiffAt ℝ ∞ F t ∧ iteratedDeriv j F t=(zeta D)^j*iteratedDeriv j (Targets.isoCoefficient N) (outward (zeta D) (t:ℂ)) := by
  intro F
  let ζ:=zeta D
  have hnorm : 1<‖outward ζ (t:ℂ)‖:=by rw [positive_outward_norm D ht];linarith
  obtain ⟨hf,_⟩:=exterior_particle_germ hN hnorm
  have hO : AnalyticAt ℂ (outward ζ) (t:ℂ):=(analyticAt_const.add analyticAt_id).mul analyticAt_const
  let G:=fun z : ℂ => Targets.isoCoefficient N (outward ζ z)
  have hG : AnalyticAt ℂ G (t:ℂ):=hf.comp hO
  refine ⟨((hG.contDiffAt (n:=∞)).restrict_scalars ℝ).comp t Complex.ofRealCLM.contDiff.contDiffAt,?_⟩
  exact (cast_complex_jets G hG j).trans (outward_composed_jet ζ j hf)

theorem smaller_zeta_bounded {D : PrimeFamily} (hD : Admissible D) {N : ℕ} (hN : 0<N)
    (hlt : N<particle D) (hp : N%2=particle D%2) (j : ℕ) :
    (fun t : ℝ => iteratedDeriv j (Targets.isoCoefficient N) (outward (zeta D) (t:ℂ)))=O[𝓝[>] 0] (fun _ => (1:ℝ)) := by
  let ζ:=zeta D
  let W:=energyOnRadius (E D) ζ
  let f:=fun z => particleCoefficient .plus N (W z)
  have h:=smaller_particle_radial hD hN hlt hp j
  apply (h.const_mul_left (ζ^j)⁻¹).congr' _ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t hpos
  have hρ : 1<‖outward ζ (t:ℂ)‖:=by rw [positive_outward_norm D hpos];have hh : 0<t:=hpos;linarith
  obtain ⟨A,H⟩:=exterior_particle_germ hN hρ
  have he:=(outward_derivative ζ (t:ℂ)).continuousAt.tendsto.eventually H
  have ht₁ : 1+(t:ℂ)≠0:=by exact_mod_cast (show (1+t:ℝ)≠0 by have ht':0<t:=hpos;linarith)
  have hu : ∀ᶠ z : ℂ in 𝓝 (t:ℂ),1+z≠0:=(continuous_const.add continuous_id).continuousAt.eventually_ne ht₁
  have hm : f=ᶠ[𝓝 (t:ℂ)] (fun z => Targets.isoCoefficient N (outward ζ z)):=by
    filter_upwards [he,hu] with z hE hz
    exact (congrArg (particleCoefficient .plus N) (selected_temperature_energy hD hz)).trans hE.symm
  change (ζ^j)⁻¹*iteratedDeriv j f (t:ℂ)=_
  rw [hm.iteratedDeriv_eq j,outward_composed_jet ζ j A,inv_mul_cancel_left₀ (pow_ne_zero j (show ζ≠0 from exp_ne_zero _))]

theorem odd_first_zeta_logarithm {D : PrimeFamily} (hD : Admissible D) (hh : D.high=true) :
    let n:=particle D
    let k:=radialDerivativeOrder n
    let ζ:=zeta D
    let L:=firstChartAmplitude D
    4*ζ*L≠0 ∧ ∃ B : ℂ,Tendsto
      (fun t : ℝ => iteratedDeriv (k-1) (Targets.isoCoefficient n) (outward ζ (t:ℂ))-4*ζ*L*(Real.log t:ℂ))
      (𝓝[>] 0) (𝓝 B) := by
  intro n k ζ L
  let F:=fun t : ℝ => Targets.isoCoefficient n (outward ζ (t:ℂ))
  let A:=ζ^k*(4*L)
  have hζ : ζ≠0:=exp_ne_zero _
  have hn : 2≤n:=selected_particle_ge hD
  have hk : 1≤k:=by
    have hsq : 4≤n^2:=by nlinarith only [hn]
    dsimp [k,radialDerivativeOrder];omega
  have hν : (k:ℝ)+1-Negative.alpha n=1:=by
    rw [(odd_critical_order (Nat.odd_iff.mpr ((selected_parity hD).mpr hh))).1];ring
  have hFull:= (prime_zeta_first hD).1
  change (fun t : ℝ => iteratedDeriv k (Targets.isoCoefficient n) (outward ζ (t:ℂ))-4*L/(t^((k:ℝ)+1-Negative.alpha n):ℝ))=O[𝓝[>] 0] (fun t => if (k:ℝ)+1-Negative.alpha n=1 then 1+|Real.log t| else 1) at hFull
  have hrem : radialRemainder (fun t => iteratedDeriv k F t-A/(t:ℂ)) (fun t => 1+|Real.log t|):=by
    simp only [hν,Real.rpow_one,ite_true] at hFull
    apply (hFull.const_mul_left (ζ^k)).congr' _ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht
    change ζ^k*(iteratedDeriv k (Targets.isoCoefficient n) (outward ζ (t:ℂ))-4*L/(t:ℂ))=_
    rw [show iteratedDeriv k F t=_ from (exterior_ray_particle_jets (D:=D) (by omega : 0<n) ht k).2]
    dsimp only [A];ring
  obtain ⟨b,_,hfin,_⟩:=log_sharp_taylor_expansion hk
    (fun t ht => (exterior_ray_particle_jets (D:=D) (by omega : 0<n) ht k).1) hrem
  have hcoef : (ζ^(k-1))⁻¹*A=4*ζ*L:=by
    dsimp only [A]
    nth_rw 2 [show k=(k-1)+1 by omega]
    rw [pow_succ]
    field_simp [pow_ne_zero _ hζ]
  have hlim := (hfin.add_const (A*(_root_.harmonic (k-1):ℂ))).const_mul (ζ^(k-1))⁻¹
  refine ⟨mul_ne_zero (mul_ne_zero (by norm_num) hζ) (selected_amplitudes_ne_zero hD).1,_,hlim.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht
  change (ζ^(k-1))⁻¹*((iteratedDeriv (k-1) F t-A*(_+_))+A*_)=_
  rw [show iteratedDeriv (k-1) F t=_ from (exterior_ray_particle_jets (D:=D) (by omega : 0<n) ht (k-1)).2,←hcoef]
  field_simp [pow_ne_zero _ hζ]
  ring

end
end LinIsing.UISDC.Radial.Chart
