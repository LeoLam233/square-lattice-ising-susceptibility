import IsingCommon.UISDCEqualProofSharpManuscript
import IsingCommon.UISDCEqualProofPhysicalSeed

/-! UISDC 1857–1871 and 1889–1909. Return to the actual exterior
complex variable zeta for every particle derivative, including the
factor zeta_*^(-k) in the printed four-center first coefficient. -/
namespace LinIsing.UISDC.Radial.Chart
noncomputable section
open Set Filter Complex Metric Asymptotics ISO EqualRatio
open IsingManuscript.UISDC
open scoped Topology BigOperators
set_option maxHeartbeats 700000

theorem outward_derivative (ζ z : ℂ) : HasDerivAt (outward ζ) ζ z := by
  change HasDerivAt (fun y : ℂ => (1+y)*ζ) ζ z
  convert! ((hasDerivAt_const z (1:ℂ)).add (hasDerivAt_id z)).mul (hasDerivAt_const z ζ) using 1
  simp

theorem outward_composed_jet (ζ : ℂ) (j : ℕ) {z : ℂ} {f : ℂ→ℂ}
    (hf : AnalyticAt ℂ f (outward ζ z)) :
    iteratedDeriv j (fun v => f (outward ζ v)) z=ζ^j*iteratedDeriv j f (outward ζ z) := by
  induction j generalizing z with
  | zero => simp
  | succ j ih =>
    have hd:=outward_derivative ζ z
    have H : iteratedDeriv j (fun v => f (outward ζ v))=ᶠ[𝓝 z] (fun v => ζ^j*iteratedDeriv j f (outward ζ v)) :=
      (hd.continuousAt.tendsto.eventually hf.eventually_analyticAt).mono (fun v hv => ih hv)
    have D:=((analytic_energy_derivative hf j).differentiableAt.hasDerivAt.comp z hd).const_mul (ζ^j)
    rw [iteratedDeriv_succ,H.deriv_eq,iteratedDeriv_succ,pow_succ]
    simpa only [Function.comp_def,mul_assoc,mul_comm ζ] using D.deriv

theorem exterior_particle_germ {n : ℕ} (hn : 0<n) {u : ℂ} (hu : 1<‖u‖) :
    AnalyticAt ℂ (Targets.isoCoefficient n) u ∧ Targets.isoCoefficient n=ᶠ[𝓝 u]
      (fun w => particleCoefficient .plus n (energy w)) := by
  have h₀ : u≠0:=norm_pos_iff.mp (zero_lt_one.trans hu)
  have he : AnalyticAt ℂ energy u:=analyticAt_id.add (analyticAt_id.inv h₀)
  have A:=(physical_particle_slit_analytic hn .plus _ (energy_mem_slit h₀ hu.ne')).comp he
  have H : Targets.isoCoefficient n=ᶠ[𝓝 u] (fun w => particleCoefficient .plus n (energy w)) := by
    filter_upwards [continuous_norm.continuousAt (Ioi_mem_nhds hu)] with w hw
    have hw' : 1<‖w‖:=hw
    exact signed_common_coefficient (energy_mem_slit (norm_pos_iff.mp (zero_lt_one.trans hw')) hw'.ne') n false
  exact ⟨A.congr H.symm,H⟩

theorem prime_zeta_first {D : PrimeFamily} (hD : Admissible D) :
    let n:=particle D
    let k:=radialDerivativeOrder n
    let ν:=(k:ℝ)+1-Negative.alpha n
    let ζ:=zeta D
    ((fun t : ℝ => iteratedDeriv k (Targets.isoCoefficient n) (outward ζ (t:ℂ))-
      4*firstChartAmplitude D/(t^ν:ℝ))=O[𝓝[>] 0] (fun t => if ν=1 then 1+|Real.log t| else (1:ℝ))) ∧
    ∀ j<k,(fun t : ℝ => iteratedDeriv j (Targets.isoCoefficient n) (outward ζ (t:ℂ)))=O[𝓝[>] 0]
      (fun t => if ν=1 ∧ j+1=k then 1+|Real.log t| else (1:ℝ)) := by
  intro n k ν ζ
  let f:=fun z : ℂ => particleCoefficient .plus n (energyOnRadius (E D) ζ z)
  have hn : 0<n:=(by have h:=selected_particle_ge hD;dsimp [n];omega)
  have hζ : ζ≠0:=exp_ne_zero _
  have hj (t : ℝ) (ht : 0<t) (j : ℕ) :
      iteratedDeriv j f (t:ℂ)=ζ^j*iteratedDeriv j (Targets.isoCoefficient n) (outward ζ (t:ℂ)) := by
    have hρ : 1<‖outward ζ (t:ℂ)‖:=by rw [positive_outward_norm D ht];linarith
    obtain ⟨A,H⟩:=exterior_particle_germ hn hρ
    have he:=(outward_derivative ζ (t:ℂ)).continuousAt.tendsto.eventually H
    have ht₁ : 1+(t:ℂ)≠0:=by exact_mod_cast (show (1+t:ℝ)≠0 by linarith)
    have hu : ∀ᶠ z : ℂ in 𝓝 (t:ℂ),1+z≠0:=(continuous_const.add continuous_id).continuousAt.eventually_ne ht₁
    have hm : f=ᶠ[𝓝 (t:ℂ)] (fun z => Targets.isoCoefficient n (outward ζ z)) := by
      filter_upwards [he,hu] with z hE hz
      exact (congrArg (particleCoefficient .plus n) (selected_temperature_energy hD hz)).trans hE.symm
    rw [hm.iteratedDeriv_eq j,outward_composed_jet ζ j A]
  have H:=physical_prime_particle hD
  constructor
  · apply (H.1.const_mul_left (ζ^k)⁻¹).congr' _ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht
    change (ζ^k)⁻¹*(iteratedDeriv k f (t:ℂ)-4*energyChartAmplitude n (theta D) (Radial.H D)/(t^ν:ℝ))=_
    have ha : (ζ^k)⁻¹*energyChartAmplitude n (theta D) (Radial.H D)=firstChartAmplitude D:=energy_amplitude_phase D
    rw [hj t ht k,←ha,mul_sub,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hζ),one_mul]
    ring
  · intro j hlt
    apply ((H.2 j hlt).const_mul_left (ζ^j)⁻¹).congr' _ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht
    change (ζ^j)⁻¹*iteratedDeriv j f (t:ℂ)=_
    rw [hj t ht j,inv_mul_cancel_left₀ (pow_ne_zero _ hζ)]

end
end LinIsing.UISDC.Radial.Chart
