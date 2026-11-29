import IsingCommon.UISDCEqualProofDiagonalFull
import IsingCommon.UISDCEqualProofScalarBoundary
import IsingCommon.UISDCEqualProofZetaDerivative

/-! UISDC 2013–2081. All primitive diagonal points, including the
lower semicircle and the physical high-temperature reciprocal.
A real C^k germ on the physical side restricts to a C^k radial germ. -/
namespace LinIsing.UISDC.Radial.Diagonal
noncomputable section
open Set Filter Complex Metric Asymptotics ISO EqualRatio Arithmetic Chart Targets
open IsingManuscript.UISDC
open scoped Topology ContDiff ComplexConjugate
set_option maxHeartbeats 1200000

def exteriorParticlePath (n : ℕ) (ζ : ℂ) (t : ℝ) := isoCoefficient n (outward ζ (t:ℂ))
def exteriorFullPath (b : Bool) (ζ : ℂ) (t : ℝ) := exteriorPhysical b (outward ζ (t:ℂ))
def scalarRoot (high : Bool) (ζ : ℂ) := if high then ζ⁻¹ else ζ

def blockedRealGerm (high : Bool) (s : ℂ) (k : ℕ) :=
  ¬∃ F : ℂ→ℂ,ContDiffAt ℝ k F s ∧ F=ᶠ[𝓝[scalarDomain (physicalPhaseLong high)] s] isoReduced (physicalPhaseLong high)

theorem primitive_upper_polar {d : ℕ} {ζ : ℂ} (hd : 5≤d) (hr : IsPrimitiveRoot ζ d) :
    ∃ θ∈Ioo 0 Real.pi,∃ b : Bool,ζ=scalarReflect b (unitAngle θ) ∧ IsPrimitiveRoot (unitAngle θ) d := by
  have hN := Complex.norm_eq_one_of_pow_eq_one hr.pow_eq_one (by omega)
  have hu : offUnitAxes ζ:=⟨hN,fun h => by have H:=Nat.le_of_dvd (by decide : 0<4) ((hr.pow_eq_one_iff_dvd 4).mp h);omega⟩
  have hi:=off_axes_im hu
  have hn : ζ.arg≠0:=fun h => hi (arg_eq_zero_iff.mp h).2
  have hp : ζ.arg<Real.pi:=arg_lt_pi_iff.mpr (Or.inr hi)
  have he : unitAngle ζ.arg=ζ:=by simpa only [unitAngle,hN,ofReal_one,one_mul] using norm_mul_exp_arg_mul_I ζ
  rcases lt_or_gt_of_ne hn with h|h
  · have hθ : unitAngle (-ζ.arg)=conj ζ:=by rw [←unit_angle_conj,he]
    refine ⟨-ζ.arg,⟨neg_pos.mpr h,by linarith [neg_pi_lt_arg ζ]⟩,true,?_,?_⟩
    · simp [scalarReflect,hθ]
    · rw [hθ,←inv_eq_conj hN];exact hr.inv
  · exact ⟨ζ.arg,⟨h,hp⟩,false,he.symm,by rwa [he]⟩

theorem root_outward_germs (high : Bool) (θ : ℝ) (t : ℝ) (ht : 0<t) :
    let ζ:=unitAngle θ
    let u:=outward ζ (t:ℂ)
    let s:=scalarRoot high u
    s∈scalarDomain (physicalPhaseLong high) ∧ s≠0 ∧ exteriorPhysical high u=isoReduced (physicalPhaseLong high) s := by
  intro ζ u s
  have hext : 1<‖u‖:=by have H:=diagonal_outward_norm θ ht;change 1<‖outward (unitAngle θ) (t:ℂ)‖;linarith
  have h₀ : u≠0:=norm_pos_iff.mp (zero_lt_one.trans hext)
  have he:=exterior_normalization high h₀
  cases high
  · exact ⟨hext,h₀,he⟩
  · refine ⟨?_,inv_ne_zero h₀,he⟩
    change ‖u⁻¹‖<1;rw [norm_inv];exact (inv_lt_one₀ (zero_lt_one.trans hext)).mpr hext

theorem exterior_reflected_paths (high b : Bool) (θ : ℝ) (n : ℕ) (t : ℝ) (ht : 0<t) :
    exteriorFullPath high (scalarReflect b (unitAngle θ)) t=scalarReflect b (exteriorFullPath high (unitAngle θ) t) ∧
    exteriorParticlePath n (scalarReflect b (unitAngle θ)) t=scalarReflect b (exteriorParticlePath n (unitAngle θ) t) := by
  cases b
  · exact ⟨rfl,rfl⟩
  let u:=outward (unitAngle θ) (t:ℂ)
  have hext : 1<‖u‖:=by have h:=diagonal_outward_norm θ ht;change 1<‖outward (unitAngle θ) (t:ℂ)‖;linarith
  have hu:=norm_pos_iff.mp (zero_lt_one.trans hext)
  have hr : outward (conj (unitAngle θ)) (t:ℂ)=conj u:=by simp [outward,u]
  have hs : scalarRoot high (conj u)=conj (scalarRoot high u):=by cases high <;> simp [scalarRoot]
  obtain ⟨hdom,h₀,hf⟩:=root_outward_germs high θ t ht
  have hh:=exterior_normalization high ((map_ne_zero _).mpr hu:conj u≠0)
  have hH : exteriorPhysical high (conj u)=isoReduced (physicalPhaseLong high) (scalarRoot high (conj u)):=by cases high <;> exact hh
  have hE : energy (conj u)=conj (energy u):=by simp [energy]
  have hm:=energy_mem_slit hu hext.ne'
  have hp:=physical_particle_conj .plus n hm
  constructor
  · change exteriorPhysical high (outward (conj (unitAngle θ)) (t:ℂ))=conj (exteriorPhysical high u)
    rw [hr,hH,hs,scalar_observable_conj _ hdom h₀,hf]
  · change isoCoefficient n (outward (conj (unitAngle θ)) (t:ℂ))=conj (isoCoefficient n u)
    rw [hr]
    change Angular.signedIsotropicCoefficient n false (energy (conj u))=conj (Angular.signedIsotropicCoefficient n false (energy u))
    rw [hE,signed_common_coefficient (slit_conj hm),signed_common_coefficient hm]
    exact hp

theorem reflected_real_derivative (b : Bool) (f : ℝ→ℂ) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (scalarReflect b ∘ f) x=scalarReflect b (iteratedDeriv k f x) := by
  cases b
  · rfl
  · change iteratedDeriv k (conjCLE ∘ f) x=conj (iteratedDeriv k f x)
    rw [iteratedDeriv_eq_iteratedFDeriv,conjCLE.iteratedFDeriv_comp_left,iteratedDeriv_eq_iteratedFDeriv]
    rfl

theorem scaled_reflected_path {f F : ℝ→ℂ} (b : Bool) {k : ℕ} {ν : ℝ} {A : ℂ}
    (he : ∀ t : ℝ,0<t→F t=scalarReflect b (f t))
    (hL : Tendsto (fun t : ℝ => (t^ν:ℝ)*iteratedDeriv k f t) (𝓝[>] 0) (𝓝 A)) :
    Tendsto (fun t : ℝ => (t^ν:ℝ)*iteratedDeriv k F t) (𝓝[>] 0) (𝓝 (scalarReflect b A)) := by
  apply ((scalar_reflect_smooth b).continuous.continuousAt.tendsto.comp hL).congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht
  have hm : F=ᶠ[𝓝 t] scalarReflect b ∘ f:=Filter.eventually_of_mem (Ioi_mem_nhds ht) he
  rw [hm.iteratedDeriv_eq k,reflected_real_derivative]
  cases b <;> simp [scalarReflect]

theorem upper_particle_real_limit {d : ℕ} {θ : ℝ} (high : Bool) (hd : 5≤d) (hd6 : d≠6)
    (hζ : IsPrimitiveRoot (unitAngle θ) d) (hθ : θ∈Ioo 0 Real.pi) :
    let n:=firstNumber high d
    let k:=radialDerivativeOrder n
    let ν:=(k:ℝ)+1-Negative.alpha n
    let A:=diagonalAmplitude n (2*Real.cos θ) θ
    Tendsto (fun t : ℝ => (t^ν:ℝ)*iteratedDeriv k (exteriorParticlePath n (unitAngle θ)) t) (𝓝[>] 0) (𝓝 A) := by
  intro n k ν A
  let F:=fun z => particleCoefficient .plus n (energyOnRadius (2*Real.cos θ) (unitAngle θ) z)
  have hn : 0<n:=by have H:=first_number_ge high hd;dsimp [n];omega
  have H:=radial_scaled_limit (critical_exponent_positive hn) (physical_diagonal_particle high hd hd6 hζ hθ).2.1
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht
  have ht' {v : ℝ} (hv : 0<v) : exteriorParticlePath n (unitAngle θ) v=F (v:ℂ) := by
    let u:=outward (unitAngle θ) (v:ℂ)
    have hn' : 1<‖u‖:=by change 1<‖outward (unitAngle θ) (v:ℂ)‖;rw [diagonal_outward_norm θ hv];linarith
    have h₀ : 1+(v:ℂ)≠0:=by exact_mod_cast (show 1+v≠0 by linarith)
    change isoCoefficient n u=_
    exact (exterior_particle_germ hn hn').2.self_of_nhds.trans (congrArg (particleCoefficient .plus n) (true_diagonal_energy θ h₀).symm)
  have hp : exteriorParticlePath n (unitAngle θ)=ᶠ[𝓝 t] (fun y : ℝ => F (y:ℂ)):=Filter.eventually_of_mem (Ioi_mem_nhds ht) (fun _ hv => ht' hv)
  have h₀ : 1+(t:ℂ)≠0:=by exact_mod_cast (show 1+t≠0 by have h : 0<t:=ht;linarith)
  have hρ : 1<‖outward (unitAngle θ) (t:ℂ)‖:=by rw [diagonal_outward_norm θ ht];have h : 0<t:=ht;linarith
  have hm : energyOnRadius (2*Real.cos θ) (unitAngle θ) (t:ℂ)∈slitEnergySet:=by
    rw [true_diagonal_energy θ h₀]
    exact energy_mem_slit (norm_pos_iff.mp (zero_lt_one.trans hρ)) hρ.ne'
  have hW : AnalyticAt ℂ (energyOnRadius (2*Real.cos θ) (unitAngle θ)) (t:ℂ):=by
    unfold energyOnRadius radialDisplacement;fun_prop (disch := exact_mod_cast (show 1+t≠0 by have hi : 0<t:=ht;linarith))
  have hA : AnalyticAt ℂ F (t:ℂ):=(physical_particle_slit_analytic hn .plus _ hm).comp hW
  rw [hp.iteratedDeriv_eq k,cast_complex_jets F hA k]

theorem all_primitive_scaled_jets {d : ℕ} {ζ : ℂ} (high : Bool) (hd : 5≤d) (hd6 : d≠6)
    (ho : high=true→Odd d) (hζ : IsPrimitiveRoot ζ d) :
    let n:=firstNumber high d
    let k:=radialDerivativeOrder n
    let ν:ℝ:=if high then 1 else 1/2
    ∃ A B : ℂ,A≠0 ∧ B≠0 ∧
      Tendsto (fun t : ℝ => (t^ν:ℝ)*iteratedDeriv k (exteriorParticlePath n ζ) t) (𝓝[>] 0) (𝓝 A) ∧
      Tendsto (fun t : ℝ => (t^ν:ℝ)*iteratedDeriv k (exteriorFullPath high ζ) t) (𝓝[>] 0) (𝓝 B) := by
  intro n k ν
  obtain ⟨θ,hθ,b,rfl,hpr⟩:=primitive_upper_polar hd hζ
  have hn : 0<n:=by have H:=first_number_ge high hd;dsimp [n];omega
  have he : (k:ℝ)+1-Negative.alpha n=ν:=by
    cases h:high
    · have hh : Even n:=even_iff_two_dvd.mpr (by dsimp [n,firstNumber];rw [h];exact Nat.dvd_lcm_right _ _)
      simpa only [k,ν,h,Bool.false_eq_true,ite_false] using even_radial_exponent hn hh
    · have hh : Odd n:=by dsimp [n,firstNumber];rw [h];exact ho h
      simp only [ν,h,ite_true,k];rw [(odd_critical_order hh).1];ring
  have H₁:=physical_diagonal_particle high hd hd6 hpr hθ
  have H₂:=physical_diagonal_full high hd hd6 ho hpr hθ
  have hL:=radial_scaled_limit (critical_exponent_positive hn) H₂.2.1
  have hf:=scaled_reflected_path b (fun t ht => (exterior_reflected_paths high b θ n t ht).1) hL
  have h₁:=scaled_reflected_path b (fun t ht => (exterior_reflected_paths high b θ n t ht).2)
    (upper_particle_real_limit high hd hd6 hpr hθ)
  have nonzero {z : ℂ} (hz : z≠0) : scalarReflect b z≠0:=by cases b;exact hz;exact (map_ne_zero (starRingEnd ℂ)).mpr hz
  exact ⟨_,_,nonzero H₁.1,nonzero H₂.1,by simpa only [←he] using h₁,by simpa only [←he] using hf⟩

end
end LinIsing.UISDC.Radial.Diagonal
