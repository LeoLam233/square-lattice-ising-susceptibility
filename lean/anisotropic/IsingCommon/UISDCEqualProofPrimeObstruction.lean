import IsingCommon.UISDCEqualProofRadialObstruction
import IsingCommon.UISDCPhysicalPathContinuation

/-! UISDC 1857–1871, 1969–1994. Genuine normalized scalar points and
the accumulating side component in the disk and exterior. -/
namespace LinIsing.UISDC.Radial.Chart
noncomputable section
open Set Filter Complex Metric ISO EqualRatio Targets
open IsingManuscript.UISDC
open scoped Topology ContDiff
set_option maxHeartbeats 1000000

def scalarDomain (p : LinIsing.UISDC.Phase) := complexDomain (shortPhase p)

theorem scalar_frontier (p : LinIsing.UISDC.Phase) :
    frontier (scalarDomain p)={s : ℂ | ‖s‖=1} := by
  have hd : scalarDomain .high=ball (0:ℂ) 1:=by ext;simp [scalarDomain,shortPhase,complexDomain]
  have hl : scalarDomain .low=(closedBall (0:ℂ) 1)ᶜ:=by ext;simp [scalarDomain,shortPhase,complexDomain]
  cases p
  · rw [hd,frontier_ball _ one_ne_zero];ext;simp
  · rw [hl,frontier_compl,frontier_closedBall _ one_ne_zero];ext;simp

theorem scalar_inward_component (p : LinIsing.UISDC.Phase) : Components.sameInteriorComponent (scalarDomain p) := by
  cases p
  · apply Components.inward_component (equal_scalar_open .high) (fun v : ℝ × ℂ => (1-v.1) • v.2) (by fun_prop)
      (by intro z;simp)
    intro t ht s hs
    have h : ‖s‖≤1:=closure_minimal (s:={y : ℂ | ‖y‖<1}) (t:={y : ℂ | ‖y‖≤1}) (fun y hh => show ‖y‖≤1 from (show ‖y‖<1 from hh).le)
      (isClosed_le continuous_norm continuous_const) hs
    change ‖(1-t) • s‖<1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr ht.2)]
    calc (1-t)*‖s‖≤(1-t)*1:=mul_le_mul_of_nonneg_left h (sub_pos.mpr ht.2).le
         _<1:=by linarith [ht.1]
  · apply Components.inward_component (equal_scalar_open .low) (fun v : ℝ × ℂ => (1+v.1) • v.2) (by fun_prop)
      (by intro z;simp)
    intro t ht s hs
    have h : 1≤‖s‖:=closure_minimal (s:={y : ℂ | 1<‖y‖}) (t:={y : ℂ | 1≤‖y‖}) (fun y hh => show 1≤‖y‖ from (show 1<‖y‖ from hh).le)
      (isClosed_le continuous_const continuous_norm) hs
    change 1<‖(1+t) • s‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith [ht.1] : 0<1+t)]
    calc 1<(1+t)*1:=by linarith [ht.1]
         _≤(1+t)*‖s‖:=mul_le_mul_of_nonneg_left h (by linarith [ht.1])

def physicalPhaseLong (high : Bool) : LinIsing.UISDC.Phase := if high then .high else .low

def primeScalarRay (D : PrimeFamily) (t : ℂ) := if D.high then (outward (zeta D) t)⁻¹ else outward (zeta D) t

theorem prime_scalar_ray_analytic (D : PrimeFamily) : AnalyticAt ℂ (primeScalarRay D) 0 := by
  have ha : AnalyticAt ℂ (outward (zeta D)) 0:=(analyticAt_const.add analyticAt_id).mul analyticAt_const
  have hζ : outward (zeta D) 0≠0:=by simp [outward,zeta]
  change AnalyticAt ℂ (fun t => if D.high then (outward (zeta D) t)⁻¹ else outward (zeta D) t) 0
  cases D.high
  · exact ha
  · exact ha.inv hζ

theorem prime_scalar_ray_inside (D : PrimeFamily) {t : ℝ} (ht : 0<t) :
    primeScalarRay D (t:ℂ)∈scalarDomain (physicalPhaseLong D.high) ∧
      g D t=isoReduced (physicalPhaseLong D.high) (primeScalarRay D (t:ℂ)) := by
  have hn:=positive_outward_norm D ht
  have hpos : 1<‖outward (zeta D) (t:ℂ)‖:=by linarith
  have he:=exterior_normalization D.high (norm_pos_iff.mp (zero_lt_one.trans hpos))
  cases h:D.high
  · simp only [h,Bool.false_eq_true,ite_false] at he
    exact ⟨by change 1<‖primeScalarRay D (t:ℂ)‖;simpa only [primeScalarRay,h,Bool.false_eq_true,ite_false] using hpos,by simpa only [g,primeScalarRay,physicalPhaseLong,h,Bool.false_eq_true,ite_false,outward] using he⟩
  · simp only [h,ite_true] at he
    have hn : ‖(outward (zeta D) (t:ℂ))⁻¹‖<1:=by rw [norm_inv];exact (inv_lt_one₀ (zero_lt_one.trans hpos)).mpr hpos
    exact ⟨by change ‖primeScalarRay D (t:ℂ)‖<1;simpa only [primeScalarRay,h,ite_true] using hn,
      by simpa only [g,primeScalarRay,physicalPhaseLong,h,ite_true,outward] using he⟩

theorem prime_scalar_boundary (D : PrimeFamily) : primeScalarRay D 0∈frontier (scalarDomain (physicalPhaseLong D.high)) := by
  rw [scalar_frontier]
  have hz : ‖zeta D‖=1:=norm_exp_ofReal_mul_I _
  cases h:D.high <;> simp [primeScalarRay,h,outward,hz]

theorem manuscript_prime_scalar_obstruction {D : PrimeFamily} (hD : Admissible D) :
    ¬Extends (scalarDomain (physicalPhaseLong D.high)) (isoReduced (physicalPhaseLong D.high)) (primeScalarRay D 0) := by
  intro h
  obtain ⟨V,hV,h₀,G,hG,hEq⟩:=Components.extension_full_side (scalar_inward_component _) (prime_scalar_boundary D) h
  have hA:=(hG.analyticAt (hV.mem_nhds h₀)).comp (prime_scalar_ray_analytic D)
  let F:=fun t : ℝ => G (primeScalarRay D (t:ℂ))
  have hF : ContDiffAt ℝ (radialDerivativeOrder (particle D)) F 0 := by
    have H:=((hA.contDiffAt (n:=radialDerivativeOrder (particle D))).restrict_scalars ℝ)
    exact H.comp_of_eq (f:=fun t : ℝ => (t:ℂ)) 0 Complex.ofRealCLM.contDiff.contDiffAt (by simp) (by simp)
  apply manuscript_prime_no_real_extension hD ⟨F,hF,?_⟩
  have ht : Tendsto (fun t : ℝ => primeScalarRay D (t:ℂ)) (𝓝[>] 0) (𝓝 (primeScalarRay D 0)) := by
    have H:=(prime_scalar_ray_analytic D).continuousAt.tendsto
    exact H.comp (by simpa only [ofReal_zero] using (continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),ht.eventually (hV.mem_nhds h₀)] with t hpos hv
  obtain ⟨hd,he⟩:=prime_scalar_ray_inside D hpos
  exact he.trans (hEq ⟨hd,hv⟩).symm

end
end LinIsing.UISDC.Radial.Chart
