import IsingCommon.UISDCLocalManuscriptPeriods
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Tactic

/-! The actual holomorphic implicit pole of Appendix A.4 is produced from
the given joint Taylor estimate. No root, residue, or contour is input. -/
namespace LinIsing.UISDC.LocalPeriod
noncomputable section
open Set Filter Metric Asymptotics
open scoped Topology BigOperators ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem exists_analytic_scalar_root {F : E × ℂ → ℂ} {v : E} {t : ℂ}
    (hF : AnalyticAt ℂ F (v,t)) (hz : F (v,t)=0)
    (hd : deriv (fun s => F (v,s)) t≠0) :
    ∃ g : E → ℂ, AnalyticAt ℂ g v ∧ g v=t ∧ ∀ᶠ w in 𝓝 v, F (w,g w)=0 := by
  have hc : ContDiffAt ℂ ω F (v,t) := hF.contDiffAt
  have hin : HasFDerivAt (fun s : ℂ => (v,s)) (ContinuousLinearMap.inr ℂ E ℂ) t := by
    simpa using ((ContinuousLinearMap.inr ℂ E ℂ).hasFDerivAt (x := t)).const_add (v,0)
  have hcomp := hF.differentiableAt.hasFDerivAt.comp t hin
  have hpart := (hF.fun_comp_of_eq (f := fun s : ℂ => (v,s))
    (analyticAt_const.prod analyticAt_id) rfl).differentiableAt.hasDerivAt
  let c := deriv (fun s => F (v,s)) t
  have he : fderiv ℂ F (v,t) ∘L ContinuousLinearMap.inr ℂ E ℂ=
      (ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 c hd)).toContinuousLinearMap :=
    hcomp.unique (hpart.hasFDerivAt_equiv hd)
  have hi : (fderiv ℂ F (v,t) ∘L ContinuousLinearMap.inr ℂ E ℂ).IsInvertible :=
    ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 c hd),he.symm⟩
  refine ⟨hc.implicitFunction (by simp) hi,
    (hc.contDiffAt_implicitFunction (by simp) hi).analyticAt,
    hc.implicitFunction_apply_self (by simp) hi,?_⟩
  simpa only [hz] using hc.eventually_apply_implicitFunction (by simp) hi

abbrev AngularCoordinates (d : ℕ) := Fin d → ℂ

/-- Q on the actual independent coordinates with v_N = -sum_i v_i. -/
def quadratic {d : ℕ} (v : AngularCoordinates d) : ℂ := (∑ i,(v i)^2)+(-∑ i,v i)^2

theorem quadratic_real {d : ℕ} (v : Fin d→ℝ) :
    quadratic (fun i => (v i:ℂ)) =
      ((∑ i,(Periods.planeCoordinates d 0 v i)^2 : ℝ):ℂ) := by
  rw [Fin.sum_univ_castSucc]
  simp only [quadratic,Periods.planeCoordinates,Fin.snoc_castSucc,Fin.snoc_last,zero_sub]
  push_cast
  ring

@[simp] theorem quadratic_zero (d : ℕ) : quadratic (0:AngularCoordinates d)=0 := by simp [quadratic]

theorem quadratic_bound {d : ℕ} (v : AngularCoordinates d) :
    ‖quadratic v‖≤((d:ℝ)+(d:ℝ)^2)*‖v‖^2 := by
  have hsum : ‖∑ i,v i‖≤(d:ℝ)*‖v‖ := calc
    _ ≤ ∑ i,‖v i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, ‖v‖ := Finset.sum_le_sum fun i _ => norm_le_pi_norm v i
    _ = _ := by simp
  have hsq : ‖∑ i,(v i)^2‖≤(d:ℝ)*‖v‖^2 := calc
    _ ≤ ∑ i,‖(v i)^2‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, ‖v‖^2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) _
    _ = _ := by simp
  have hsq' := pow_le_pow_left₀ (norm_nonneg _) hsum 2
  calc
    _ ≤ ‖∑ i,(v i)^2‖+‖(-∑ i,v i)^2‖ := norm_add_le _ _
    _ ≤ _ := by simpa only [norm_pow,norm_neg,mul_pow,add_mul] using add_le_add hsq hsq'

/-- This is only the manuscript's local remainder estimate at 3058–3062. -/
def expansion {dim : ℕ} (D : AngularCoordinates dim × ℂ→ℂ) (d h : ℂ) : Prop :=
  ∃ C>(0:ℝ), ∀ᶠ y : AngularCoordinates dim × ℂ in 𝓝 0,
    ‖D y-(d*y.2+h*quadratic y.1)‖ ≤ C*(‖y.2‖^2+‖y.2‖*‖y.1‖+‖y.1‖^3)

theorem expansion_axis {dim : ℕ} {D : AngularCoordinates dim × ℂ→ℂ} {d h : ℂ}
    (hexp : expansion D d h) : D (0,0)=0 ∧ HasDerivAt (fun z : ℂ => D (0,z)) d 0 := by
  obtain ⟨C,hC,hE⟩ := hexp
  have hzero := hE.self_of_nhds
  have hz : D (0,0)=0 := by change D 0=0; simpa using hzero
  refine ⟨hz,?_⟩
  rw [hasDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  have hc : Tendsto (fun z : ℂ => ((0:AngularCoordinates dim),z)) (𝓝 0) (𝓝 0) :=
    (continuous_const.prodMk continuous_id).tendsto 0
  have hs : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖<ε/C :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const (by simpa using div_pos hε hC)
  filter_upwards [hc.eventually hE,hs] with z he hs
  have he' : ‖D (0,z)-d*z‖≤C*‖z‖^2 := by simpa using he
  have hd := (lt_div_iff₀ hC).mp hs
  have hh := mul_le_mul_of_nonneg_right hd.le (norm_nonneg z)
  simpa only [zero_add,hz,sub_zero,smul_eq_mul,mul_comm z d] using
    he'.trans (by nlinarith : C*‖z‖^2≤ε*‖z‖)

private theorem local_cubic_control {R G A K C B H : ℝ} (hr : 0≤R) (hr1 : R≤1)
    (hg : 0≤G) (hA : 0<A) (hC : 0≤C) (hB : 0≤B) (hH : 0≤H) (hK : 0≤K)
    (hfirst : G≤K*R)
    (hgrowth : A*G≤H*B*R^2+C*(G^2+G*R+R^3)) :
    let k₂ := (H*B+C*(K^2+K+1))/A
    G≤k₂*R^2 ∧ C*(G^2+G*R+R^3)≤C*(k₂^2+k₂+1)*R^3 := by
  let k₂ := (H*B+C*(K^2+K+1))/A
  have hk₂ : 0≤k₂ := by dsimp [k₂]; positivity
  have h2 : G^2≤(K*R)^2 := pow_le_pow_left₀ hg hfirst _
  have h3 : R^3≤R^2 := by nlinarith [mul_le_mul_of_nonneg_right hr1 (sq_nonneg R)]
  have hcross := mul_le_mul_of_nonneg_right hfirst hr
  have hsum : G^2+G*R+R^3≤(K^2+K+1)*R^2 := by nlinarith
  have hbound : G≤k₂*R^2 := by
    dsimp [k₂]
    rw [div_mul_eq_mul_div, le_div_iff₀ hA]
    nlinarith [mul_le_mul_of_nonneg_left hsum hC]
  have h4 : R^4≤R^3 := by nlinarith [mul_le_mul_of_nonneg_right hr1 (pow_nonneg hr 3)]
  have hG2 : G^2≤k₂^2*R^3 := calc
    _ ≤ (k₂*R^2)^2 := pow_le_pow_left₀ hg hbound _
    _ = k₂^2*R^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
  refine ⟨hbound,?_⟩
  change C*(G^2+G*R+R^3)≤C*(k₂^2+k₂+1)*R^3
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_right hbound hr]) hC

/-- Source 3087–3089: the implicit pole is produced, with a uniform
cubic estimate in every independent complex constrained angular direction. -/
theorem implicit_quadratic_pole {dim : ℕ} {D : AngularCoordinates dim × ℂ→ℂ} {d h : ℂ}
    (hol : AnalyticAt ℂ D 0) (hd : d≠0) (hexp : expansion D d h) :
    ∃ pole : AngularCoordinates dim→ℂ, AnalyticAt ℂ pole 0 ∧ pole 0=0 ∧
      (∀ᶠ v in 𝓝 0,D (v,pole v)=0) ∧
      ∃ J>(0:ℝ), ∀ᶠ v in 𝓝 0, ‖pole v+(h/d)*quadratic v‖≤J*‖v‖^3 := by
  obtain ⟨hz,haxis⟩ := expansion_axis hexp
  obtain ⟨pole,hpole,hpole0,hroot⟩ := exists_analytic_scalar_root hol hz (haxis.deriv ▸ hd)
  obtain ⟨C,hC,hE⟩ := hexp
  have ht : Tendsto (fun v => (v,pole v)) (𝓝 0) (𝓝 0) := by
    change Tendsto _ _ (𝓝 ((0:AngularCoordinates dim),(0:ℂ)))
    simpa only [id_eq,hpole0] using (continuousAt_id.prodMk hpole.continuousAt).tendsto
  have hb := hpole.differentiableAt.isBigO_sub
  obtain ⟨K,hK,hpoleb⟩ := hb.exists_nonneg
  let A := ‖d‖
  have hA : 0<A := norm_pos_iff.mpr hd
  let B : ℝ := (dim:ℝ)+(dim:ℝ)^2
  have hB : 0≤B := by dsimp [B]; positivity
  let J0 := ((‖h‖*B+C*(K^2+K+1))/A)
  have hJ : 0<C*(J0^2+J0+1)/A := by
    have hj : 0≤J0 := by dsimp [J0]; positivity
    positivity
  refine ⟨pole,hpole,hpole0,hroot,C*(J0^2+J0+1)/A,hJ,?_⟩
  have hsmall : ∀ᶠ v : AngularCoordinates dim in 𝓝 0, ‖v‖<1 :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const (by simp)
  filter_upwards [ht.eventually hE,hroot,hpoleb.bound,hsmall] with v he hr hb hs
  have hb' : ‖pole v‖≤K*‖v‖ := by simpa only [hpole0,sub_zero] using hb
  have he' : ‖d*pole v+h*quadratic v‖≤C*(‖pole v‖^2+‖pole v‖*‖v‖+‖v‖^3) := by
    simpa only [hr,zero_sub,norm_neg] using he
  have htri := norm_sub_le (d*pole v+h*quadratic v) (h*quadratic v)
  rw [add_sub_cancel_right,norm_mul] at htri
  have hq : ‖h*quadratic v‖≤‖h‖*B*‖v‖^2 := by
    rw [norm_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (quadratic_bound v) (norm_nonneg _)
  have hcontrol := local_cubic_control (norm_nonneg v) hs.le (norm_nonneg _) hA hC.le hB
    (norm_nonneg h) hK hb' (by dsimp [A]; linarith)
  have heq : d*(pole v+(h/d)*quadratic v)=d*pole v+h*quadratic v := by field_simp
  have hh : A*‖pole v+(h/d)*quadratic v‖≤C*(J0^2+J0+1)*‖v‖^3 := by
    change ‖d‖*_≤_
    rw [←norm_mul,heq]
    exact he'.trans hcontrol.2
  calc
    _ ≤ (C*(J0^2+J0+1)*‖v‖^3)/A := (le_div_iff₀ hA).mpr (by linarith)
    _ = _ := by ring

end
end LinIsing.UISDC.LocalPeriod
