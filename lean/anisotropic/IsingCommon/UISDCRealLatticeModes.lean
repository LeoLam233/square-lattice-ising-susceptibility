import IsingCommon.ISOGeometricFlux

/-! Fourier inversion for the true total-angle density of a continuous
periodic N-particle profile, with original unnormalized cube integrals. -/
noncomputable section
namespace LinIsing.UISDC.RealLattice
open Complex Real MeasureTheory Set Function AddCircle
open scoped BigOperators Topology

abbrev window : ℝ := 2*Real.pi
private instance : Fact (0<window) := ⟨Real.two_pi_pos⟩

def mode {n : ℕ} (G : (Fin n→ℝ)→ℂ) (b : ℤ) :=
  ∫ q in ISO.angularCube n,G q*ISO.angularCharacter b (∑ i,q i)

def marginal {m : ℕ} (G : (Fin (m+1)→ℝ)→ℂ) (t : ℝ) :=
  ∫ q in ISO.angularCube m,G (ISO.totalAngleSection q t)

def lastPeriodic {m : ℕ} (G : (Fin (m+1)→ℝ)→ℂ) : Prop :=
  ∀ q : Fin m→ℝ,Periodic (fun t => G (Fin.snoc q t)) window

theorem marginal_periodic {m : ℕ} {G : (Fin (m+1)→ℝ)→ℂ} (hp : lastPeriodic G) :
    Periodic (marginal G) window := by
  intro t
  apply setIntegral_congr_fun (ISO.cube_compact m).measurableSet
  intro q _
  change G (Fin.snoc q (t+window-∑ i,q i))=G (Fin.snoc q (t-∑ i,q i))
  rw [show t+window-∑ i,q i=(t-∑ i,q i)+window by ring]
  exact hp q _

theorem mode_integral {m : ℕ} {G : (Fin (m+1)→ℝ)→ℂ}
    (hc : Continuous G) (hp : lastPeriodic G) (b : ℤ) :
    mode G b = ∫ t in ISO.angleWindow,ISO.angularCharacter b t*marginal G t := by
  let F := fun q : Fin (m+1)→ℝ => G q*ISO.angularCharacter b (∑ i,q i)
  have hF : Continuous F := hc.mul ((ISO.angularCharacter_continuous b).comp (by fun_prop))
  have hFp : lastPeriodic F := by
    intro q t
    dsimp only [F]
    have hq : G (Fin.snoc q (t+window))=G (Fin.snoc q t) := hp q t
    rw [hq]
    simp only [Fin.sum_univ_castSucc,Fin.snoc_castSucc,Fin.snoc_last]
    rw [←add_assoc]
    exact congrArg (fun z => G (Fin.snoc q t)*z) (ISO.angularCharacter_periodic b _)
  rw [mode,ISO.physical_total_angle_integral F hF hFp]
  apply setIntegral_congr_fun isClosed_Icc.measurableSet
  intro t _
  simp only [F,ISO.totalAngleSection_sum,integral_mul_const,marginal]
  exact mul_comm _ _

theorem summable_modes_at_zero {m : ℕ} {G : (Fin (m+1)→ℝ)→ℂ}
    (hc : Continuous G) (hp : lastPeriodic G) (hs : Summable (mode G)) :
    HasSum (mode G) ((2*(Real.pi:ℂ))*marginal G 0) := by
  let F : C(AddCircle window,ℂ) := {
    toFun := (marginal_periodic hp).lift
    continuous_toFun := by
      apply (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples window)).continuous_iff.mpr
      exact ISO.totalAngleMarginal_continuous hc }
  have hf (b : ℤ) : fourierCoeff F (-b)=(2*(Real.pi:ℂ))⁻¹*mode G b := by
    rw [fourierCoeff_eq_intervalIntegral _ _ (-Real.pi),mode_integral hc hp]
    rw [show -Real.pi+window=Real.pi by unfold window;ring,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),←integral_Icc_eq_integral_Ioc]
    simp only [neg_neg,smul_eq_mul,ISO.fourier_full_period]
    change (1/window) • (∫ t in ISO.angleWindow,ISO.angularCharacter b t*marginal G t)=_
    rw [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one]
    simp [window]
  have hfc (b : ℤ) : fourierCoeff F b=(2*(Real.pi:ℂ))⁻¹*mode G (-b) := by simpa using hf (-b)
  have hsum : Summable (fourierCoeff F) := by
    rw [show fourierCoeff F=(fun b => (2*(Real.pi:ℂ))⁻¹*mode G b) ∘ (Equiv.neg ℤ) from funext hfc]
    exact (Equiv.neg ℤ).summable_iff.mpr (hs.mul_left _)
  have h := has_pointwise_sum_fourier_series_of_summable hsum ((0:ℝ):AddCircle window)
  have hh := (Equiv.neg ℤ).hasSum_iff.mpr h
  have h₀ : HasSum (fun b : ℤ => (2*(Real.pi:ℂ))⁻¹*mode G b) (marginal G 0) := by
    change HasSum (fun b : ℤ => fourierCoeff F (-b)*fourier (-b) ((0:ℝ):AddCircle window)) (marginal G 0) at hh
    simpa only [hf,ISO.fourier_full_period,ISO.angularCharacter,ISO.anglePoint,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_zpow,mul_one] using hh
  have hv : (2*(Real.pi:ℂ))≠0 := by exact_mod_cast Real.two_pi_pos.ne'
  simpa only [←mul_assoc,mul_inv_cancel₀ hv,one_mul] using h₀.mul_left (2*(Real.pi:ℂ))

end LinIsing.UISDC.RealLattice
