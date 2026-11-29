import IsingCommon.UISDCProfileContacts
import IsingCommon.UISDCDomainTopology
import Mathlib.Analysis.Complex.Convex

/-! The critical radius, both actual height profiles, and the topology of
both prescribed temperature domains (sources 583–619). -/
noncomputable section
namespace LinIsing.UISDC.Lines
open Set Filter Function Real Targets Profiles
open scoped Topology

def highProfile (r b : ℝ) := min (signedP r b) (signedQ r b)
def lowProfile (r b : ℝ) := max (invFun (profileP r) |Real.cos b|)
  (invFun (profileQ r) |Real.cos (r*b)|)
def critical (r : ℝ) := invFun (profileP r) 1

theorem critical_profile {r : ℝ} (hr : 0<r) :
    0<critical r ∧ sinh (critical r)*sinh (r*critical r)=1 ∧
    profileP r (critical r)=1 ∧ profileQ r (critical r)=1 ∧
    ∀ x : ℝ,0<x → sinh x*sinh (r*x)=1 → x=critical r := by
  set z := critical r with hz
  obtain ⟨hm,hs⟩ := profileP_bijection hr
  obtain ⟨qm,_⟩ := profileQ_bijection hr
  have hz₀ : 0<z := inverse_pos hm hs (by simp [profileP]) zero_lt_one
  have hP : profileP r z=1 := Function.rightInverse_invFun hs 1
  have hnonneg := mul_nonneg (sinh_nonneg_iff.mpr hz₀.le) (sinh_nonneg_iff.mpr (mul_pos hr hz₀).le)
  have hf := real_profile_identity z (r*z)
  change (profileP r z)^2-1=_ at hf
  rw [hP] at hf
  have den := sq_pos_of_pos (cosh_pos (r*z))
  have hs₁ : (sinh z*sinh (r*z))^2=1 := by
    apply sub_eq_zero.mp
    apply (div_eq_zero_iff.mp ?_).resolve_right den.ne'
    linarith only [hf]
  have hs₂ : sinh z*sinh (r*z)=1 := by nlinarith only [hs₁,hnonneg]
  have hQ := real_profile_identity (r*z) z
  rw [mul_comm (sinh (r*z)) _,hs₂] at hQ
  change (profileQ r z)^2-1=_ at hQ
  have qpos : 0<profileQ r z := by simpa [profileQ] using qm hz₀
  have hQ₁ : profileQ r z=1 := by norm_num at hQ; nlinarith only [hQ,qpos]
  refine ⟨hz₀,hs₂,hP,hQ₁,?_⟩
  intro x hx hx'
  have hf' := real_profile_identity x (r*x)
  rw [hx'] at hf'
  change (profileP r x)^2-1=_ at hf'
  have ppos : 0<profileP r x := by simpa [profileP] using hm hx
  apply hm.injective
  rw [hP]
  norm_num at hf'
  nlinarith only [hf',ppos]

theorem low_profile_bounds {r : ℝ} (hr : 0<r) (b : ℝ) :
    0≤lowProfile r b ∧ lowProfile r b≤critical r := by
  obtain ⟨hm,hs⟩ := profileP_bijection hr
  obtain ⟨qm,qs⟩ := profileQ_bijection hr
  obtain ⟨_,_,hP,hQ,_⟩ := critical_profile hr
  constructor
  · apply le_trans _ (le_max_left _ _)
    apply hm.le_iff_le.mp
    rw [rightInverse_invFun hs]
    simp [profileP]
  · apply max_le
    · apply hm.le_iff_le.mp
      rw [rightInverse_invFun hs,hP]
      exact abs_cos_le_one _
    · apply qm.le_iff_le.mp
      rw [rightInverse_invFun qs,hQ]
      exact abs_cos_le_one _

theorem profiles_continuous {r : ℝ} (hr : 0<r) :
    Continuous (highProfile r) ∧ Continuous (lowProfile r) := by
  have hP : Continuous (signedP r) := continuous_iff_continuousAt.mpr fun b=>(signed_profiles_analytic hr b).1.continuousAt
  have hQ : Continuous (signedQ r) := continuous_iff_continuousAt.mpr fun b=>(signed_profiles_analytic hr b).2.1.continuousAt
  refine ⟨hP.min hQ,?_⟩
  have hIP : Continuous (invFun (profileP r)) := continuous_iff_continuousAt.mpr fun b=>(inverse_P_analytic hr b).continuousAt
  have hIQ : Continuous (invFun (profileQ r)) := continuous_iff_continuousAt.mpr fun b=>(inverse_Q_analytic hr b).continuousAt
  apply Continuous.max (hIP.comp Real.continuous_cos.abs)
  exact hIQ.comp (Real.continuous_cos.comp (continuous_const.mul continuous_id)).abs

theorem high_interior_positive {r : ℝ} (hr : 0<r) {b : ℝ} (hb : |b|<height r) :
    0<highProfile r b := by
  obtain ⟨hm,hs⟩ := profileP_bijection hr
  obtain ⟨qm,qs⟩ := profileQ_bijection hr
  have hm₀ : 0<max 1 r := lt_max_of_lt_left zero_lt_one
  have hpre := (lt_div_iff₀ (mul_pos zero_lt_two hm₀)).mp hb
  have hb₁ : |b|<π/2 := by nlinarith [mul_le_mul_of_nonneg_left (le_max_left 1 r) (abs_nonneg b)]
  have hb₂ : |r*b|<π/2 := by rw [abs_mul,abs_of_pos hr];nlinarith [mul_le_mul_of_nonneg_left (le_max_right 1 r) (abs_nonneg b)]
  have hcos {u : ℝ} (hu : |u|<π/2) : 0<Real.cos u := by
    apply Real.cos_pos_of_mem_Ioo
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hu
    exact ⟨by linarith,h₂⟩
  exact lt_min (inverse_pos hm hs (by simp [profileP]) (hcos hb₁))
    (inverse_pos qm qs (by simp [profileQ]) (hcos hb₂))

theorem high_tips {r : ℝ} (hr : 0<r) :
    highProfile r (height r)=0 ∧ highProfile r (-(height r))=0 := by
  obtain ⟨hm,hs⟩ := profileP_bijection hr
  obtain ⟨qm,qs⟩ := profileQ_bijection hr
  have invP0 := inverse_at_zero hm (by simp [profileP])
  have invQ0 := inverse_at_zero qm (by simp [profileQ])
  have heve : highProfile r (-height r)=highProfile r (height r) := by simp [highProfile,signedP,signedQ]
  suffices h : highProfile r (height r)=0 from ⟨h,heve.trans h⟩
  have hh : 0<height r := by unfold height;positivity
  rcases le_total r 1 with h|h
  · have hheight : height r=π/2 := by simp [height,max_eq_left h]
    have hcos := Real.cos_nonneg_of_mem_Icc (show r*(π/2)∈Icc (-(π/2)) (π/2) from
      ⟨by nlinarith [Real.pi_pos,mul_pos hr Real.pi_pos],by nlinarith [mul_le_mul_of_nonneg_right h Real.pi_pos.le]⟩)
    have hq : (0:ℝ) ≤ invFun (profileQ r) (cos (r*(π/2))) := by
      apply qm.le_iff_le.mp
      rw [rightInverse_invFun qs]
      simpa [profileQ] using hcos
    simp [highProfile,signedP,signedQ,hheight,invP0,hq]
  · have hprod : r*height r=π/2 := by rw [height,max_eq_right h];field_simp
    have htle : height r≤π/2 := by nlinarith [mul_le_mul_of_nonneg_right h hh.le]
    have hcos := Real.cos_nonneg_of_mem_Icc (show height r∈Icc (-(π/2)) (π/2) from ⟨by linarith [Real.pi_pos],htle⟩)
    have hp : (0:ℝ) ≤ invFun (profileP r) (cos (height r)) := by
      apply hm.le_iff_le.mp
      rw [rightInverse_invFun hs]
      simpa [profileP] using hcos
    simp [highProfile,signedP,signedQ,hprod,invQ0,hp]

theorem tip_limits {r : ℝ} (hr : 0<r) :
    Tendsto (highProfile r) (𝓝 (height r)) (𝓝 0) ∧
    Tendsto (highProfile r) (𝓝 (-(height r))) (𝓝 0) := by
  constructor
  · rw [←(high_tips hr).1]
    exact (profiles_continuous hr).1.continuousAt
  · rw [←(high_tips hr).2]
    exact (profiles_continuous hr).1.continuousAt

end LinIsing.UISDC.Lines
