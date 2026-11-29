import IsingCommon.UISDCExhaustion
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Principal physical fourth roots and the exact allowed transfer zeros
in the two connected components of the unsquared dispersion spectrum. -/
noncomputable section
namespace LinIsing.UISDC.Branches
open Set

def radicand : Phase → Coupling → ℂ
  | .high,K => 1-p K^2
  | .low,K => 1-(p K^2)⁻¹

theorem product_analytic (K : Coupling) : AnalyticAt ℂ p K := by
  have hz := (analyticAt_const (v:=(2:ℂ))).mul (analyticAt_fst (𝕜:=ℂ) (p:=K))
  have hw := (analyticAt_const (v:=(2:ℂ))).mul (analyticAt_snd (𝕜:=ℂ) (p:=K))
  exact (Complex.analyticAt_sinh.comp_of_eq hz rfl).mul (Complex.analyticAt_sinh.comp_of_eq hw rfl)

theorem radicand_in_right_halfplane (phase : Phase) {K : Coupling} (hK : K∈phaseDomain phase) :
    0<(radicand phase K).re := by
  have aux {u : ℂ} (hu : ‖u‖<1) : 0<(1-u).re := by
    rw [Complex.sub_re,Complex.one_re]
    linarith [Complex.re_le_norm u]
  cases phase with
  | high => apply aux; rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (physical_moduli.1 K hK) (by decide)
  | low =>
    apply aux
    rw [norm_inv,norm_pow]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (physical_moduli.2 K hK) (by decide))

theorem radicand_analytic (phase : Phase) {K : Coupling} (hK : K∈phaseDomain phase) :
    AnalyticAt ℂ (radicand phase) K := by
  cases phase with
  | high => exact analyticAt_const.sub ((product_analytic K).pow 2)
  | low =>
    have hn : p K≠0 := fun h => by have hu := physical_moduli.2 K hK; rw [h,norm_zero] at hu; linarith
    exact analyticAt_const.sub (((product_analytic K).pow 2).inv (pow_ne_zero _ hn))

theorem prefix_analytic (phase : Phase) : AnalyticOnNhd ℂ (globalPrefix phase) (phaseDomain phase) := by
  intro K hK
  have ha := (radicand_analytic phase hK).cpow (analyticAt_const (v:=(1/4:ℂ)))
    (Complex.mem_slitPlane_iff.mpr (Or.inl (radicand_in_right_halfplane phase hK)))
  cases phase <;> exact ha

theorem prefix_fourth_power (phase : Phase) (K : Coupling) :
    globalPrefix phase K^4=radicand phase K := by
  have hh := Complex.cpow_nat_inv_pow (radicand phase K) (n:=4) (by decide)
  cases phase <;> simpa only [globalPrefix,radicand,Nat.cast_ofNat,one_div] using hh

theorem positive_restriction (phase : Phase) {x y : ℝ} (h : realPhase phase x y) :
    ∃ b : ℝ, 0<b ∧ radicand phase ((x:ℂ),(y:ℂ))=(b:ℂ) ∧
      globalPrefix phase ((x:ℂ),(y:ℂ))=((b^(1/4:ℝ):ℝ):ℂ) ∧ 0<b^(1/4:ℝ) := by
  let K : Coupling := ((x:ℂ),(y:ℂ))
  have hp : p K=((External.realP x y:ℝ):ℂ) := by
    unfold p S T z w K External.realP
    push_cast
    rfl
  have hri : (radicand phase K).im=0 := by
    cases phase <;> simp only [radicand,hp,←Complex.ofReal_pow,←Complex.ofReal_inv,
      ←Complex.ofReal_one,←Complex.ofReal_sub,Complex.ofReal_im]
  have he : radicand phase K=((radicand phase K).re:ℂ) := Complex.ext (by simp) (by simp [hri])
  have hr := radicand_in_right_halfplane phase (Components.real_point_mem phase h)
  refine ⟨(radicand phase K).re,hr,he,?_,Real.rpow_pos_of_pos hr _⟩
  change (globalPrefix phase K)=_
  have hpref : globalPrefix phase K=(radicand phase K)^(1/4:ℂ) := by cases phase <;> rfl
  rw [hpref]
  calc
    _ = ((radicand phase K).re:ℂ)^(1/4:ℂ) := congrArg (fun u : ℂ => u^(1/4:ℂ)) he
    _ = _ := by simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using
      (Complex.ofReal_cpow hr.le (1/4:ℝ)).symm

theorem sinh_zero_on_strip {t : ℂ} (ht : |t.im|<Real.pi/2) :
    Complex.sinh t=0 ↔ t=0 := by
  constructor
  · intro he
    have hn := norm_sinh_sq t
    rw [he,norm_zero,zero_pow (by decide)] at hn
    have htrig := Real.sin_sq_add_cos_sq t.im
    have hcosh := Real.cosh_sq t.re
    have hsin0 : Real.sin t.im=0 := by nlinarith [sq_nonneg (Real.sinh t.re)]
    have hsh0 : Real.sinh t.re=0 := by nlinarith [sq_nonneg (Real.sin t.im)]
    have hy := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [abs_lt.mp ht,Real.pi_pos])
      (by linarith [abs_lt.mp ht,Real.pi_pos])).mp hsin0
    exact Complex.ext (by simpa only [Complex.zero_re] using Real.sinh_eq_zero.mp hsh0)
      (by simpa only [Complex.zero_im] using hy)
  · rintro rfl; simp

theorem high_axis_zeros {K : Coupling} (h : K∈domainH) :
    (S K=0 ↔ z K=0) ∧ (T K=0 ↔ w K=0) :=
  ⟨sinh_zero_on_strip h.1,sinh_zero_on_strip h.2.1⟩

theorem low_axis_nonzero {K : Coupling} (h : K∈domainL) : S K≠0 ∧ T K≠0 := by
  have hp : p K≠0 := fun ho => by have hu := physical_moduli.2 K h; rw [ho,norm_zero] at hu; linarith
  exact mul_ne_zero_iff.mp hp

end LinIsing.UISDC.Branches
