import IsingCommon.UISDCEqualRealSeries
import IsingCommon.UISDCLocalPeriodScalar

/-! The two real physical series determine the original normalized holomorphic
germs in their entire respective temperature regions. -/
noncomputable section
namespace LinIsing.UISDC.EqualRatio
open Set Targets

theorem physical_scalar_image (phase : Phase) :
    Complex.sinh '' sliceRegion phase 1=ISO.complexDomain (shortPhase phase) := by
  cases phase with
  | high => exact high_biholomorphism.1.image_eq
  | low =>
    ext s
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ((norm_domains t).2.mp ht).2
    · intro hs
      obtain ⟨t,he⟩ := low_cover_surjective ⟨s,hs⟩
      exact ⟨t,t.prop,congrArg Subtype.val he⟩

theorem physical_scalar_analytic_identity (phase : Phase) :
    EqOn (descendedSum phase) (ISO.reduced (shortPhase phase)) (ISO.complexDomain (shortPhase phase)) := by
  let D := ISO.complexDomain (shortPhase phase)
  have ha : AnalyticOnNhd ℂ (descendedSum phase) D := by
    have h := descended_analytic phase
    have he : (if phase=.high then disk else exterior)=D := by cases phase <;> rfl
    rw [he] at h
    exact h
  have hb : AnalyticOnNhd ℂ (ISO.reduced (shortPhase phase)) D := ISO.physical_domains.1 _
  have hc : IsPreconnected D := by
    change IsPreconnected (ISO.complexDomain (shortPhase phase))
    rw [←physical_scalar_image]
    exact ((Lines.slice_topology one_pos phase).1.isPreconnected.image Complex.sinh Complex.continuous_sinh.continuousOn)
  cases phase with
  | high =>
    have hD {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) : (x:ℂ)∈ISO.complexDomain .high := by
      change ‖(x:ℂ)‖<1
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx.1]
      exact hx.2
    exact IsingBulk.Anisotropic.analytic_eqOn_of_real_interval ha hb hc zero_lt_one
      (fun _ hx => hD hx) (fun _ hx => real_reduced_identity hx.1 .high (hD hx))
  | low =>
    have hD {x : ℝ} (hx : x∈Ioo (1:ℝ) 2) : (x:ℂ)∈ISO.complexDomain .low := by
      change 1<‖(x:ℂ)‖
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans hx.1)]
      exact hx.1
    exact IsingBulk.Anisotropic.analytic_eqOn_of_real_interval ha hb hc one_lt_two
      (fun _ hx => hD hx) (fun _ hx => real_reduced_identity (zero_lt_one.trans hx.1) .low (hD hx))

theorem physical_high_origin : susceptibility .high (0,0)=1 := by
  have hs := sum_sinh .high 0
  have he := physical_scalar_analytic_identity .high (x:=0) (by norm_num [shortPhase,ISO.complexDomain])
  have hz : slice 1 0=(0,0) := by simp [slice]
  simpa only [Complex.sinh_zero,lineSusceptibility,hz] using hs.symm.trans (by simpa [ISO.reduced,shortPhase] using he)

theorem normalized_angular_identity (phase : Phase) :
    EqOn (isoReduced phase) (ISO.reduced (shortPhase phase)) (ISO.complexDomain (shortPhase phase)) := by
  intro s hs
  by_cases hz : s=0
  · subst s
    cases phase with
    | high => simpa [isoReduced,ISO.reduced,shortPhase] using physical_high_origin
    | low => norm_num [shortPhase,ISO.complexDomain] at hs
  have h1 : ‖s‖≠1 := by
    cases phase with
    | high => exact (show ‖s‖<1 from hs).ne
    | low => exact (show 1<‖s‖ from hs).ne'
  have hc (n : ℕ) := manuscript_coefficient hz h1 n
  have hi (n : ℕ) : isoCoefficient n s⁻¹=ISO.particleCoefficient .plus n (ISO.energy s) := by
    change Angular.signedIsotropicCoefficient n false (_+_)=_
    rw [inv_inv,add_comm]
    exact hc n
  cases phase with
  | high =>
    simp only [isoReduced,shortPhase,ISO.reduced,ISO.prefactor,ISO.fullEnergy,ISO.particleNumber,hz,
      and_false,ite_false,hi,one_div]
  | low =>
    simp only [isoReduced,shortPhase,ISO.reduced,ISO.prefactor,ISO.fullEnergy,ISO.particleNumber,hz,
      and_false,ite_false,hc,ISO.energy,inv_pow,one_div,Nat.mul_add,Nat.mul_one]

theorem physical_equal_forms (phase : Phase) :
    AnalyticOnNhd ℂ (isoReduced phase) (ISO.complexDomain (shortPhase phase)) ∧
    (∀ t∈sliceRegion phase 1,lineSusceptibility phase 1 t=isoReduced phase (Complex.sinh t)) ∧
    ∀ J : ℝ,∀ t∈sliceRegion phase 1,energySusceptibility phase 1 J t=t/(2*(J:ℂ))*isoReduced phase (Complex.sinh t) := by
  have he := normalized_angular_identity phase
  have hopen : IsOpen (ISO.complexDomain (shortPhase phase)) := by
    cases phase with
    | high => exact isOpen_lt continuous_norm continuous_const
    | low => exact isOpen_lt continuous_const continuous_norm
  have hh (t : ℂ) (ht : t∈sliceRegion phase 1) : lineSusceptibility phase 1 t=isoReduced phase (Complex.sinh t) := by
    have hd : Complex.sinh t∈ISO.complexDomain (shortPhase phase) := by
      rw [←physical_scalar_image];exact ⟨t,ht,rfl⟩
    exact (sum_sinh phase t).symm.trans ((physical_scalar_analytic_identity phase hd).trans (he hd).symm)
  refine ⟨fun z hz => ((ISO.physical_domains.1 _ z hz)).congr ?_,hh,?_⟩
  · filter_upwards [hopen.mem_nhds hz] with w hw
    exact (he hw).symm
  · intro J t ht
    rw [energySusceptibility,hh t ht]

end LinIsing.UISDC.EqualRatio
