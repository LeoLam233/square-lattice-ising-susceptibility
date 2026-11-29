import IsingCommon.UISDCManuscriptCover
import IsingCommon.UISDCLineInterior

/-! At equal couplings every integer-power particle and each of its lattice
coefficients depends only on the downstairs coordinate sinh t. -/
noncomputable section
namespace LinIsing.UISDC.EqualRatio
open Set Function Targets Lines
open scoped Topology

theorem diagonal_coefficients (t : ℂ) :
    S (slice 1 t)=Complex.sinh t ∧ T (slice 1 t)=Complex.sinh t ∧
    A (slice 1 t)=1+(Complex.sinh t)^2 ∧ p (slice 1 t)=(Complex.sinh t)^2 := by
  simp only [S,T,A,p,slice_z,slice_w,Complex.ofReal_one,one_mul,←sq,Complex.cosh_sq]
  simp [add_comm,pow_two]

theorem equal_dispersion {t u : ℂ} (h : Complex.sinh t=Complex.sinh u) :
    dispersion (slice 1 t)=dispersion (slice 1 u) := by
  funext v w
  simp only [dispersion,(diagonal_coefficients t).1,(diagonal_coefficients t).2.1,
    (diagonal_coefficients t).2.2.1,(diagonal_coefficients u).1,
    (diagonal_coefficients u).2.1,(diagonal_coefficients u).2.2.1,h]

theorem equal_radius {t u : ℂ} (h : Complex.sinh t=Complex.sinh u) :
    circleRadius (slice 1 t)=circleRadius (slice 1 u) := by
  have he : safeRadius (slice 1 t)=safeRadius (slice 1 u) := by
    funext r
    simp only [safeRadius,equal_dispersion h]
  classical
  exact congrArg (fun predicate : ℝ→Prop => if hx : ∃ r,predicate r then hx.choose else (1/2:ℝ)) he

theorem equal_real_space_coefficient {t u : ℂ} (h : Complex.sinh t=Complex.sinh u)
    (r : ℝ) (n a b : ℕ) :
    doubleSiteAt (slice 1 t) r n a b=doubleSiteAt (slice 1 u) r n a b := by
  simp only [doubleSiteAt,siteWeight,equal_dispersion h]

theorem equal_particle {t u : ℂ} (h : Complex.sinh t=Complex.sinh u)
    (phase : Phase) (k : ℕ) :
    globalParticle phase k (slice 1 t)=globalParticle phase k (slice 1 u) := by
  have hp : p (slice 1 t)=p (slice 1 u) := by rw [(diagonal_coefficients t).2.2.2,(diagonal_coefficients u).2.2.2,h]
  have hs (n : ℕ) : fullSiteSum (slice 1 t) n=fullSiteSum (slice 1 u) n := by
    unfold fullSiteSum
    simp only [equal_radius h,equal_real_space_coefficient h]
  cases phase <;> simp only [globalParticle,globalPrefix,hp,hs]

def descendedParticle (phase : Phase) (k : ℕ) (s : ℂ) : ℂ :=
  globalParticle phase k (slice 1 (invFun Complex.sinh s))

def descendedSum (phase : Phase) (s : ℂ) : ℂ := ∑' k : ℕ, descendedParticle phase k s

theorem particle_sinh (phase : Phase) (k : ℕ) (t : ℂ) :
    descendedParticle phase k (Complex.sinh t)=globalParticle phase k (slice 1 t) :=
  equal_particle (invFun_eq ⟨t,rfl⟩) phase k

theorem sum_sinh (phase : Phase) (t : ℂ) :
    descendedSum phase (Complex.sinh t)=lineSusceptibility phase 1 t := by
  simp only [descendedSum,particle_sinh,lineSusceptibility,susceptibility]

theorem particle_deck (phase : Phase) (k : ℕ) (j : ℤ) (t : ℂ) :
    globalParticle phase k (slice 1 (shift j t))=globalParticle phase k (slice 1 t) := by
  apply equal_particle
  rw [←omega_exp,exp_shift,omega_exp]

theorem descended_analytic (phase : Phase) :
    AnalyticOnNhd ℂ (descendedSum phase) (if phase=.high then disk else exterior) := by
  intro s hs
  obtain ⟨t,ht,he⟩ : ∃ t∈sliceRegion phase 1,Complex.sinh t=s := by
    cases phase with
    | high => exact lens_onto_disk (by simpa using hs)
    | low =>
      obtain ⟨t,ht⟩ := low_cover_surjective ⟨s,by simpa using hs⟩
      exact ⟨t,t.prop,congrArg Subtype.val ht⟩
  subst s
  have hopen : IsOpen (sliceRegion phase 1) := by
    rw [←(slice_interior one_pos phase).1]
    have hphase : IsOpen (phaseDomain phase) := by
      cases phase with
      | high => exact DomainTopology.high_open
      | low => exact DomainTopology.low_open
    exact hphase.preimage (continuous_iff_continuousAt.mpr (fun t=>(slice_analytic 1 t).continuousAt))
  have ha := (slice_interior one_pos phase).2.1.analyticOnNhd hopen t ht
  have hc : AnalyticAt ℂ (descendedSum phase ∘ Complex.sinh) t := by
    simpa only [Function.comp_def,sum_sinh] using ha
  apply (analyticAt_comp_iff_of_deriv_ne_zero Complex.analyticAt_sinh ?_).mp hc
  rw [Complex.deriv_sinh]
  apply cosh_ne_of_norm_sinh_ne
  cases phase with
  | high => exact (((norm_domains t).1.mp ht).2).ne
  | low => exact (((norm_domains t).2.mp ht).2).ne'

theorem energy_field_on_cover (phase : Phase) (Jx : ℝ) (t : ℂ) :
    energySusceptibility phase 1 Jx t=t/(2*(Jx:ℂ))*descendedSum phase (Complex.sinh t) := by
  rw [sum_sinh]
  rfl

end LinIsing.UISDC.EqualRatio
