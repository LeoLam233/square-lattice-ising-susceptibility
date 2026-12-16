import IsingCommon.UISDCLocalResidueCenter
import Mathlib.Analysis.Complex.RemovableSingularity

/-! True simple Laurent residue of the coth factor. Its sign is positive.
The negative sign in the boundary Taylor coefficient is accounted for by
the pole kernel's expansion at the origin. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex IsingBulk.AnisoF002.Isotropic
open scoped Topology BigOperators

def cothWeight (G H : ℂ→ℂ) (z : ℂ) : ℂ :=
  (1+exp (-G z))/(1-exp (-G z))*H z

theorem simple_coth_pole {G H : ℂ→ℂ} {t : ℂ} (hG : AnalyticAt ℂ G t) (hH : AnalyticAt ℂ H t)
    (hr : exp (-G t)=1) (hG' : deriv G t≠0) (hH' : H t≠0) :
    ∃ A : ℂ→ℂ,AnalyticAt ℂ A t ∧ A t=2*H t/deriv G t ∧ A t≠0 ∧
      (∀ᶠ z in 𝓝[≠] t,cothWeight G H z=A z/(z-t)) ∧
      Tendsto (fun z => (z-t)*cothWeight G H z) (𝓝[≠] t) (𝓝 (2*H t/deriv G t)) := by
  let e := fun z : ℂ => exp (-G z)
  let D := fun z : ℂ => 1-e z
  let P := dslope D t
  let A := fun z : ℂ => (1+e z)*H z/P z
  have hE : AnalyticAt ℂ e t := hG.neg.cexp
  have hD : AnalyticAt ℂ D t := analyticAt_const.sub hE
  have hD₀ : D t=0 := by simp [D,e,hr]
  have hP₀ : P t=deriv G t := by
    have h := (hG.differentiableAt.hasDerivAt.neg.cexp.const_sub (1:ℂ))
    rw [show P t=deriv D t from dslope_same D t]
    exact h.deriv.trans (by simp [hr])
  obtain ⟨r,hr₀,ha⟩ := hD.exists_ball_analyticOnNhd
  have hP : AnalyticAt ℂ P t := ((differentiableOn_dslope (Metric.ball_mem_nhds t hr₀)).mpr ha.differentiableOn).analyticAt (Metric.ball_mem_nhds t hr₀)
  have hA : AnalyticAt ℂ A t := ((analyticAt_const.add hE).mul hH).div hP (hP₀ ▸ hG')
  have hAt : A t=2*H t/deriv G t := by dsimp only [A];rw [hP₀,show e t=1 from hr,one_add_one_eq_two]
  have hzero : A t≠0 := hAt ▸ div_ne_zero (mul_ne_zero two_ne_zero hH') hG'
  have hh : ∀ᶠ z in 𝓝[≠] t,cothWeight G H z=A z/(z-t) := by
    apply Eventually.of_forall
    intro z
    have he := sub_smul_dslope D t z
    rw [hD₀,sub_zero,smul_eq_mul] at he
    change (1+e z)/D z*H z=((1+e z)*H z/P z)/(z-t)
    rw [←he]
    dsimp only [P]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  refine ⟨A,hA,hAt,hzero,hh,?_⟩
  have hlim : Tendsto A (𝓝[≠] t) (𝓝 (2*H t/deriv G t)) := hAt ▸ (hA.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  apply hlim.congr'
  filter_upwards [hh,self_mem_nhdsWithin] with z he hn
  have hz : z-t≠0 := sub_ne_zero.mpr hn
  rw [he,mul_div_cancel₀ _ hz]

theorem prescribed_phase_exp {s : ℕ} {F : Family s} (hF : Admissible F) (k : ℕ) :
    exp (-((resonantParticle F.denominator k:ℕ):ℂ)*((phase F:ℂ)*I))=1 := by
  let M := (2*k+1)*F.numerator
  have hp : (F.denominator:ℂ)≠0 := by exact_mod_cast (by have h := hF.1;omega : F.denominator≠0)
  have he : -((resonantParticle F.denominator k:ℕ):ℂ)*((phase F:ℂ)*I)= -((M:ℂ)*(2*(Real.pi:ℂ)*I)) := by
    dsimp only [resonantParticle,phase,M]
    push_cast
    field_simp
  rw [he,Complex.exp_neg,Complex.exp_nat_mul,Complex.exp_two_pi_mul_I,one_pow,inv_one]

theorem equal_angle_divided_weight {n : ℕ} (φ : ℝ) (B : ℂ→ℂ) (l t q : ℂ) :
    edgeDividedWeight φ B l t (fun _ : Fin n => q)=
      particleNormalization n l*((sinh (edgeDispersion φ B t q))⁻¹)^n*
      ((1/2:ℂ)^2/(sinh (edgeDispersion φ B t q))^2)^n.choose 2 := by
  have he (v : ℂ) : (v+v)/2=v := by ring
  simp only [edgeDividedWeight,he,sub_self,sineHalfDiv_zero,Finset.prod_const,Finset.card_univ,Fintype.card_fin,card_indexPairs]

theorem actual_center_analytic {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ} (hη : η∈parameterSet F) :
    ∀ᶠ n : ℕ in atTop,
      let q := fun _ : Fin n => ((Real.pi/(n:ℝ):ℝ):ℂ)
      let B := fun z : ℂ => F.chart z η
      let l := fun z : ℂ => chosenLog F.logSheet (B z)
      let t : ℂ := tau n
      AnalyticAt ℂ (fun z => edgeGamma (phase F) B z q) t ∧
      AnalyticAt ℂ (fun z => edgeDividedWeight (phase F) B (l z) z q) t := by
  let B := fun z : ℂ => F.chart z η
  have hB := admissible_chart_analytic hF hη
  have hsl := hB.continuousAt (Complex.isOpen_slitPlane.mem_nhds (admissible_chart_slit hF hη))
  have hτ := IsingBulk.Anisotropic.NegativeDominance.tau_complex_tendsto_zero
  filter_upwards [hτ.eventually hB.eventually_analyticAt,hτ.eventually hsl] with n ha hs
  let q : ℂ := ((Real.pi/(n:ℝ):ℝ):ℂ)
  let t : ℂ := tau n
  let φ := phase F
  let g := fun z : ℂ => edgeDispersion φ B z q
  have hφ := admissible_phase_bounds hF
  have hW : AnalyticAt ℂ (fun z : ℂ => edgeSpectral φ B z q) t := by
    unfold edgeSpectral
    fun_prop (disch:=assumption)
  have hA : AnalyticAt ℂ g t := (arcoshLift_analytic_at_angle hφ.1 hφ.2).comp_of_eq hW (spectral_center φ B n)
  have hg : g t=(φ:ℂ)*I := by dsimp [g,edgeDispersion];rw [spectral_center,arcoshLift_at_angle hφ.1 hφ.2]
  have hsh : sinh (g t)≠0 := by rw [hg,sinh_mul_I,←ofReal_sin];exact mul_ne_zero (ofReal_ne_zero.mpr (admissible_sine_pos hF).ne') I_ne_zero
  have hm : AnalyticAt ℂ (fun z => particleNormalization n (chosenLog F.logSheet (B z))) t := by
    unfold particleNormalization chosenLog
    fun_prop (disch:=assumption)
  have hden := Complex.analyticAt_sinh.comp (f:=g) hA
  constructor
  · change AnalyticAt ℂ (fun z => ∑ _ : Fin n,g z) t
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact analyticAt_const.mul hA
  · change AnalyticAt ℂ (fun z => edgeDividedWeight φ B (chosenLog F.logSheet (B z)) z (fun _ : Fin n => q)) t
    simp_rw [equal_angle_divided_weight]
    exact (hm.mul ((hden.inv hsh).pow _)).mul ((analyticAt_const.div (hden.pow 2) (pow_ne_zero _ hsh)).pow _)

end
end LinIsing.UISDC.Negative
