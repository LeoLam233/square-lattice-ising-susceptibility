import IsingCommon.UISDCLocalRoughDivision
import IsingCommon.UISDCLocalSimplePole

/-! Holomorphic part of coth(D/2) at a true resonant phase, in the
dispersion variable D. The fixed disk and its bound do not depend on n. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators

def regularCoth (z : ℂ) : ℂ :=
  let P := dslope exp 0
  1-2*dslope P 0 z/P z

theorem regular_coth_at_resonance :
    ∃ r>0,∃ M>0,AnalyticOnNhd ℂ regularCoth (closedBall 0 r) ∧
      (∀ z∈closedBall 0 r,‖regularCoth z‖≤M) ∧
      ∀ z∈closedBall (0:ℂ) r,z≠0 → (1+exp (-z))/(1-exp (-z))=2/z+regularCoth z := by
  let P := dslope exp (0:ℂ)
  let Q := dslope P (0:ℂ)
  have hP : AnalyticOnNhd ℂ P univ := ((differentiableOn_dslope (univ_mem (α:=ℂ))).mpr Complex.differentiable_exp.differentiableOn).analyticOnNhd isOpen_univ
  have hQ : AnalyticOnNhd ℂ Q univ := ((differentiableOn_dslope (univ_mem (α:=ℂ))).mpr hP.differentiableOn).analyticOnNhd isOpen_univ
  have hp : P 0=1 := by dsimp only [P];rw [dslope_same,Complex.deriv_exp,Complex.exp_zero]
  have h₀ : P 0≠0 := hp ▸ one_ne_zero
  have hR : AnalyticAt ℂ regularCoth 0 := analyticAt_const.sub ((analyticAt_const.mul (hQ 0 trivial)).div (hP 0 trivial) h₀)
  let M := ‖regularCoth 0‖+1
  have hM : 0<M := by dsimp only [M];positivity
  have hm : ∀ᶠ z in 𝓝 (0:ℂ),‖regularCoth z‖<M := hR.continuousAt.norm.eventually (Iio_mem_nhds (by dsimp only [M];linarith))
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp (((hP 0 trivial).continuousAt.eventually_ne h₀).and hm)
  have hs := closedBall_subset_ball (x:=(0:ℂ)) (half_lt_self hr)
  have hZ (z : ℂ) (hz : z∈closedBall 0 (r/2)) : P z≠0 ∧ ‖regularCoth z‖<M := hh (hs hz)
  refine ⟨r/2,half_pos hr,M,hM,fun z hz => analyticAt_const.sub ((analyticAt_const.mul (hQ z trivial)).div (hP z trivial) (hZ z hz).1),
    fun z hz => (hZ z hz).2.le,?_⟩
  intro z hz hn
  have h₁ : z*P z=exp z-1 := by simpa only [sub_zero,smul_eq_mul,Complex.exp_zero] using sub_smul_dslope exp 0 z
  have h₂ : z*Q z=P z-1 := by simpa only [sub_zero,smul_eq_mul,hp] using sub_smul_dslope P 0 z
  have h₃ : exp z-1≠0 := h₁ ▸ mul_ne_zero hn (hZ z hz).1
  have h₄ : exp z≠1 := sub_ne_zero.mp h₃
  change (1+exp (-z))/(1-exp (-z))=2/z+(1-2*Q z/P z)
  rw [Complex.exp_neg]
  field_simp [Complex.exp_ne_zero z,h₄,hn,(hZ z hz).1]
  linear_combination (norm := ring_nf) (2*P z-2*Q z*z)*h₁ + (2*z*P z)*h₂

theorem at_prescribed_coth {s : ℕ} {F : Family s} (hF : Admissible F) :
    ∃ r>0,∃ M>0,AnalyticOnNhd ℂ regularCoth (closedBall 0 r) ∧
      (∀ z∈closedBall 0 r,‖regularCoth z‖≤M) ∧
      ∀ k : ℕ,∀ G : ℂ,
        let D := G-((resonantParticle F.denominator k:ℕ):ℂ)*((phase F:ℂ)*I)
        D∈closedBall 0 r → D≠0 → (1+exp (-G))/(1-exp (-G))=2/D+regularCoth D := by
  obtain ⟨r,hr,M,hM,hA,hb,he⟩ := regular_coth_at_resonance
  refine ⟨r,hr,M,hM,hA,hb,?_⟩
  intro k G
  let b := ((resonantParticle F.denominator k:ℕ):ℂ)*((phase F:ℂ)*I)
  let D := G-b
  have hb : exp (-b)=1 := by rw [show -b= -((resonantParticle F.denominator k:ℕ):ℂ)*((phase F:ℂ)*I) by ring];exact prescribed_phase_exp hF k
  have hG : exp (-G)=exp (-D) := by rw [show -G= -D+(-b) by dsimp only [D];ring,Complex.exp_add,hb,mul_one]
  change D∈_ → D≠0 → _
  intro hD hD'
  rw [hG]
  exact he D hD hD'

end
end LinIsing.UISDC.Negative
