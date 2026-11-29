import IsingCommon.ISOSlitRoot
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Actual analytic dependence of a compact angular integral on its
complex coupling, using the joint holomorphic kernel. The bound for the
differentiated integrand is produced on a compact parameter-angle cylinder. -/
namespace LinIsing.ISO

noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology BigOperators

def complexAngles {n : ℕ} (a : Fin n → ℝ) : Fin n → ℂ := fun i => (a i:ℂ)

theorem complexAngles_continuous (n : ℕ) : Continuous (complexAngles (n:=n)) := by
  unfold complexAngles
  fun_prop

theorem analytic_angular_integral {n : ℕ} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (G : ℂ × (Fin n → ℂ) → ℂ)
    (hG : ∀ E∈Ω, ∀ a : Fin n → ℝ, AnalyticAt ℂ G (E,complexAngles a)) :
    AnalyticOnNhd ℂ (fun E => ∫ a in angularCube n,G (E,complexAngles a)) Ω := by
  apply DifferentiableOn.analyticOnNhd _ hΩ
  intro E hE
  let AJ := fun y : ℂ × (Fin n → ℝ) => (y.1,complexAngles y.2)
  have hAJ : Continuous AJ := continuous_fst.prodMk ((complexAngles_continuous n).comp continuous_snd)
  let J := fun (a : Fin n → ℝ) (z : ℂ) => (z,complexAngles a)
  let V : ℂ × (Fin n → ℂ) := (1,0)
  let F := fun (z : ℂ) (a : Fin n → ℝ) => G (J a z)
  let d := fun (z : ℂ) (a : Fin n → ℝ) => (fderiv ℂ G (J a z)) V
  have hFc {z : ℂ} (hz : z∈Ω) : Continuous (F z) := by
    have ha : Continuous (fun a : Fin n → ℝ => (z,complexAngles a)) := continuous_const.prodMk (complexAngles_continuous n)
    exact continuous_iff_continuousAt.mpr fun a => (hG z hz a).continuousAt.comp (f:=fun a : Fin n → ℝ => (z,complexAngles a)) ha.continuousAt
  have hdc (y : ℂ × (Fin n → ℝ)) (hy : y.1∈Ω) : ContinuousAt (fun x : ℂ × (Fin n → ℝ) => d x.1 x.2) y :=
    ((hG y.1 hy y.2).fderiv.continuousAt.comp (f:=AJ) hAJ.continuousAt).clm_apply continuousAt_const
  have hd {z : ℂ} (hz : z∈Ω) (a : Fin n → ℝ) : HasDerivAt (fun e => F e a) (d z a) z := by
    have h := (hG z hz a).differentiableAt.hasFDerivAt.comp z (hasFDerivAt_prodMk_left (𝕜:=ℂ) z (complexAngles a))
    exact h.hasDerivAt
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hE)
  let K := closedBall E (r/2)
  have hr' : 0<r/2 := half_pos hr
  have hK : K⊆Ω := (closedBall_subset_ball (by linarith : r/2<r)).trans hsub
  have hKn : K∈𝓝 E := closedBall_mem_nhds E hr'
  have hΩn : Ω∈𝓝 E := hΩ.mem_nhds hE
  let T := angularCube n
  have hT : IsCompact T := cube_compact n
  have hTC : IsCompact (K ×ˢ T) := (isCompact_closedBall E (r/2)).prod hT
  have hTn : (K ×ˢ T).Nonempty := by
    refine ⟨(E,0),mem_closedBall_self hr'.le,?_⟩
    intro i _
    simp [Real.pi_nonneg]
  obtain ⟨y,_,hy⟩ := hTC.exists_isMaxOn hTn
    (fun x hx => (hdc x (hK hx.1)).norm.continuousWithinAt)
  have hder := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume.restrict T) (F:=F) (F':=d)
    (bound:=fun _ => ‖d y.1 y.2‖) hKn
  have hmeas : ∀ᶠ z in 𝓝 E, AEStronglyMeasurable (F z) (volume.restrict T) :=
    Filter.eventually_of_mem hΩn fun z hz => (hFc hz).aestronglyMeasurable
  have hfi : Integrable (F E) (volume.restrict T) := (hFc hE).continuousOn.integrableOn_compact hT
  have hde : Continuous (d E) := continuous_iff_continuousAt.mpr fun a =>
    (hdc (E,a) hE).comp (f:=fun t : Fin n → ℝ => (E,t)) (continuous_const.prodMk continuous_id).continuousAt
  have hbound : ∀ᵐ a ∂volume.restrict T, ∀ z∈K, ‖d z a‖≤‖d y.1 y.2‖ := by
    filter_upwards [ae_restrict_mem (μ:=volume) hT.measurableSet] with a ha
    exact fun z hz => hy (show (z,a)∈K ×ˢ T from ⟨hz,ha⟩)
  have hsum := hder hmeas hfi hde.aestronglyMeasurable hbound (integrableOn_const hT.measure_ne_top)
    (Eventually.of_forall fun a z hz => hd (hK hz) a)
  exact hsum.2.differentiableAt.differentiableWithinAt

end
end LinIsing.ISO
