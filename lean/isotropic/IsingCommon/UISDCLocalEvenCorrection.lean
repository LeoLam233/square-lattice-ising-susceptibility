import IsingCommon.UISDCLocalSphereDescent
import IsingCommon.UISDCLocalMidpointArithmetic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! Even analytic germs at the negative winding give convergent
power series in the inverse square particle variable. The logarithms
are local logarithms normalized to zero at the unit value. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter MeasureTheory Metric Complex
open scoped Topology

theorem descend_even_germ {f : ℂ→ℂ} (hf : AnalyticAt ℂ f 0)
    (heven : ∀ᶠ t in 𝓝 (0:ℂ), f (-t)=f t) :
    ∃ g : ℂ→ℂ, AnalyticAt ℂ g 0 ∧ g 0=f 0 ∧ ∀ᶠ t in 𝓝 (0:ℂ),g (t^2)=f t := by
  obtain ⟨r,hr,hrf⟩ := Metric.eventually_nhds_iff.mp hf.eventually_analyticAt
  let R := r/2
  have hR : 0<R := half_pos hr
  let H : ℂ × (ℂ × ℂ) → ℂ := fun z => f z.2.2
  let a : Fin 1→ℂ := fun _ => 0
  have hH (i : Fin 1) (z w : ℂ) (_hz : ‖z‖≤R) (hw : ‖w‖≤R) :
      AnalyticAt ℂ H (a i,(z,w)) := by
    have hdist : dist w 0<r := by rw [dist_zero_right];dsimp only [R] at hw;linarith
    exact (hrf hdist).comp (f:=fun x : ℂ × (ℂ × ℂ) => x.2.2) (analyticAt_snd.comp analyticAt_snd)
  obtain ⟨G,hG,hv⟩ := ResolventAverage.joint_angular_square_average
    (X:=Fin 1) (E:=ℂ) (H:=H) (g:=a) (Measure.dirac (0:Fin 1)) hR continuous_const hH
  let g := fun u : ℂ => G (0,u)
  have hg : AnalyticAt ℂ g 0 := hG.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hnear : ∀ᶠ t in 𝓝 (0:ℂ),g (t^2)=f t := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) hR,heven] with t ht he
    have h := hv 0 t (by simpa using hR) (by simpa using ht)
    change g (t^2)=_
    simpa [g,H,a,he,←two_mul] using h
  exact ⟨g,hg,by simpa using hnear.self_of_nhds,hnear⟩

theorem logarithm_even_germ {f : ℂ→ℂ} (hf : AnalyticAt ℂ f 0) (hf0 : f 0=1)
    (heven : ∀ᶠ t in 𝓝 (0:ℂ),f (-t)=f t) :
    ∃ g : ℂ→ℂ, AnalyticAt ℂ g 0 ∧ g 0=0 ∧
      ∀ᶠ t in 𝓝 (0:ℂ),g (t^2)=Complex.log (f t) := by
  have hsl : f 0∈Complex.slitPlane := by rw [hf0];exact Complex.one_mem_slitPlane
  obtain ⟨g,hg,hg0,h⟩ := descend_even_germ (hf.clog hsl)
    (heven.mono (fun z hz => congrArg Complex.log hz))
  exact ⟨g,hg,by simpa [hf0] using hg0,h⟩

def windingSinc (z : ℂ) : ℂ := dslope Complex.sin 0 z

theorem windingSinc_zero : windingSinc 0=1 := by
  rw [windingSinc,dslope_same,Complex.deriv_sin,Complex.cos_zero]

theorem windingSinc_analytic : AnalyticAt ℂ windingSinc 0 :=
  IsingBulk.Anisotropic.NegativeNormalForm.analyticAt_dslope_center Complex.analyticAt_sin

theorem windingSinc_formula {z : ℂ} (hz : z≠0) : windingSinc z=Complex.sin z/z := by
  rw [windingSinc,dslope_of_ne _ hz,slope_def_field,sub_zero,Complex.sin_zero,sub_zero]

theorem windingSinc_even (z : ℂ) : windingSinc (-z)=windingSinc z := by
  by_cases h : z=0
  · simp [h]
  rw [windingSinc_formula (neg_ne_zero.mpr h),windingSinc_formula h,Complex.sin_neg,neg_div_neg_eq]

end
end LinIsing.UISDC.Negative
