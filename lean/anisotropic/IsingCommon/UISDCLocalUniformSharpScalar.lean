import IsingCommon.UISDCLocalUniformRoughScalar
import IsingCommon.UISDCLocalPhysicalTaylor
import Mathlib.Analysis.Complex.Liouville

/-! Common angular and thermal Taylor estimates for the true upper arcosh germ,
including a parameter-independent lower bound on the temperature slope. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators

def complexLossMap (p : ℂ × ℂ) : ℂ × ℂ := (p.1,1-Complex.cos p.2)

theorem phase_from_complex_loss {s : ℕ} (F : Family s) (η : Fin s→ℂ) :
    physicalScalar F η = roughScalar F η ∘ complexLossMap := by
  funext p
  unfold physicalScalar edgeDispersion edgeSpectral roughScalar complexLossMap
  dsimp only [Function.comp_apply]
  congr 3
  ring

theorem scalar_family_angular_box {s : ℕ} {F : Family s} (hF : Admissible F) :
    ∃ R>0,∃ B>0,∃ a>0,∀ η∈parameterSet F,
      AnalyticOnNhd ℂ (physicalScalar F η) (ball 0 R) ∧
      (∀ x∈ball (0:ℂ × ℂ) R,‖physicalScalar F η x‖≤B) ∧
      a≤‖fderiv ℂ (physicalScalar F η) (0,0) (1,0)‖ := by
  obtain ⟨S,hS,B,hB,a,ha,H⟩ := scalar_family_rough_box hF
  have hmap (w : ℂ × ℂ) : AnalyticAt ℂ complexLossMap w :=
    analyticAt_fst.prod (analyticAt_const.sub (Complex.analyticAt_cos.comp analyticAt_snd))
  have hzero : complexLossMap (0,0)=(0,0) := by simp [complexLossMap]
  have hsmall : ∀ᶠ w : ℂ × ℂ in 𝓝 0,complexLossMap w∈ball 0 S := (hmap 0).continuousAt.eventually
    (by rw [show complexLossMap 0=0 from hzero];exact ball_mem_nhds _ hS)
  obtain ⟨R,hR,hr⟩ := Metric.mem_nhds_iff.mp hsmall
  refine ⟨R,hR,B,hB,a,ha,?_⟩
  intro η hη
  obtain ⟨hg,hb,hd⟩ := H η hη
  refine ⟨?_,?_,?_⟩
  · rw [phase_from_complex_loss]
    exact fun w hw=>(hg _ (hr hw)).comp (hmap w)
  · rw [phase_from_complex_loss]
    exact fun w hw=>hb _ (hr hw)
  · rwa [←(rough_scalar_origin hF hη).2]

theorem angular_jet_disk_estimate {g : ℂ × ℂ→ℂ} {R C : ℝ} (hR : 0<R)
    (hg : AnalyticOnNhd ℂ g (ball 0 (2*R))) (hb : ∀ z∈ball (0:ℂ × ℂ) (2*R),‖g z‖≤C)
    (k : ℕ) (w : ℂ × ℂ) (hw : w∈ball 0 R) : ‖angularJet k g w‖≤k.factorial*C/R^k := by
  have hparts : ‖w.1‖<R ∧ ‖w.2‖<R := by
    exact ⟨(norm_fst_le w).trans_lt (mem_ball_zero_iff.mp hw),(norm_snd_le w).trans_lt (mem_ball_zero_iff.mp hw)⟩
  have pair (z : ℂ) (hz : z∈closedBall w.2 R) : (w.1,z)∈ball (0:ℂ × ℂ) (2*R) := by
    rw [mem_ball_zero_iff,Prod.norm_def,max_lt_iff]
    refine ⟨by linarith only [hparts.1,hR],?_⟩
    have ht := dist_triangle z w.2 0
    simp only [dist_zero_right] at ht
    have hz' := mem_closedBall.mp hz
    linarith only [ht,hparts.2,hz']
  have hA : AnalyticOnNhd ℂ (fun z=>g (w.1,z)) (closedBall w.2 R) :=
    fun z hz=>(hg _ (pair z hz)).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR
  · exact hA.differentiableOn.diffContOnCl_ball subset_rfl
  · exact fun z hz=>hb _ (pair z (sphere_subset_closedBall hz))

end
end LinIsing.UISDC.Negative
