import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Iterated scalar Cauchy estimates in arbitrary specified coordinate
directions. Each step is the derivative of the original holomorphic family. -/
namespace LinIsing.UISDC.Noncollinear
noncomputable section
open Set Metric Filter Complex
open scoped Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

def directionalJets : List X → (X→ℂ) → X→ℂ
  | [],f => f
  | v::I,f => fun x=>fderiv ℂ (directionalJets I f) x v

theorem jets_analytic {f : X→ℂ} {x : X} (hf : AnalyticAt ℂ f x) (I : List X) :
    AnalyticAt ℂ (directionalJets I f) x := by
  induction I with
  | nil => exact hf
  | cons v I ih =>
    exact ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp (f:=fderiv ℂ (directionalJets I f)) ih.fderiv

def cauchyCost : ℕ→ℝ→ℝ
  | 0,_ => 1
  | n+1,r => cauchyCost n (r/2)/(r/2)

theorem cauchyCost_pos (n : ℕ) {r : ℝ} (h : 0<r) : 0<cauchyCost n r := by
  induction n generalizing r with
  | zero => exact zero_lt_one
  | succ n ih => exact div_pos (ih (half_pos h)) (half_pos h)

theorem directional_cauchy {f : X→ℂ} (I : List X) (hI : ∀ v∈I,‖v‖≤1)
    {x : X} {r M : ℝ} (hr : 0<r) (hf : AnalyticOnNhd ℂ f (closedBall x r))
    (hb : ∀ y∈closedBall x r,‖f y‖≤M) :
    ‖directionalJets I f x‖≤cauchyCost I.length r*M := by
  induction I generalizing x r with
  | nil => simpa [directionalJets,cauchyCost] using hb x (mem_closedBall_self hr.le)
  | cons v I ih =>
    have hv : ‖v‖≤1 := hI v List.mem_cons_self
    have hI' : ∀ w∈I,‖w‖≤1 := fun w hw=>hI w (List.mem_cons_of_mem v hw)
    let p := fun z : ℂ=>x+z•v
    let g := directionalJets I f
    have hp (z : ℂ) : HasDerivAt p v z := by simpa [p] using (((hasDerivAt_id z).smul_const v).const_add x)
    have hp₀ : p 0=x := by simp [p]
    have hn (z : ℂ) (hz : z∈closedBall 0 (r/2)) : dist (p z) x≤r/2 := by
      have h := mem_closedBall_iff_norm.mp hz
      rw [sub_zero] at h
      simpa [p,dist_eq_norm,norm_smul] using (mul_le_mul_of_nonneg_left hv (norm_nonneg z)).trans (by simpa using h)
    have hsub {z : ℂ} (hz : z∈closedBall 0 (r/2)) : closedBall (p z) (r/2)⊆closedBall x r :=
      closedBall_subset_closedBall' (by linarith only [hn z hz])
    have hdiff : DiffContOnCl ℂ (g ∘ p) (ball 0 (r/2)) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ (half_pos hr).ne']
      intro z hz
      exact ((jets_analytic (hf _ (hsub hz (mem_closedBall_self (half_pos hr).le))) I).differentiableAt.comp z (hp z).differentiableAt).differentiableWithinAt
    have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (f:=g ∘ p) (half_pos hr) hdiff
      (fun z hz=>ih hI' (half_pos hr) (hf.mono (hsub (sphere_subset_closedBall hz)))
        (fun y hy=>hb y (hsub (sphere_subset_closedBall hz) hy)))
    have he := ((jets_analytic (hf x (mem_closedBall_self hr.le)) I).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hp 0) hp₀.symm).deriv
    change deriv (g ∘ p) 0 = fderiv ℂ g x v at he
    rw [he] at h
    exact h.trans_eq (by simp only [List.length_cons,cauchyCost];ring)

end
end LinIsing.UISDC.Noncollinear
