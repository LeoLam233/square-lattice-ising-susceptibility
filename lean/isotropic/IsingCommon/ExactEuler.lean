import IsingCommon.ExactGerm

/-! A finite-jet proof of Lagrange reversion in the particular
coordinate s = 2v/(1-v²). No formal substitution theorem is assumed. -/
namespace LinIsing.ISO.Sharp.Five
noncomputable section
open Complex Filter Set MeasureTheory Metric Asymptotics
open BoundaryJets.Appendix BoundaryJets.RadialContinuation
open IsingBulk.AnisoF002.NegativeHT.Angular
open LinIsing.UISDC.Radial.Chart
open scoped BigOperators Topology Real
variable {n m : ℕ} {x q : ℝ} {σ : Sign}
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {F : ℂ→ℂ}

def toS (z : ℂ) := 2*z/(1-z^2)
def V (z : ℂ) := 1-z^2
def H (n : ℕ) (F : ℂ→ℂ) (z : ℂ) := F z*V z^(n+1)
def G (n : ℕ) (F : ℂ→ℂ) (z : ℂ) := 2*z*F z*V z^n
def R (n : ℕ) (F : ℂ→ℂ) (z : ℂ) := F z*(1+z^2)*V z^n
def weighted (n : ℕ) (F : ℂ→ℂ) (z : ℂ) := deriv F z*V z^(n+1)

theorem toS_zero : toS 0=0 := by simp [toS]
theorem v_an (z : ℂ) : AnalyticAt ℂ V z := analyticAt_const.sub (analyticAt_id.pow 2)
theorem s_an : AnalyticAt ℂ toS 0 :=
  (analyticAt_const.mul analyticAt_id).div (v_an _) (by simp)

theorem R_an (h : AnalyticAt ℂ F 0) (n : ℕ) : AnalyticAt ℂ (R n F) 0 :=
  (h.mul (analyticAt_const.add (analyticAt_id.pow 2))).mul ((v_an _).pow n)

theorem prod_z (h : AnalyticAt ℂ F 0) (n : ℕ) :
    iteratedDeriv (n+1) (fun z : ℂ=>z*F z) 0 =
      ((n+1:ℕ):ℂ)*iteratedDeriv n F 0 := by
  rw [iteratedDeriv_fun_mul (f:=fun z : ℂ=>z) (g:=F) analyticAt_id.contDiffAt h.contDiffAt]
  rw [Finset.sum_eq_single 1]
  · simp [iteratedDeriv_fun_id_zero]
  · intro i _ hi
    rw [iteratedDeriv_fun_id_zero,ite_eq_right hi,mul_zero,zero_mul]
  · intro h
    simp at h

theorem weight_split (h : AnalyticAt ℂ F 0) (n : ℕ) :
    weighted n F =ᶠ[𝓝 0] fun z=>deriv (H n F) z + ((n+1:ℕ):ℂ)*G n F z := by
  filter_upwards [h.eventually_analyticAt] with z hz
  have hv : HasDerivAt V (-2*z) z := by
    convert! (((hasDerivAt_id' z).pow 2).const_sub 1) using 1
    norm_num
  have e := (hz.differentiableAt.hasDerivAt.mul (hv.pow (n+1))).deriv
  change deriv (H n F) z = _ at e
  rw [weighted,e,G,Nat.add_sub_cancel,Pi.pow_apply]
  ring

theorem weight_jet (h : AnalyticAt ℂ F 0) (n : ℕ) :
    iteratedDeriv n (weighted n F) 0=iteratedDeriv (n+1) (R n F) 0 := by
  have hh : AnalyticAt ℂ (H n F) 0 := h.mul ((v_an _).pow _)
  have hg : AnalyticAt ℂ (G n F) 0 :=
    ((analyticAt_const.mul analyticAt_id).mul h).mul ((v_an _).pow _)
  have e : R n F = fun z=>H n F z+z*G n F z := by
    funext z;rw [R,H,G,pow_succ];unfold V;ring
  rw [(weight_split h n).iteratedDeriv_eq n,
    iteratedDeriv_fun_add (f:=deriv (H n F)) (g:=fun z=>((n+1:ℕ):ℂ)*G n F z)
      hh.deriv.contDiffAt (analyticAt_const.mul hg).contDiffAt,
    iteratedDeriv_const_mul_field,←iteratedDeriv_succ',e,
    iteratedDeriv_fun_add (f:=H n F) (g:=fun z=>z*G n F z)
      hh.contDiffAt (analyticAt_id.mul hg).contDiffAt,prod_z hg]

theorem constant_R (a : ℂ) (n : ℕ) :
    iteratedDeriv (n+1) (R n (fun _=>a)) 0=0 := by
  rw [←weight_jet analyticAt_const n]
  rw [show weighted n (fun _=>a)=fun _=>0 by funext z;simp [weighted]]
  simp

end
end LinIsing.ISO.Sharp.Five

