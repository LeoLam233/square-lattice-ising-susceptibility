import IsingCommon.ExactGerm

/-! Centered odd-width smoothing of Fourier oscillations. The half-step
difference telescopes, so there is no unreported complex phase. -/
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


def osc (θ x : ℝ) := Complex.exp (((x*θ:ℝ):ℂ)*I)
def avg (h : ℕ) (f : ℝ → ℂ) (x : ℝ) :=
  (∑ j∈Finset.range (2*h+1), f (x+j-h)) / (((2*h+1:ℕ):ℝ):ℂ)
def multiplier (h : ℕ) (θ : ℝ) :=
  Real.sin (((2*h+1:ℕ):ℝ)*θ/2)/(((2*h+1:ℕ):ℝ)*Real.sin (θ/2))

theorem half_step (x θ d : ℝ) :
    osc θ (x+d)-osc θ (x-d)=osc θ x*(2*I)*(Real.sin (d*θ):ℂ) := by
  have e : osc θ (x+d)=osc θ x*Complex.exp (((d*θ:ℝ):ℂ)*I) := by
    unfold osc;rw [←Complex.exp_add];congr 1;push_cast;ring
  have f : osc θ (x-d)=osc θ x*Complex.exp (-((d*θ:ℝ):ℂ)*I) := by
    unfold osc;rw [←Complex.exp_add];congr 1;push_cast;ring
  rw [e,f,←Complex.cos_add_sin_I,←Complex.cos_sub_sin_I,Complex.ofReal_sin]
  ring

theorem window_identity (h : ℕ) (x θ : ℝ) :
    (∑ j∈Finset.range (2*h+1),osc θ (x+j-h))*(Real.sin (θ/2):ℂ) =
      osc θ x*(Real.sin (((2*h+1:ℕ):ℝ)*θ/2):ℂ) := by
  let V := fun j:ℕ=>osc θ (x+j-h-1/2)
  have e (j : ℕ) : V (j+1)-V j =
      osc θ (x+j-h)*(Real.sin (θ/2):ℂ)*(2*I) := by
    dsimp [V]
    rw [show x+((j+1:ℕ):ℝ)-h-1/2=x+j-h+1/2 by push_cast;ring,
      half_step,show (1/2:ℝ)*θ=θ/2 by ring]
    ring
  have ht := Finset.sum_range_sub V (2*h+1)
  simp only [e,←Finset.sum_mul] at ht
  have hr : V (2*h+1)-V 0=osc θ x*(Real.sin (((2*h+1:ℕ):ℝ)*θ/2):ℂ)*(2*I) := by
    dsimp [V]
    rw [show x+((2*h+1:ℕ):ℝ)-h-1/2=x+((2*h+1:ℕ):ℝ)/2 by push_cast;ring,
      show x+(0:ℕ)-h-1/2=x-((2*h+1:ℕ):ℝ)/2 by push_cast;ring,half_step,
      show (((2*h+1:ℕ):ℝ)/2)*θ=((2*h+1:ℕ):ℝ)*θ/2 by ring]
    ring
  exact mul_right_cancel₀ (mul_ne_zero (two_ne_zero (α:=ℂ)) I_ne_zero) (ht.trans hr)

theorem response (h : ℕ) (x θ : ℝ) (hs : Real.sin (θ/2)≠0) :
    avg h (osc θ) x=(multiplier h θ:ℂ)*osc θ x := by
  rw [avg,multiplier,ofReal_div,ofReal_mul]
  have hw : (((2*h+1:ℕ):ℝ):ℂ)≠0 := by exact_mod_cast Nat.succ_ne_zero (2*h)
  have hs' := ofReal_ne_zero.mpr hs
  field_simp
  exact (window_identity h x θ).trans (mul_comm _ _)

theorem repeated_response (h r : ℕ) (θ : ℝ) (hs : Real.sin (θ/2)≠0) :
    (avg h)^[r] (osc θ)=fun x=>(multiplier h θ:ℂ)^r * osc θ x := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply',ih]
    funext x
    have he (A : ℂ) : avg h (fun y=>A*osc θ y) x=A*avg h (osc θ) x := by
      rw [avg,avg,←Finset.mul_sum,mul_div_assoc]
    rw [he,response h x θ hs,pow_succ,mul_assoc]

end
end LinIsing.ISO.Sharp.Five

