import IsingCommon.ExactGerm

/-! Subtracting the explicit primitive leaves a bounded top derivative
and does not change any lower trace. -/
namespace LinIsing.ISO.Sharp
noncomputable section
open Complex Filter Set MeasureTheory Metric Asymptotics
open BoundaryJets.Appendix BoundaryJets.RadialContinuation
open IsingBulk.AnisoF002.NegativeHT.Angular
open LinIsing.UISDC.Radial.Chart
open scoped BigOperators Topology Real
variable {n m : ℕ} {x q : ℝ} {σ : Sign}
set_option maxHeartbeats 1000000
variable {S U : Set ℂ} {F G α φ : ℂ → ℂ} {A : ℂ} {k j : ℕ}
set_option backward.isDefEq.respectTransparency false


def regularPart (F : ℂ → ℂ) (k : ℕ) (A z : ℂ) :=
  F z - complexLogMonomial k ((k.factorial:ℂ)*A) z

theorem regular_formula (F : ℂ → ℂ) (k : ℕ) (A z : ℂ) :
    regularPart F k A z=F z-A*z^k*Complex.log z := by
  have hk : (k.factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [regularPart,complexLogMonomial]
  field_simp

theorem regular_analytic_at (hg : LogGerm S F k A) (hs : S⊆slitPlane) :
    ∀ᶠ z in 𝓝[S] 0,AnalyticAt ℂ (regularPart F k A) z := by
  filter_upwards [hg.analytic,self_mem_nhdsWithin] with z hz hu
  exact hz.sub (complexLogMonomial_analyticAt _ _ (hs hu))

theorem monomial_lower (A : ℂ) (hj : j<k) (hs : S⊆slitPlane) :
    Tendsto (iteratedDeriv j (complexLogMonomial k A)) (𝓝[S] 0) (𝓝 0) := by
  have h := (log_lower (analyticAt_const (v:=(1:ℂ))) k j hj A).mono_left
    (nhdsWithin_mono 0 hs)
  simpa only [one_mul] using h

theorem regular_lower (hg : LogGerm S F k A) (hs : S⊆slitPlane) (hj : j<k)
    {L : ℂ} (hl : Tendsto (iteratedDeriv j F) (𝓝[S] 0) (𝓝 L)) :
    Tendsto (iteratedDeriv j (regularPart F k A)) (𝓝[S] 0) (𝓝 L) := by
  have h := hl.sub (monomial_lower ((k.factorial:ℂ)*A) hj hs)
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [hg.analytic,self_mem_nhdsWithin] with z hz hu
  unfold regularPart
  rw [iteratedDeriv_fun_sub hz.contDiffAt
    (complexLogMonomial_analyticAt k ((k.factorial:ℂ)*A) (hs hu)).contDiffAt]

theorem regular_bound (hg : LogGerm S F k A) (hs : S⊆slitPlane) :
    ∃ M : ℝ,0≤M ∧ ∀ᶠ z in 𝓝[S] 0,‖iteratedDeriv k (regularPart F k A) z‖≤M := by
  let C := (k.factorial:ℂ)*A
  obtain ⟨L,hL⟩ := hg.top
  refine ⟨|L|+‖C‖*(π+‖(harmonic k:ℂ)‖),by positivity,?_⟩
  filter_upwards [hg.analytic,hL,self_mem_nhdsWithin] with z hz hLz hu
  have he : iteratedDeriv k (complexLogMonomial k C) z =
      C*(Complex.log z+(harmonic k:ℂ)) := by
    simpa using iteratedDeriv_complexLogMonomial k k le_rfl C (hs hu)
  have hb : ‖(z.arg:ℂ)*I+(harmonic k:ℂ)‖≤π+‖(harmonic k:ℂ)‖ := by
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs]
    exact add_le_add (abs_arg_le_pi z) le_rfl
  unfold regularPart
  rw [iteratedDeriv_fun_sub hz.contDiffAt
    (complexLogMonomial_analyticAt k C (hs hu)).contDiffAt,he]
  rw [show iteratedDeriv k F z-C*(Complex.log z+(harmonic k:ℂ)) =
      (iteratedDeriv k F z-C*(Real.log ‖z‖:ℂ))-C*((z.arg:ℂ)*I+(harmonic k:ℂ)) by
      rw [Complex.log];ring]
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  exact add_le_add (hLz.trans (le_abs_self _)) (mul_le_mul_of_nonneg_left hb (norm_nonneg _))

end
end LinIsing.ISO.Sharp

