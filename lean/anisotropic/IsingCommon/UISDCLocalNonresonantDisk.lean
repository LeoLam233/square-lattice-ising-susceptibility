import IsingCommon.UISDCLocalSmallField
import IsingCommon.UISDCLocalPhaseDistance
import IsingCommon.UISDCLocalFarConfigurations
import IsingCommon.UISDCLocalRegularCoth

/-! At particle orders not divisible by the reduced denominator the
entire small-configuration contribution stays holomorphic on a c/n disk. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators

theorem lattice_phase_unit {s : ℕ} (F : Family s) (n : ℕ) : ‖exp (latticePhase F n)‖=1 := by
  simp [latticePhase,Complex.norm_exp,Complex.mul_re,Complex.mul_im]

theorem actual_nonresonant_kernel {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ} (hη : η∈parameterSet F) :
    ∃ σ>0,∃ a>0,∃ A>0,∃ κ>0,∃ C>0,∀ n : ℕ,0<n → ¬F.denominator∣n →
      ∀ q : Fin n→ℝ,(∀ i,|q i|≤Real.pi) → (∑ i,q i^2)<σ →
      let B := fun z => F.chart z η
      let G := fun z => edgeGamma (phase F) B z (fun i => (q i:ℂ))
      let H := fun z => edgeWeight (phase F) B (chosenLog F.logSheet (B z)) z (fun i => (q i:ℂ))
      AnalyticOnNhd ℂ (cothWeight G H) (closedBall 0 (a/(n:ℝ))) ∧
        ∀ z∈closedBall 0 (a/(n:ℝ)),‖cothWeight G H z‖≤C*(A^n*Real.exp (-κ*(n:ℝ)^2)) := by
  obtain ⟨b,hb,hphase⟩ := actual_nonresonant_phase_data hF
  have hne : ∀ᶠ D : ℂ in 𝓝 0,‖exp (-D)-1‖<b/2 := by
    have hc : Continuous (fun D : ℂ => ‖exp (-D)-1‖) := ((Complex.continuous_exp.comp continuous_neg).sub continuous_const).norm
    exact hc.continuousAt.eventually (Iio_mem_nhds (by simp only [neg_zero,Complex.exp_zero,sub_self,norm_zero];exact half_pos hb))
  obtain ⟨d,hd,hd'⟩ := Metric.mem_nhds_iff.mp hne
  obtain ⟨a,ha,σ,hσ,hg⟩ := small_field_uniform_disk hF hη (half_pos hd)
  obtain ⟨r,hr,A,hA,κ,hκ,hH⟩ := physical_negative_gaussian hF (K:={η}) isCompact_singleton (singleton_subset_iff.mpr hη)
  let C := 1+4/b
  have hC : 0<C := by dsimp only [C];positivity
  refine ⟨σ,hσ,min a r,lt_min ha hr,A,hA,κ,hκ,C,hC,?_⟩
  intro n hn hdiv q hq hcut
  let B := fun z => F.chart z η
  let G := fun z => edgeGamma (phase F) B z (fun i => (q i:ℂ))
  let H := fun z => edgeWeight (phase F) B (chosenLog F.logSheet (B z)) z (fun i => (q i:ℂ))
  let D := fun z => G z+latticePhase F n
  let u := exp (latticePhase F n)
  have hN : (1:ℝ)≤n := by exact_mod_cast hn
  have hp : 0<(n:ℝ) := zero_lt_one.trans_le hN
  have h₁ := closedBall_subset_closedBall (x:=(0:ℂ)) (div_le_div_of_nonneg_right (min_le_left a r) hp.le)
  have h₂ := closedBall_subset_closedBall (x:=(0:ℂ)) ((div_le_self (lt_min ha hr).le hN).trans (min_le_right a r))
  obtain ⟨hga,hgb⟩ := hg n hn q hcut
  obtain ⟨hha,hhb⟩ := hH η (mem_singleton _) n q hq
  have hX (z : ℂ) : exp (-G z)=u*exp (-D z) := by
    rw [←Complex.exp_add]
    congr 1
    dsimp only [D]
    ring
  have hco (z : ℂ) (hz : z∈closedBall 0 (min a r/(n:ℝ))) :
      1-exp (-G z)≠0 ∧ ‖(1+exp (-G z))/(1-exp (-G z))‖≤C := by
    have hD : D z∈ball 0 d := by rw [mem_ball,dist_zero_right];exact (hgb z (h₁ hz)).trans_lt (half_lt_self hd)
    have h := perturbed_lattice_denominator hb (lattice_phase_unit F n) (hphase n hdiv).2 (hd' hD).le
    rw [←hX z] at h
    exact h.2
  constructor
  · intro z hz
    have he : AnalyticAt ℂ (fun w => exp (-G w)) z := (hga z (h₁ hz)).neg.cexp
    exact ((analyticAt_const.add he).div (analyticAt_const.sub he) (hco z hz).1).mul (hha z (h₂ hz))
  · intro z hz
    change ‖((1+exp (-G z))/(1-exp (-G z)))*H z‖≤_
    rw [norm_mul]
    exact mul_le_mul (hco z hz).2 (hhb z (h₂ hz)) (norm_nonneg _) hC.le

end
end LinIsing.UISDC.Negative
