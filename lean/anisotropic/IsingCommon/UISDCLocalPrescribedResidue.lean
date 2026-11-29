import IsingCommon.UISDCLocalPoleCoefficient

/-! Center of every sufficiently large prescribed positive odd multiple:
actual simple Laurent pole, its positive residue, and the opposite sign
of the Taylor coefficient on every positively oriented interior circle. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open scoped Topology Interval

def centerAngles (n : ℕ) : Fin n→ℂ := fun _ => ((Real.pi/(n:ℝ):ℝ):ℂ)
def fullCenterGamma {s : ℕ} (F : Family s) (η : Fin s→ℂ) (n : ℕ) (z : ℂ) :=
  edgeGamma (phase F) (fun z => F.chart z η) z (centerAngles n)
def fullCenterDensity {s : ℕ} (F : Family s) (η : Fin s→ℂ) (n : ℕ) (z : ℂ) :=
  edgeDividedWeight (phase F) (fun z => F.chart z η) (chosenLog F.logSheet (F.chart z η)) z (centerAngles n)

theorem residue_constant_ne_zero {s : ℕ} {F : Family s} (hF : Admissible F) (η : Fin s→ℂ) {n : ℕ} (hn : 0<n) :
    residueConstant F η n≠0 := by
  have hsin : (Real.sin (phase F):ℂ)≠0 := ofReal_ne_zero.mpr (admissible_sine_pos hF).ne'
  have hπ : (Real.pi:ℂ)≠0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hn' : (n:ℂ)≠0 := by exact_mod_cast hn.ne'
  have hfac : (n.factorial:ℂ)≠0 := by exact_mod_cast n.factorial_ne_zero
  unfold residueConstant
  exact div_ne_zero (mul_ne_zero (by norm_num) (exp_ne_zero _)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hn' hfac) (pow_ne_zero _ (mul_ne_zero (by norm_num) hπ))) (pow_ne_zero _ (by norm_num))) (pow_ne_zero _ hsin))

theorem prescribed_actual_pole {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ} (hη : η∈parameterSet F) :
    ∀ᶠ k : ℕ in atTop,
      let n := resonantParticle F.denominator k
      let t : ℂ := tau n
      let G := fullCenterGamma F η n
      let H := fullCenterDensity F η n
      exp (-G t)=1 ∧ deriv G t≠0 ∧
      ∃ A : ℂ→ℂ,AnalyticAt ℂ A t ∧ A t≠0 ∧
        A t=2*H t/deriv G t ∧ A t= -residueConstant F η n ∧
        (∀ᶠ z in 𝓝[≠] t,cothWeight G H z=A z/(z-t)) ∧
        Tendsto (fun z => (z-t)*cothWeight G H z) (𝓝[≠] t) (𝓝 (2*H t/deriv G t)) ∧
        ∀ j : ℕ, ∀ r : ℝ,0<r → r<‖t‖ →
          (2*(Real.pi:ℂ)*I)⁻¹*(∮ z in C(0,r),(1/z^(j+1))*(A t/(z-t)))=residueConstant F η n/t^(j+1) := by
  have htop := resonantParticle_tendsto (by have hp := hF.1;omega : 0<F.denominator)
  filter_upwards [htop.eventually (physical_center_residue hF hη),htop.eventually (actual_center_analytic hF hη),
    htop.eventually (physical_center_jets hF),htop.eventually (eventually_ge_atTop (1:ℕ))] with k hρ ha hj hn
  let n := resonantParticle F.denominator k
  let t : ℂ := tau n
  let G := fullCenterGamma F η n
  let H := fullCenterDensity F η n
  have ho := resonant_odd hF.2.1 k
  have hn₀ : 0<n := hn
  have hval : (-2)*H t/deriv G t=residueConstant F η n := hρ ho
  have hne := residue_constant_ne_zero hF η hn₀
  have hD : deriv G t≠0 := by intro he;rw [he,div_zero] at hval;exact hne hval.symm
  have hH : H t≠0 := by intro he;rw [he,mul_zero,zero_div] at hval;exact hne hval.symm
  have ht : G t=(n:ℂ)*((phase F:ℂ)*I) := by
    change (∑ _ : Fin n,edgeDispersion (phase F) (fun z => F.chart z η) t ((Real.pi/(n:ℝ):ℝ):ℂ))=_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact congrArg (fun a : ℂ => (n:ℂ)*a) (hj η hη).1
  have hres : exp (-G t)=1 := by rw [ht,←neg_mul];exact prescribed_phase_exp hF k
  obtain ⟨A,hA,ha',hA0,hrepr,hlim⟩ := simple_coth_pole (G:=G) (H:=H) (t:=t) ha.1 ha.2 hres hD hH
  have hsgn : A t= -residueConstant F η n := by rw [ha',←hval];ring
  refine ⟨hres,hD,A,hA,hA0,ha',hsgn,hrepr,hlim,?_⟩
  intro j r hr hrt
  rw [oriented_pole_coefficient (A t) hr hrt j,hsgn,neg_neg]

end
end LinIsing.UISDC.Negative
