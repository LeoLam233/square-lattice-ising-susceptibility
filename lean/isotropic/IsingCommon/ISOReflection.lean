import IsingCommon.ISOReflectedTorus

/-! Equation (4), ISO 225–229, by simultaneous translation of all
actual constrained angles by π and negation of the physical transfer roots. -/
namespace LinIsing.ISO

noncomputable section
open Set MeasureTheory
open scoped Topology BigOperators

theorem pairSquared_neg_all (u v z w : ℂ) : pairSquared (-u) (-v) (-z) (-w)=pairSquared u v z w := by
  unfold pairSquared
  rw [neg_mul_neg,neg_mul_neg,show -z- -w= -(z-w) by ring]
  ring

theorem oneBody_neg (u : ℂ) : oneBody (-u)= -oneBody u := by unfold oneBody; ring

theorem reflected_constrained_density {m : ℕ} {E : ℂ} (hE : E∈slitEnergySet) {v : Fin m → ℂ} (hv : unitTuple v) :
    constrainedCircleDensity .plus (-E) (-v)=(-1:ℂ)^(m+1)*constrainedCircleDensity (parityCharacter (m+1)) E v := by
  let σ := parityCharacter (m+1)
  let z := constrainedPoints σ v
  let u := fun i => annulusRoot E (z i)
  have hz : constrainedPoints .plus (-v)= -z := constrainedPoints_shift v
  have hu (i) : annulusRoot (-E) (-z i)= -u i := unit_root_neg hE (constrainedPoints_unit hv σ i)
  unfold constrainedCircleDensity
  change ((1+signValue .plus*∏ i,annulusRoot (-E) (constrainedPoints .plus (-v) i))/(1-signValue .plus*∏ i,annulusRoot (-E) (constrainedPoints .plus (-v) i))) *
    pairProduct (fun i j => pairSquared (annulusRoot (-E) (constrainedPoints .plus (-v) i)) (annulusRoot (-E) (constrainedPoints .plus (-v) j)) (constrainedPoints .plus (-v) i) (constrainedPoints .plus (-v) j)) *
    (∏ i,oneBody (annulusRoot (-E) (constrainedPoints .plus (-v) i))) =
    (-1:ℂ)^(m+1) * (((1+signValue σ*∏ i,u i)/(1-signValue σ*∏ i,u i)) *
      pairProduct (fun i j => pairSquared (u i) (u j) (z i) (z j)) * ∏ i,oneBody (u i))
  rw [hz]
  simp only [Pi.neg_apply,hu,pairSquared_neg_all,oneBody_neg,Finset.prod_neg,Finset.card_univ,Fintype.card_fin,
    show signValue .plus=1 by rfl,one_mul,show signValue σ=(-1:ℂ)^(m+1) from parityCharacter_value _]
  ring

theorem particle_reflection (n : ℕ) {E : ℂ} (hE : E∈slitEnergySet) :
    particleCoefficient .plus n (-E)=(-1:ℂ)^n*particleCoefficient (parityCharacter n) n E := by
  cases n with
  | zero => simp [particleCoefficient]
  | succ m =>
    have hEn : -E∈slitEnergySet := by simpa only [slitEnergySet,mem_ofPred_eq,Complex.neg_im,neg_ne_zero,Complex.neg_re,abs_neg] using hE
    rw [particle_as_constrained_torus,particle_as_constrained_torus]
    have hshift := torusMean_pi_shift (constrainedCircleDensity (m:=m) .plus (-E)) (fun _ h => constrainedCircleDensity_continuous .plus hEn h)
    rw [←hshift]
    have href := torusMean_congr (r:=1) (by norm_num) (n:=m) (fun z hz => reflected_constrained_density hE (v:=z) hz)
    rw [href]
    unfold torusMean
    rw [integral_const_mul]
    ring

end
end LinIsing.ISO
