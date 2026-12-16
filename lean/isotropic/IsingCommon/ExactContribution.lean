import IsingCommon.ExactLagrange
import IsingCommon.ExactStar
import IsingCommon.UISDCLocalPoleCoefficient

/-! Exact coefficient extraction: the model term contributes B to
every U_m, not merely to a limit. -/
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


def singularTerm (B s : ℂ) :=
  B*(1-s/sStar)^11*Complex.log (1-s/sStar)

def U (m : ℕ) (F : ℂ→ℂ) :=
  coeff F m*sStar^m*(m.descFactorial 12:ℂ)/((11).factorial:ℂ)

theorem pole_jet (A : ℂ) (u : ℕ) :
    iteratedDeriv (u+12) (complexLogMonomial 11 A) 1 =
      (-1:ℂ)^u*(u.factorial:ℂ)*A := by
  have e : iteratedDeriv 12 (complexLogMonomial 11 A) =ᶠ[𝓝 1]
      fun w=>A/(w-0) := by
    filter_upwards [isOpen_slitPlane.mem_nhds (show (1:ℂ)∈slitPlane from Or.inl (by simp))] with w hw
    rw [sub_zero]
    exact complexLogMonomial_pole 11 A hw
  have e' : iteratedDeriv (u+12) (complexLogMonomial 11 A)=
       iteratedDeriv u (iteratedDeriv 12 (complexLogMonomial 11 A)) := by
    simp only [iteratedDeriv_eq_iterate,Function.iterate_add_apply]
  rw [e',e.iteratedDeriv_eq u,UISDC.Negative.pole_derivative _ _ _ _ one_ne_zero,
    sub_zero,one_pow,div_one]

theorem model_jet (B : ℂ) (u : ℕ) :
    iteratedDeriv (u+12) (singularTerm B) 0 =
      (sStar⁻¹)^(u+12)*(u.factorial:ℂ)*((11).factorial:ℂ)*B := by
  let A := ((11).factorial:ℂ)*B
  let F := fun w=>complexLogMonomial 11 A (1+w)
  have e : singularTerm B=fun s=>F ((-sStar⁻¹)*s) := by
    funext s
    unfold singularTerm F A complexLogMonomial
    have h : ((11).factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero 11
    rw [show 1+-sStar⁻¹*s=1-s/sStar by ring]
    field_simp
  have h : (-sStar⁻¹)^(u+12)*(-1:ℂ)^u=(sStar⁻¹)^(u+12) := by
    rw [pow_add,pow_add,mul_right_comm,←mul_pow,neg_mul_neg,mul_one,Even.neg_pow (by decide : Even 12)]
  rw [e,iteratedDeriv_mul_arg (u+12) F (-sStar⁻¹),mul_zero]
  unfold F
  simp only [iteratedDeriv_comp_const_add,add_zero,pole_jet]
  rw [←mul_assoc,←mul_assoc,←mul_assoc,h]

theorem model_exact (m : ℕ) (hm : 11<m) (B : ℂ) : U m (singularTerm B)=B := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show 12≤m by omega)
  rw [Nat.add_comm 12]
  have e : (u.factorial:ℂ)*((u+12).descFactorial 12:ℂ)=((u+12).factorial:ℂ) := by
    exact_mod_cast (by simpa only [Nat.add_sub_cancel] using
      Nat.factorial_mul_descFactorial (show 12≤u+12 by omega) :
        u.factorial*(u+12).descFactorial 12=(u+12).factorial)
  have h1 : ((11).factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero 11
  have h2 : ((u+12).factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero (u+12)
  rw [U,coeff,model_jet,inv_pow]
  have hs := star_ne
  field_simp
  linear_combination B*e

end
end LinIsing.ISO.Sharp.Five

