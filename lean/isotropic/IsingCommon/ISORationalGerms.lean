import IsingCommon.ISORationalCoefficients

/-! The cleared and rational-coefficient descriptions of differential
algebraicity are equivalent at every analytic germ; no regularity of
the rational coefficients at the base point is required. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex MvPolynomial
open scoped Topology BigOperators

def splitIndependentVariable {r : ℕ} : MvPolynomial (Fin (r+2)) ℂ →+* MvPolynomial (Fin (r+1)) (Polynomial ℂ) :=
  eval₂Hom (C.comp Polynomial.C) (Fin.cons (C Polynomial.X) X)

theorem split_independent_evaluation {r : ℕ} (P : MvPolynomial (Fin (r+2)) ℂ) (z : ℂ) (v : Fin (r+1) → ℂ) :
    eval₂Hom (Polynomial.evalRingHom z) v (splitIndependentVariable P)=eval (Fin.cons z v) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [splitIndependentVariable]
  | add P Q hP hQ => rw [map_add,map_add,map_add,hP,hQ]
  | mul_X P i hP =>
    rw [map_mul,map_mul,map_mul,hP]
    apply congrArg (fun y : ℂ => eval (Fin.cons z v) P*y)
    induction i using Fin.cases with
    | zero => simp [splitIndependentVariable]
    | succ j => simp [splitIndependentVariable]

theorem rational_of_attached_evaluation {ι : Type*} (P : MvPolynomial ι (Polynomial ℂ)) (z : ℂ) (v : ι → ℂ) :
    rationalJetEvaluation (map (algebraMap (Polynomial ℂ) (RatFunc ℂ)) P) z v=eval₂Hom (Polynomial.evalRingHom z) v P := by
  unfold rationalJetEvaluation
  rw [support_map_of_injective P (RatFunc.algebraMap_injective ℂ)]
  simp only [coeff_map,RatFunc.eval_algebraMap,Algebra.algebraMap_self,RingHom.id_apply,Polynomial.eval₂_id]
  rfl

theorem rational_germ_of_polynomial {F : ℂ → ℂ} {z₀ : ℂ} (h : hasGermRelation F z₀) : hasRationalGermRelation F z₀ := by
  obtain ⟨r,P,hP,h⟩ := h
  let R := map (algebraMap (Polynomial ℂ) (RatFunc ℂ)) (splitIndependentVariable P)
  have he (z : ℂ) (v : Fin (r+1) → ℂ) : rationalJetEvaluation R z v=eval (Fin.cons z v) P :=
    (rational_of_attached_evaluation _ z v).trans (split_independent_evaluation P z v)
  have hR : R≠0 := by
    intro hR; apply hP
    apply MvPolynomial.funext
    intro u
    let v := fun j : Fin (r+1) => u j.succ
    have hv : u=Fin.cons (u 0) v := by
      funext i; induction i using Fin.cases with
      | zero => rfl
      | succ j => rfl
    rw [map_zero,hv,←he,hR]; simp [rationalJetEvaluation]
  refine ⟨r,R,hR,?_⟩
  filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds h] with z hz
  rw [he]; exact hz

theorem rational_germ_iff_cleared {F : ℂ → ℂ} {z : ℂ} (hF : AnalyticAt ℂ F z) :
    hasRationalGermRelation F z ↔ hasGermRelation F z :=
  ⟨polynomial_of_rational_germ hF,rational_germ_of_polynomial⟩

end
end LinIsing.ISO
