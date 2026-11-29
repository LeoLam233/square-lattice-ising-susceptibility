import IsingCommon.UISDCEulerRationalGerms
import IsingCommon.ISORationalGerms

/-! Equivalence of the actual coefficient field and its cleared polynomial
description for the coupling-space Euler derivation. Lines 2816–2836
also have a general terminal with the original one-variable rational
field in its hypothesis and the two-variable field in its conclusion. -/
namespace LinIsing.UISDC.Euler
noncomputable section
open Set Filter MvPolynomial Targets
open scoped Topology BigOperators

def splitCouplingVariables {n : ℕ} :
    MvPolynomial (Fin (n+2)) ℂ →+* MvPolynomial (Fin n) CouplingRing :=
  eval₂Hom (C.comp C) (Fin.cons (C (X 0)) (Fin.cons (C (X 1)) X))

theorem split_coupling_evaluation {n : ℕ} (P : MvPolynomial (Fin (n+2)) ℂ)
    (k : Coupling) (v : Fin n→ℂ) :
    eval₂Hom (eval (coordinateValues k)) v (splitCouplingVariables P)=eval (Fin.cons k.1 (Fin.cons k.2 v)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [splitCouplingVariables]
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,hp]
    apply congrArg (eval (Fin.cons k.1 (Fin.cons k.2 v)) p*·)
    induction i using Fin.cases with
    | zero => simp [splitCouplingVariables,coordinateValues]
    | succ i =>
      induction i using Fin.cases with
      | zero => simp [splitCouplingVariables,coordinateValues];rfl
      | succ j => simp [splitCouplingVariables]

theorem rational_lifted_evaluation {n : ℕ} (Q : MvPolynomial (Fin n) CouplingRing)
    (k : Coupling) (v : Fin n→ℂ) :
    rationalEvaluation (map (algebraMap CouplingRing CouplingField) Q) Q.coeff (fun _=>1) k v=
      eval₂Hom (eval (coordinateValues k)) v Q := by
  unfold rationalEvaluation
  rw [support_map_of_injective Q (IsFractionRing.injective CouplingRing CouplingField)]
  simp only [map_one,div_one]
  rfl

theorem rational_radial_of_cleared {f : Coupling→ℂ} {q : Coupling} {r : ℕ}
    {P : MvPolynomial (Fin (r+3)) ℂ} (hP : P≠0)
    (h : ∀ᶠ k in 𝓝 q,eval (radialTuple f (r+1) k) P=0) : hasRationalRadialRelation f q := by
  let Q:=splitCouplingVariables P
  let T:=map (algebraMap CouplingRing CouplingField) Q
  have he (k : Coupling) (v : Fin (r+1)→ℂ) :
      rationalEvaluation T Q.coeff (fun _=>1) k v=eval (Fin.cons k.1 (Fin.cons k.2 v)) P :=
    (rational_lifted_evaluation Q k v).trans (split_coupling_evaluation P k v)
  have hT : T≠0 := by
    intro hn
    apply hP
    apply MvPolynomial.funext
    intro w
    let k : Coupling:=(w 0,w (0 : Fin (r+2)).succ)
    let v : Fin (r+1)→ℂ := fun i=>w i.succ.succ
    have hw : Fin.cons k.1 (Fin.cons k.2 v)=w := by
      funext i
      induction i using Fin.cases with
      | zero => rfl
      | succ i => induction i using Fin.cases <;> rfl
    have E:=he k v
    rw [hn,hw] at E
    simpa [rationalEvaluation] using E.symm
  refine ⟨r,T,hT,Q.coeff,fun _=>1,?_,?_⟩
  · intro m _
    exact ⟨one_ne_zero,by simp [T,coeff_map]⟩
  · exact h.mono (fun k hk _=>(he k _).trans hk)

theorem rational_radial_iff_cleared {D : Set Coupling} (ho : IsOpen D) {f : Coupling→ℂ}
    (hf : DifferentiableOn ℂ f D) {q : Coupling} (hq : q∈D) :
    (¬hasRationalRadialRelation f q) ↔ radialTranscendentalAt f q := by
  refine ⟨fun hn r P hP h=>hn (rational_radial_of_cleared hP h),rational_radial_impossible ho hf hq⟩

theorem line_cleared_of_rational {g : ℂ→ℂ} {t : ℂ} (h : ¬ISO.hasRationalGermRelation g t) :
    differentialTranscendentalAt g t := by
  intro r P hP hz
  apply h (ISO.rational_germ_of_polynomial ⟨r,P,hP,?_⟩)
  have hj (w : ℂ) : Fin.cases w (fun j : Fin (r+1)=>iteratedDeriv j.val g w)=ISO.jetArguments r g w := by
    funext i
    induction i using Fin.cases <;> rfl
  simpa only [hj] using hz

theorem manuscript_radial_over_fraction_field :
    (∀ (D : Set Coupling) (f : Coupling→ℂ),IsOpen D → IsConnected D →
      DifferentiableOn ℂ f D → ∀ r : ℝ,0<r →
      (∃ t : ℂ,slice r t∈D ∧ ¬ISO.hasRationalGermRelation (f∘slice r) t) →
      ∀ q∈D,¬hasRationalRadialRelation f q) ∧
    ∀ phase : Phase,∀ q∈phaseDomain phase,¬hasRationalRadialRelation (susceptibility phase) q := by
  refine ⟨?_,physical_rational_radial⟩
  rintro D f ho hc hf r _ ⟨t,ht,hy⟩
  exact rational_radial_from_fixed_line ho hc hf r ht (line_cleared_of_rational hy)

end
end LinIsing.UISDC.Euler
