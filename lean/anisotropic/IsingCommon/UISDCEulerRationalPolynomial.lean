import IsingCommon.UISDCEulerCouplingIdentity
import Mathlib.RingTheory.Localization.FractionRing

/-! Lines 2816–2832. A relation with actual coefficients in the fraction
field of the two-variable coordinate ring admits nonzero polynomial
denominators. Clearing them gives a nonzero polynomial in both physical
couplings and the same algebraically independent jet variables. -/
namespace LinIsing.UISDC.Euler
noncomputable section
open Set MvPolynomial Filter
open scoped Topology BigOperators

abbrev CouplingRing := MvPolynomial (Fin 2) ℂ
abbrev CouplingField := FractionRing CouplingRing

def coordinateValues (k : Coupling) : Fin 2→ℂ:=Fin.cases k.1 (fun _=>k.2)

theorem coordinate_values_surjective : Function.Surjective coordinateValues := by
  intro v
  refine ⟨(v 0,v 1),?_⟩
  funext i
  fin_cases i <;> rfl

def coefficientFractions {n : ℕ} (P : MvPolynomial (Fin n) CouplingField)
    (num den : (Fin n→₀ℕ)→CouplingRing) : Prop :=
  ∀ m∈P.support,den m≠0 ∧ algebraMap CouplingRing CouplingField (num m)/
    algebraMap CouplingRing CouplingField (den m)=P.coeff m

theorem coefficient_fractions_exist {n : ℕ} (P : MvPolynomial (Fin n) CouplingField) :
    ∃ num den,coefficientFractions P num den := by
  choose num den hn hv using fun m : Fin n→₀ℕ =>
    IsFractionRing.div_surjective CouplingRing (P.coeff m)
  exact ⟨num,den,fun m _=>⟨mem_nonZeroDivisors_iff_ne_zero.mp (hn m),hv m⟩⟩

def rationalEvaluation {n : ℕ} (P : MvPolynomial (Fin n) CouplingField)
    (num den : (Fin n→₀ℕ)→CouplingRing) (k : Coupling) (v : Fin n→ℂ) : ℂ :=
  ∑ m∈P.support,(eval (coordinateValues k) (num m)/eval (coordinateValues k) (den m))*
    m.prod (fun i j=>v i^j)

def numeratorAfterClearing {n : ℕ} (P : MvPolynomial (Fin n) CouplingField)
    (num den : (Fin n→₀ℕ)→CouplingRing) (m : Fin n→₀ℕ) : CouplingRing :=
  num m*∏ i∈P.support.erase m,den i

def couplingSlots (n : ℕ) : Fin 2→Fin (n+2) :=
  Fin.cases 0 (fun _=>(0 : Fin (n+1)).succ)

def flattenedRelation {n : ℕ} (P : MvPolynomial (Fin n) CouplingField)
    (num den : (Fin n→₀ℕ)→CouplingRing) : MvPolynomial (Fin (n+2)) ℂ :=
  ∑ m∈P.support,rename (couplingSlots n) (numeratorAfterClearing P num den m)*
    rename (fun i=>i.succ.succ) (monomial m (1:ℂ))

theorem attach_coupling_evaluation {n : ℕ} (k : Coupling) (v : Fin n→ℂ) (A : CouplingRing) :
    eval (Fin.cons k.1 (Fin.cons k.2 v)) (rename (couplingSlots n) A)=eval (coordinateValues k) A := by
  rw [eval_rename]
  have h : Fin.cons k.1 (Fin.cons k.2 v) ∘ couplingSlots n=coordinateValues k := by
    funext i
    fin_cases i <;> rfl
  rw [h]

theorem flattened_evaluation {n : ℕ} (P : MvPolynomial (Fin n) CouplingField)
    (num den : (Fin n→₀ℕ)→CouplingRing) (k : Coupling) (v : Fin n→ℂ) :
    eval (Fin.cons k.1 (Fin.cons k.2 v)) (flattenedRelation P num den)=
      ∑ m∈P.support,eval (coordinateValues k) (numeratorAfterClearing P num den m)*
        m.prod (fun i j=>v i^j) := by
  unfold flattenedRelation
  simp only [map_sum,map_mul]
  apply Finset.sum_congr rfl
  intro m _
  rw [attach_coupling_evaluation,eval_rename,eval_monomial,one_mul]
  rfl

theorem flattened_relation_nonzero {n : ℕ} {P : MvPolynomial (Fin n) CouplingField}
    (hP : P≠0) {num den} (hc : coefficientFractions P num den) :
    flattenedRelation P num den≠0 := by
  classical
  obtain ⟨m,hm⟩:=support_nonempty.mpr hP
  have hnum : num m≠0 := by
    intro he
    exact (mem_support_iff.mp hm) (by simpa only [he,map_zero,zero_div] using (hc m hm).2.symm)
  have hC : numeratorAfterClearing P num den m≠0 :=
    mul_ne_zero hnum (Finset.prod_ne_zero_iff.mpr fun a ha=>(hc a (Finset.mem_of_mem_erase ha)).1)
  obtain ⟨k,hk⟩ : ∃ k : Coupling,eval (coordinateValues k) (numeratorAfterClearing P num den m)≠0 := by
    by_contra! he
    apply hC
    apply MvPolynomial.funext
    intro w
    obtain ⟨k,rfl⟩:=coordinate_values_surjective w
    simpa only [map_zero] using he k
  let Q : MvPolynomial (Fin n) ℂ:=
    ∑ a∈P.support,monomial a (eval (coordinateValues k) (numeratorAfterClearing P num den a))
  intro he
  have hQ : Q=0 := by
    apply MvPolynomial.funext
    intro v
    have hx:=flattened_evaluation P num den k v
    rw [he,map_zero] at hx
    simpa only [Q,map_sum,eval_monomial,map_zero] using hx.symm
  have ha:=congrArg (fun q : MvPolynomial (Fin n) ℂ=>q.coeff m) hQ
  simp [Q,coeff_monomial,hm,hk] at ha

theorem clearing_identity {n : ℕ} (P : MvPolynomial (Fin n) CouplingField)
    (num den : (Fin n→₀ℕ)→CouplingRing) (k : Coupling) (v : Fin n→ℂ)
    (hgood : ∀ m∈P.support,eval (coordinateValues k) (den m)≠0) :
    eval (Fin.cons k.1 (Fin.cons k.2 v)) (flattenedRelation P num den)=
      (∏ m∈P.support,eval (coordinateValues k) (den m))*rationalEvaluation P num den k v := by
  classical
  rw [flattened_evaluation,rationalEvaluation,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [←Finset.mul_prod_erase P.support (fun a=>eval (coordinateValues k) (den a)) hm]
  simp only [numeratorAfterClearing,map_mul,map_prod]
  field_simp [hgood m hm]

end
end LinIsing.UISDC.Euler
