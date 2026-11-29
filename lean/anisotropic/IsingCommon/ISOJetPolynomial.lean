import IsingCommon.ISOJetProductChain
import IsingCommon.ISOSeparant
import Mathlib.Algebra.MvPolynomial.Variables

/-! The polynomial chain rule on the actual jet coordinates z,Y,…,Y^(r).
The first derivative isolates the paper's formal separant as the unique
coefficient of Y^(r+1). -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric MvPolynomial
open scoped Topology BigOperators

theorem polynomial_curve_derivative {ι : Type*} [Fintype ι] (P : MvPolynomial ι ℂ) {v : ι → ℂ → ℂ} {d : ι → ℂ}
    {z : ℂ} (hv : ∀ i,HasDerivAt (v i) (d i) z) :
    HasDerivAt (fun w => eval (fun i => v i w) P)
      (∑ i,eval (fun l => v l z) (pderiv i P)*d i) z := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const z a
  | add P Q hP hQ =>
    simpa only [map_add,add_mul,Finset.sum_add_distrib] using! hP.add hQ
  | mul_X P j hP =>
    let e := eval (fun i => v i z)
    have hsum : (∑ i,e (pderiv i (P*X j))*d i)=
        (∑ i,e (pderiv i P)*d i)*v j z+e P*d j := by
      have hsplit (i : ι) : e (pderiv i (P*X j))*d i=(e (pderiv i P)*d i)*v j z+if j=i then e P*d i else 0 := by
        by_cases h : j=i
        · subst j; simp [e]; ring
        · simp [e,pderiv_X_of_ne h,h]; ring
      simp only [hsplit,Finset.sum_add_distrib,←Finset.sum_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    change HasDerivAt _ (∑ i,e (pderiv i (P*X j))*d i) z
    rw [hsum]
    simpa only [map_mul,eval_X] using! hP.mul (hv j)

theorem polynomial_curve_analytic {ι : Type*} (P : MvPolynomial ι ℂ) {v : ι → ℂ → ℂ} {z : ℂ}
    (hv : ∀ i,AnalyticAt ℂ (v i) z) : AnalyticAt ℂ (fun w => eval (fun i => v i w) P) z := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using (show AnalyticAt ℂ (fun _ : ℂ => a) z from analyticAt_const)
  | add P Q hP hQ => simpa only [map_add] using! hP.add hQ
  | mul_X P j hP => simpa only [map_mul,eval_X] using! hP.mul (hv j)

def jetSlope {r : ℕ} (Y : ℂ → ℂ) (z : ℂ) (i : Fin (r+2)) : ℂ :=
  if i.val=0 then 1 else iteratedDeriv i.val Y z

theorem jet_arguments_hasDeriv {r : ℕ} {Y : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ Y z) (i : Fin (r+2)) :
    HasDerivAt (fun w => jetArguments r Y w i) (jetSlope Y z i) z := by
  induction i using Fin.cases with
  | zero => simpa [jetArguments,jetSlope] using! hasDerivAt_id z
  | succ j =>
    simpa only [jetArguments,Fin.cons_succ,jetSlope,Fin.val_succ,Nat.succ_ne_zero,ite_false,iteratedDeriv_succ] using
      (analytic_energy_derivative h j.val).differentiableAt.hasDerivAt

theorem jet_arguments_analytic {r : ℕ} {Y : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ Y z) (i : Fin (r+2)) :
    AnalyticAt ℂ (fun w => jetArguments r Y w i) z := by
  induction i using Fin.cases with
  | zero => simpa only [jetArguments,Fin.cons_zero] using (show AnalyticAt ℂ (fun z : ℂ => z) z from analyticAt_id)
  | succ j => exact analytic_energy_derivative h j.val

def jetVelocity {r : ℕ} (i : Fin (r+1)) : MvPolynomial (Fin (r+2)) ℂ :=
  if i.val=0 then 1 else X i.succ

def lowerJetDerivative {r : ℕ} (P : MvPolynomial (Fin (r+2)) ℂ) : MvPolynomial (Fin (r+2)) ℂ :=
  ∑ i : Fin (r+1),pderiv i.castSucc P*jetVelocity i

theorem jet_velocity_eval {r : ℕ} (Y : ℂ → ℂ) (z : ℂ) (i : Fin (r+1)) :
    eval (jetArguments r Y z) (jetVelocity i)=jetSlope Y z i.castSucc := by
  by_cases h : i.val=0
  · simp [jetVelocity,jetSlope,h]
  · simp [jetVelocity,jetSlope,h,jetArguments]

theorem first_separant_derivative {r : ℕ} (P : MvPolynomial (Fin (r+2)) ℂ) {Y : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ Y z) :
    HasDerivAt (fun w => eval (jetArguments r Y w) P)
      (separantValue r P Y z*iteratedDeriv (r+1) Y z+eval (jetArguments r Y z) (lowerJetDerivative P)) z := by
  have hd := polynomial_curve_derivative P (jet_arguments_hasDeriv h)
  convert! hd using 1
  rw [Fin.sum_univ_castSucc]
  simp only [lowerJetDerivative,map_sum,map_mul,jet_velocity_eval,separantValue,jetSlope,Fin.val_last,Nat.succ_ne_zero,ite_false]
  abel

def liftJetPolynomial {r k : ℕ} (h : r≤k) (P : MvPolynomial (Fin (r+2)) ℂ) : MvPolynomial (Fin (k+2)) ℂ :=
  rename (Fin.castLE (by omega)) P

theorem lift_jet_evaluation {r k : ℕ} (h : r≤k) (P : MvPolynomial (Fin (r+2)) ℂ) (Y : ℂ → ℂ) (z : ℂ) :
    eval (jetArguments k Y z) (liftJetPolynomial h P)=eval (jetArguments r Y z) P := by
  unfold liftJetPolynomial
  rw [eval_rename]
  apply congrArg (fun v => eval v P)
  funext i
  induction i using Fin.cases with
  | zero => rfl
  | succ i => rfl

def totalJetDerivative {r : ℕ} (P : MvPolynomial (Fin (r+2)) ℂ) : MvPolynomial (Fin ((r+1)+2)) ℂ :=
  liftJetPolynomial (Nat.le_succ r) (pderiv (Fin.last (r+1)) P)*X (Fin.last (r+2))+
    liftJetPolynomial (Nat.le_succ r) (lowerJetDerivative P)

theorem highest_jet_argument (r : ℕ) (Y : ℂ → ℂ) (z : ℂ) : jetArguments r Y z (Fin.last (r+1))=iteratedDeriv r Y z := by
  simp [jetArguments,Fin.cons_last]

theorem total_jet_derivative {r : ℕ} (P : MvPolynomial (Fin (r+2)) ℂ) {Y : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ Y z) :
    HasDerivAt (fun w => eval (jetArguments r Y w) P) (eval (jetArguments (r+1) Y z) (totalJetDerivative P)) z := by
  simpa only [totalJetDerivative,map_add,map_mul,eval_X,lift_jet_evaluation,highest_jet_argument,separantValue] using first_separant_derivative P h

end
end LinIsing.ISO
