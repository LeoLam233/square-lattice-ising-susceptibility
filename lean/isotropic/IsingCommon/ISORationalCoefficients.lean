import IsingCommon.ISOJetPolynomial
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-! Source 85–89,489–494. Make the clearing of coefficients in ℂ(z)
explicit, even when an original coefficient has a pole at the base point.
A nonzero rational-coefficient polynomial gives a nonzero ordinary
polynomial in the coordinate and the jets. -/
namespace LinIsing.ISO
noncomputable section
open Filter Set Complex MvPolynomial
open scoped Topology BigOperators

def rationalJetEvaluation {ι : Type*} (P : MvPolynomial ι (RatFunc ℂ)) (z : ℂ) (v : ι → ℂ) : ℂ :=
  ∑ m∈P.support,RatFunc.eval (RingHom.id ℂ) z (P.coeff m)*m.prod (fun i n => v i^n)

def hasRationalGermRelation (F : ℂ → ℂ) (z₀ : ℂ) : Prop :=
  ∃ (r : ℕ) (P : MvPolynomial (Fin (r+1)) (RatFunc ℂ)),P≠0 ∧
    ∀ᶠ z in 𝓝[≠] z₀,rationalJetEvaluation P z (fun j => iteratedDeriv j.val F z)=0

def clearedCoeff {ι : Type*} [DecidableEq ι] (P : MvPolynomial ι (RatFunc ℂ)) (m : ι →₀ ℕ) : Polynomial ℂ :=
  (P.coeff m).num*∏ n∈P.support.erase m,(P.coeff n).denom

def attachCoordinate {r : ℕ} (q : Polynomial ℂ) : MvPolynomial (Fin (r+2)) ℂ :=
  q.eval₂ C (X 0)

theorem attach_coordinate_eval {r : ℕ} (q : Polynomial ℂ) (z : ℂ) (v : Fin (r+1) → ℂ) :
    eval (Fin.cons z v) (attachCoordinate q)=q.eval z := by
  change eval (Fin.cons z v) (q.eval₂ C (X 0))=_
  rw [Polynomial.hom_eval₂]
  have hC : (eval (Fin.cons z v)).comp C=RingHom.id ℂ := by ext a; simp
  simp only [hC,eval_X,Fin.cons_zero,Polynomial.eval₂_id]

def clearedJetPolynomial {r : ℕ} (P : MvPolynomial (Fin (r+1)) (RatFunc ℂ)) : MvPolynomial (Fin (r+2)) ℂ :=
  ∑ m∈P.support,attachCoordinate (clearedCoeff P m)*rename Fin.succ (monomial m (1:ℂ))

theorem cleared_evaluation {r : ℕ} (P : MvPolynomial (Fin (r+1)) (RatFunc ℂ)) (z : ℂ) (v : Fin (r+1) → ℂ) :
    eval (Fin.cons z v) (clearedJetPolynomial P)=∑ m∈P.support,(clearedCoeff P m).eval z*m.prod (fun i n => v i^n) := by
  unfold clearedJetPolynomial
  simp only [map_sum,map_mul,attach_coordinate_eval,eval_rename,eval_monomial,one_mul]
  rfl

theorem cleared_jet_nonzero {r : ℕ} {P : MvPolynomial (Fin (r+1)) (RatFunc ℂ)} (hp : P≠0) : clearedJetPolynomial P≠0 := by
  classical
  obtain ⟨m,hm⟩ := support_nonempty.mpr hp
  have hn : clearedCoeff P m≠0 := mul_ne_zero (RatFunc.num_ne_zero (mem_support_iff.mp hm)) (Finset.prod_ne_zero_iff.mpr (fun _ _ => RatFunc.denom_ne_zero _))
  obtain ⟨z,hz⟩ : ∃ z : ℂ,(clearedCoeff P m).eval z≠0 := by
    by_contra! h; exact hn (Polynomial.funext fun z => by simpa only [Polynomial.eval_zero] using h z)
  let Q : MvPolynomial (Fin (r+1)) ℂ := ∑ n∈P.support,monomial n ((clearedCoeff P n).eval z)
  intro hQ
  have H : Q=0 := by
    apply MvPolynomial.funext
    intro v
    have he := cleared_evaluation P z v
    rw [hQ,map_zero] at he
    simpa only [Q,map_sum,eval_monomial,map_zero] using he.symm
  have hcoeff := congrArg (fun q : MvPolynomial (Fin (r+1)) ℂ => q.coeff m) H
  simp [Q,coeff_monomial,hm,hz] at hcoeff

theorem cleared_jet_identity {r : ℕ} (P : MvPolynomial (Fin (r+1)) (RatFunc ℂ)) (z : ℂ) (v : Fin (r+1) → ℂ)
    (hgood : ∀ m∈P.support,(P.coeff m).denom.eval z≠0) :
    eval (Fin.cons z v) (clearedJetPolynomial P)=(∏ m∈P.support,(P.coeff m).denom.eval z)*rationalJetEvaluation P z v := by
  classical
  rw [cleared_evaluation,rationalJetEvaluation,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [←Finset.mul_prod_erase P.support (fun n => (P.coeff n).denom.eval z) hm]
  simp only [clearedCoeff,Polynomial.eval_mul,Polynomial.eval_prod,RatFunc.eval,Polynomial.eval₂_id]
  field_simp [hgood m hm]

theorem polynomial_of_rational_germ {F : ℂ → ℂ} {z₀ : ℂ} (hA : AnalyticAt ℂ F z₀) (h : hasRationalGermRelation F z₀) :
    hasGermRelation F z₀ := by
  classical
  obtain ⟨r,P,hP,h⟩ := h
  let Q := clearedJetPolynomial P
  let A := fun z => eval (jetArguments r F z) Q
  have hgood : ∀ᶠ z in 𝓝[≠] z₀,∀ m∈P.support,(P.coeff m).denom.eval z≠0 :=
    (Finset.eventually_all P.support).mpr (fun m _ => (Polynomial.eventually_eval_ne_zero_cofinite (RatFunc.denom_ne_zero (P.coeff m))).filter_mono (nhdsNE_le_cofinite z₀))
  have he : A=ᶠ[𝓝[≠] z₀] fun _ => 0 := by
    filter_upwards [hgood,h] with z hg hz
    change eval (Fin.cons z (fun j : Fin (r+1) => iteratedDeriv j.val F z)) (clearedJetPolynomial P)=0
    rw [cleared_jet_identity P z _ hg,hz,mul_zero]
  have ha : ContinuousAt A z₀ := (polynomial_curve_analytic Q (jet_arguments_analytic hA)).continuousAt
  have h₀ : A z₀=0 := tendsto_nhds_unique (ha.tendsto.mono_left nhdsWithin_le_nhds) (tendsto_const_nhds.congr' he.symm)
  refine ⟨r,Q,cleared_jet_nonzero hP,?_⟩
  filter_upwards [eventually_nhdsWithin_iff.mp he] with z hz
  by_cases h : z=z₀
  · subst z; exact h₀
  · exact hz h

end
end LinIsing.ISO
