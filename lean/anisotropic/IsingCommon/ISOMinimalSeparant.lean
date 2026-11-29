import IsingCommon.ISOJetPolynomial
import Mathlib.Algebra.MvPolynomial.Funext

/-! The formal highest partial derivative of a least relation is a
nonzero polynomial of strictly smaller highest degree. Order zero
includes ruling out a polynomial in the independent variable alone. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex MvPolynomial
open scoped Topology BigOperators

theorem positive_degree_partial {ι : Type*} (P : MvPolynomial ι ℂ) (i : ι) (h : 0<P.degreeOf i) :
    pderiv i P≠0 ∧ (pderiv i P).degreeOf i<P.degreeOf i := by
  classical
  have hex : ∃ m∈P.support,0<m i := by
    by_contra! hn
    exact (not_le_of_gt h) (degreeOf_le_iff.mpr hn)
  obtain ⟨m,hm,hmi⟩ := hex
  let e := Finsupp.single i 1
  have hele : e≤m := by
    intro j
    by_cases hj : i=j
    · subst j; simpa [e] using (show 1≤m i by omega)
    · simp [e,Finsupp.single_eq_of_ne' hj]
  have hm' : m-e+e=m := tsub_add_cancel_of_le hele
  constructor
  · intro hp
    have hc := coeff_pderiv (i:=i) P (m-e)
    rw [hp,show m-e+Finsupp.single i 1=m from hm'] at hc
    change (0:ℂ)=P.coeff m*(((m-e) i:ℕ)+1) at hc
    have hne : P.coeff m≠0 := mem_support_iff.mp hm
    have hn : (((m-e) i:ℕ):ℂ)+1≠0 := by exact_mod_cast Nat.succ_ne_zero ((m-e) i)
    exact (mul_ne_zero hne hn) hc.symm
  · apply (degreeOf_lt_iff h).mpr
    intro t ht
    have h' := mem_support_iff.mp ht
    rw [coeff_pderiv] at h'
    have hm := monomial_le_degreeOf i (mem_support_iff.mpr (left_ne_zero_of_mul h'))
    rw [Finsupp.add_apply,Finsupp.single_eq_same] at hm
    exact hm

theorem remove_unused_last {r : ℕ} (P : MvPolynomial (Fin (r+2)) ℂ) (h : P.degreeOf (Fin.last (r+1))=0) :
    ∃ Q : MvPolynomial (Fin (r+1)) ℂ,rename Fin.castSucc Q=P := by
  apply exists_rename_eq_of_vars_subset_range P Fin.castSucc (Fin.castSucc_injective _)
  intro i hi
  apply Fin.exists_castSucc_eq.mpr
  intro he
  subst i
  exact (mem_vars_iff_degreeOf_ne_zero.mp hi) h

theorem independent_polynomial_not_relation (Q : MvPolynomial (Fin 1) ℂ) (hQ : Q≠0) (z₀ : ℂ) :
    ¬(∀ᶠ z in 𝓝 z₀,eval (fun _ : Fin 1 => z) Q=0) := by
  intro h
  have ha : AnalyticOnNhd ℂ (fun z => eval (fun _ : Fin 1 => z) Q) univ :=
    fun _ _ => polynomial_curve_analytic Q (fun _ => analyticAt_id)
  have he := ha.eqOn_of_preconnected_of_eventuallyEq (g:=fun _ => (0:ℂ)) (fun _ _ => analyticAt_const) isPreconnected_univ (mem_univ z₀) h
  apply hQ
  apply MvPolynomial.funext
  intro v
  have hv : v=fun _ : Fin 1 => v 0 := by funext j; exact congrArg v (Subsingleton.elim j 0)
  rw [hv,map_zero]
  exact he (mem_univ _)

theorem least_relation_top_degree {Y : ℂ → ℂ} {z : ℂ} {r : ℕ} {P : MvPolynomial (Fin (r+2)) ℂ}
    (h : leastRelation z Y r P) : 0<P.degreeOf (Fin.last (r+1)) := by
  by_contra! hdeg
  obtain ⟨Q,hQ⟩ := remove_unused_last P (Nat.eq_zero_of_le_zero hdeg)
  have hne : Q≠0 := by intro he; apply h.1; rw [←hQ,he,map_zero]
  cases r with
  | zero =>
    apply independent_polynomial_not_relation Q hne z
    filter_upwards [h.2.1] with w hw
    rw [←hQ,eval_rename] at hw
    have he : jetArguments 0 Y w ∘ Fin.castSucc=fun _ : Fin 1 => w := by
      funext i; obtain rfl : i=0 := Subsingleton.elim _ _; rfl
    rwa [he] at hw
  | succ r =>
    apply h.2.2.1 r (Nat.lt_succ_self r) Q hne
    filter_upwards [h.2.1] with w hw
    rw [←hQ,eval_rename] at hw
    have he : jetArguments (r+1) Y w ∘ Fin.castSucc=jetArguments r Y w := by
      funext i; induction i using Fin.cases with
      | zero => rfl
      | succ i => rfl
    rwa [he] at hw

theorem least_separant_germ_nonzero {Y : ℂ → ℂ} {z : ℂ} {r : ℕ} {P : MvPolynomial (Fin (r+2)) ℂ}
    (h : leastRelation z Y r P) : ¬separantValue r P Y=ᶠ[𝓝 z] fun _ => 0 := by
  obtain ⟨hne,hdeg⟩ := positive_degree_partial P (Fin.last (r+1)) (least_relation_top_degree h)
  exact h.2.2.2 _ hne hdeg

theorem least_relation_exists {Y : ℂ → ℂ} {z : ℂ} (h : hasGermRelation Y z) :
    ∃ (r : ℕ) (P : MvPolynomial (Fin (r+2)) ℂ),leastRelation z Y r P := by
  classical
  let S := fun r : ℕ => ∃ P : MvPolynomial (Fin (r+2)) ℂ,P≠0 ∧ polynomialHolds z Y P
  have hS : ∃ r,S r := h
  let r := Nat.find hS
  let D := fun d : ℕ => ∃ P : MvPolynomial (Fin (r+2)) ℂ,P≠0 ∧ polynomialHolds z Y P ∧ P.degreeOf (Fin.last (r+1))=d
  have hD : ∃ d,D d := by obtain ⟨P,hP⟩ := Nat.find_spec hS; exact ⟨_,P,hP.1,hP.2,rfl⟩
  obtain ⟨P,hP,hH,hdeg⟩ := Nat.find_spec hD
  refine ⟨r,P,hP,hH,?_,?_⟩
  · intro m hm Q hQ hrel; exact Nat.find_min hS hm ⟨Q,hQ,hrel⟩
  · intro Q hQ hlt hrel; exact Nat.find_min hD (hlt.trans_eq hdeg) ⟨Q,hQ,hrel,rfl⟩

end
end LinIsing.ISO
