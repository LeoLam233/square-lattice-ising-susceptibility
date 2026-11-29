import IsingCommon.ISOJetPolynomial

/-! Source 519–521. Under the involution w=1/(2E), differentiation
with respect to w is the actual operator -2E² d/dE. Its iterates have
polynomial coefficients in E and the corresponding physical jet. -/
namespace LinIsing.ISO
noncomputable section
open Filter Set Complex MvPolynomial
open scoped Topology BigOperators

def seriesReciprocal (z : ℂ) : ℂ := (2*z)⁻¹

theorem reciprocal_nonzero {z : ℂ} (hz : z≠0) : seriesReciprocal z≠0 :=
  inv_ne_zero (mul_ne_zero (by norm_num) hz)

theorem reciprocal_involutive (z : ℂ) : seriesReciprocal (seriesReciprocal z)=z := by
  simp [seriesReciprocal,mul_inv_rev]
  ring

theorem reciprocal_analytic {z : ℂ} (hz : z≠0) : AnalyticAt ℂ seriesReciprocal z :=
  (analyticAt_const.mul analyticAt_id).inv (mul_ne_zero (by norm_num) hz)

theorem reciprocal_derivative {z : ℂ} (hz : z≠0) : HasDerivAt seriesReciprocal (-1/(2*z^2)) z := by
  have h := ((hasDerivAt_id z).const_mul 2).inv (mul_ne_zero (by norm_num) hz)
  convert! h using 1
  simp only [id_eq]
  field_simp [hz]

def reciprocalJet : (j : ℕ) → MvPolynomial (Fin (j+2)) ℂ
  | 0 => X (Fin.last 1)
  | j+1 => -2*X 0^2*totalJetDerivative (reciprocalJet j)

theorem reciprocal_jet_evaluation {G F : ℂ → ℂ} {z : ℂ} (hz : z≠0)
    (hf : AnalyticAt ℂ F z) (hg : AnalyticAt ℂ G (seriesReciprocal z))
    (he : (fun u => G (seriesReciprocal u))=ᶠ[𝓝 z] F) (j : ℕ) :
    eval (jetArguments j F z) (reciprocalJet j)=iteratedDeriv j G (seriesReciprocal z) := by
  induction j generalizing z with
  | zero =>
    simp only [reciprocalJet,eval_X,highest_jet_argument,iteratedDeriv_zero]
    exact he.self_of_nhds.symm
  | succ j ih =>
    have hφ := reciprocal_analytic hz
    have hEq : (fun u => eval (jetArguments j F u) (reciprocalJet j))=ᶠ[𝓝 z]
        (fun u => iteratedDeriv j G (seriesReciprocal u)) := by
      filter_upwards [eventually_ne_nhds hz,hf.eventually_analyticAt,hφ.continuousAt.tendsto.eventually hg.eventually_analyticAt,he.eventually_nhds] with u hu hF hG h
      exact ih hu hF hG h
    have h₁ := (total_jet_derivative (reciprocalJet j) hf).deriv
    have h₂ := ((analytic_energy_derivative hg j).differentiableAt.hasDerivAt.comp z (reciprocal_derivative hz)).deriv
    have H := hEq.deriv_eq
    change deriv _ z=deriv (iteratedDeriv j G ∘ seriesReciprocal) z at H
    rw [h₁,h₂,←iteratedDeriv_succ] at H
    simp only [reciprocalJet,map_mul,map_neg,map_ofNat,eval_X,map_pow,show jetArguments (j+1) F z 0=z from rfl]
    rw [H]
    field_simp [hz]

theorem realize_finite_jet {r : ℕ} (v : Fin (r+1) → ℂ) (z₀ : ℂ) :
    ∃ G : ℂ → ℂ,(∀ z,AnalyticAt ℂ G z) ∧ ∀ j : Fin (r+1),iteratedDeriv j.val G z₀=v j := by
  let f := fun (j : Fin (r+1)) (z : ℂ) => (v j/(j.val.factorial:ℂ))*(z-z₀)^j.val
  have ha (j : Fin (r+1)) (z : ℂ) : AnalyticAt ℂ (f j) z :=
    analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).pow j.val)
  refine ⟨fun z => ∑ j,f j z,fun z => Finset.analyticAt_fun_sum _ (fun j _ => ha j z),?_⟩
  intro j
  rw [iteratedDeriv_fun_sum (fun i _ => (ha i z₀).contDiffAt)]
  have hterm (i : Fin (r+1)) : iteratedDeriv j.val (f i) z₀=if j=i then v i else 0 := by
    change iteratedDeriv j.val (fun z => (v i/(i.val.factorial:ℂ))*((fun u : ℂ => u^i.val) (z-z₀))) z₀=_
    simp only [iteratedDeriv_const_mul_field,iteratedDeriv_comp_sub_const j.val (fun u : ℂ => u^i.val) z₀,sub_self,iteratedDeriv_fun_pow_zero]
    by_cases h : j=i
    · subst i; simp [Nat.factorial_ne_zero]
    · have h' : j.val≠i.val := fun hv => h (Fin.ext hv)
      simp [h,h']
  simp only [hterm,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

end
end LinIsing.ISO
