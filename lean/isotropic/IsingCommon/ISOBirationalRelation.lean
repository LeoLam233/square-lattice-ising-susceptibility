import IsingCommon.ISOReciprocalJets
import IsingCommon.ISOMinimalSeparant

/-! Source 519–521. Clear the reciprocal coordinate denominator
polynomially. The resulting polynomial is nonzero: invert the
coordinate a second time and realize arbitrarily prescribed jets by
an exact Taylor polynomial. -/
namespace LinIsing.ISO
noncomputable section
open Filter Set Complex MvPolynomial
open scoped Topology BigOperators

def representsReciprocal {r : ℕ} (P Q : MvPolynomial (Fin (r+2)) ℂ) (d : ℕ) : Prop :=
  ∀ (G F : ℂ → ℂ) (z : ℂ),z≠0 → AnalyticAt ℂ F z → AnalyticAt ℂ G (seriesReciprocal z) →
    ((fun u => G (seriesReciprocal u))=ᶠ[𝓝 z] F) →
      eval (jetArguments r F z) Q=(2*z)^d*eval (jetArguments r G (seriesReciprocal z)) P

theorem clear_reciprocal_relation {r : ℕ} (P : MvPolynomial (Fin (r+2)) ℂ) :
    ∃ d Q,representsReciprocal P Q d := by
  let Z : MvPolynomial (Fin (r+2)) ℂ := 2*X 0
  have hZ (f : ℂ → ℂ) (z : ℂ) : eval (jetArguments r f z) Z=2*z := by simp [Z,jetArguments]
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0,C a,fun _ _ _ _ _ _ _ => by simp⟩
  | add P S hP hS =>
    obtain ⟨d,Q,hQ⟩ := hP; obtain ⟨e,R,hR⟩ := hS
    refine ⟨d+e,Z^e*Q+Z^d*R,?_⟩
    intro G F z hz hf hg he
    rw [map_add,map_mul,map_mul,map_pow,map_pow,hZ,hQ G F z hz hf hg he,hR G F z hz hf hg he,map_add,pow_add]
    ring
  | mul_X P i hP =>
    obtain ⟨d,Q,hQ⟩ := hP
    induction i using Fin.cases with
    | zero =>
      refine ⟨d+1,Q,?_⟩
      intro G F z hz hf hg he
      rw [hQ G F z hz hf hg he,map_mul,eval_X,pow_succ]
      change _=(_*(2*z))*(_*seriesReciprocal z)
      unfold seriesReciprocal
      field_simp [hz]
    | succ j =>
      have hl : j.val≤r := Nat.le_of_lt_succ j.isLt
      refine ⟨d,Q*liftJetPolynomial hl (reciprocalJet j.val),?_⟩
      intro G F z hz hf hg he
      rw [map_mul,lift_jet_evaluation,hQ G F z hz hf hg he,reciprocal_jet_evaluation hz hf hg he,map_mul,eval_X]
      simp only [jetArguments,Fin.cons_succ]
      ring

theorem reciprocal_relation_nonzero {r : ℕ} {P Q : MvPolynomial (Fin (r+2)) ℂ} {d : ℕ}
    (h : representsReciprocal P Q d) (hP : P≠0) : Q≠0 := by
  intro hQ
  have H (v : Fin (r+1) → ℂ) (w : ℂ) (hw : w≠0) : eval (Fin.cons w v) P=0 := by
    obtain ⟨G,hG,hV⟩ := realize_finite_jet v w
    let z := seriesReciprocal w
    have hz : z≠0 := reciprocal_nonzero hw
    have he : seriesReciprocal z=w := reciprocal_involutive w
    let F := fun u => G (seriesReciprocal u)
    have hF : AnalyticAt ℂ F z := (hG (seriesReciprocal z)).comp (reciprocal_analytic hz)
    have hp := h G F z hz hF (hG _) (EventuallyEq.rfl)
    rw [hQ,map_zero,he] at hp
    have hargs : jetArguments r G w=Fin.cons w v := by
      funext i; induction i using Fin.cases with
      | zero => rfl
      | succ j => exact hV j
    rw [hargs] at hp
    exact (mul_eq_zero.mp hp.symm).resolve_left (pow_ne_zero _ (mul_ne_zero (by norm_num) hz))
  apply hP
  apply MvPolynomial.funext
  intro u
  let v := fun j : Fin (r+1) => u j.succ
  have ha : AnalyticOnNhd ℂ (fun w => eval (Fin.cons w v) P) univ := by
    intro w _
    apply polynomial_curve_analytic P (v:=fun (i : Fin (r+2)) (w : ℂ) => (Fin.cons w v : Fin (r+2) → ℂ) i)
    intro i
    induction i using Fin.cases with
    | zero => exact analyticAt_id
    | succ j => exact analyticAt_const
  have he := ha.eqOn_of_preconnected_of_eventuallyEq (g:=fun _ => (0:ℂ)) (fun _ _ => analyticAt_const) isPreconnected_univ (mem_univ (1:ℂ))
    ((eventually_ne_nhds (one_ne_zero : (1:ℂ)≠0)).mono (fun _ hh => H v _ hh))
  have hu : u=Fin.cons (u 0) v := by
    funext i; induction i using Fin.cases with
    | zero => rfl
    | succ j => rfl
  rw [map_zero,hu]
  exact he (mem_univ _)

end
end LinIsing.ISO
