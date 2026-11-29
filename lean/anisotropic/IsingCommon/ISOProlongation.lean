import IsingCommon.ISOJetPolynomial

/-! Repeated actual differentiation of the original polynomial relation.
For each k>r one polynomial involving jets through k−1 is constructed;
the leading coefficient remains the same formal separant of P. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex MvPolynomial
open scoped Topology BigOperators

theorem repeated_separant_identity {r : ℕ} (P : MvPolynomial (Fin (r+2)) ℂ) {Y : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hY : AnalyticOnNhd ℂ Y U) (hP : ∀ z∈U,eval (jetArguments r Y z) P=0) :
    ∀ k>r,∃ R : MvPolynomial (Fin ((k-1)+2)) ℂ,∀ z∈U,separantValue r P Y z*iteratedDeriv k Y z+
      eval (jetArguments (k-1) Y z) R=0 := by
  let S := pderiv (Fin.last (r+1)) P
  have H (d : ℕ) : ∃ R : MvPolynomial (Fin ((r+d)+2)) ℂ,∀ z∈U,separantValue r P Y z*iteratedDeriv (r+d+1) Y z+
      eval (jetArguments (r+d) Y z) R=0 := by
    induction d with
    | zero =>
      refine ⟨lowerJetDerivative P,?_⟩
      intro z hz
      have h := (first_separant_derivative P (hY z hz)).deriv
      have he : (fun w => eval (jetArguments r Y w) P)=ᶠ[𝓝 z] fun _ => (0:ℂ) := Filter.eventually_of_mem (hU.mem_nhds hz) (fun u hu => hP u hu)
      exact h.symm.trans (he.deriv_eq.trans (deriv_const z 0))
    | succ d ih =>
      obtain ⟨R,hR⟩ := ih
      let m := r+d
      let D : MvPolynomial (Fin ((m+1)+2)) ℂ := liftJetPolynomial (show r+1≤m+1 by dsimp [m]; omega) (totalJetDerivative S)
      let Q := D*X (Fin.last (m+2))+totalJetDerivative R
      refine ⟨Q,?_⟩
      intro z hz
      have hy := hY z hz
      let V := fun w => eval (jetArguments r Y w) S
      let W := fun w => iteratedDeriv (m+1) Y w
      let T := fun w => eval (jetArguments m Y w) R
      have he : (fun w => V w*W w+T w)=ᶠ[𝓝 z] fun _ => (0:ℂ) := Filter.eventually_of_mem (hU.mem_nhds hz) (fun u hu => hR u hu)
      have hV : HasDerivAt V (eval (jetArguments (r+1) Y z) (totalJetDerivative S)) z := total_jet_derivative S hy
      have hW : HasDerivAt W (iteratedDeriv (m+2) Y z) z := by
        change HasDerivAt (iteratedDeriv (m+1) Y) (iteratedDeriv ((m+1)+1) Y z) z
        rw [iteratedDeriv_succ (n:=m+1)]
        exact (analytic_energy_derivative hy (m+1)).differentiableAt.hasDerivAt
      have hT : HasDerivAt T (eval (jetArguments (m+1) Y z) (totalJetDerivative R)) z := total_jet_derivative R hy
      have h := ((hV.mul hW).add hT).deriv
      have he₀ : deriv (fun w => V w*W w+T w) z=0 := he.deriv_eq.trans (deriv_const z 0)
      change deriv (fun w => V w*W w+T w) z=_ at h
      rw [h] at he₀
      change V z*iteratedDeriv (m+2) Y z+eval (jetArguments (m+1) Y z) Q=0
      simp only [Q,D,map_add,map_mul,eval_X,lift_jet_evaluation,highest_jet_argument]
      change V z*iteratedDeriv (m+2) Y z+(eval (jetArguments (r+1) Y z) (totalJetDerivative S)*W z+
        eval (jetArguments (m+1) Y z) (totalJetDerivative R))=0
      linear_combination he₀
  intro k hk
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show r+1≤k from hk)
  rw [show r+1+d=r+d+1 by omega,Nat.add_sub_cancel]
  exact H d

end
end LinIsing.ISO
