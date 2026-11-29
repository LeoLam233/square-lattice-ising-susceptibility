import IsingCommon.UISDCNoncollinearBound

/-! Holomorphy of the explicit retained quotient in all its complex
variables, including every coincidence locus. -/
noncomputable section
namespace LinIsing.UISDC.Noncollinear
open Set Metric Complex Cluster Negative
open scoped BigOperators

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem unordered_analytic {n : ℕ} {A : X→Pairs n} {x : X}
    (h : ∀ i j,AnalyticAt ℂ (fun y=>A y i j) x) :
    AnalyticAt ℂ (fun y=>ManuscriptCauchy.unordered (A y)) x :=
  Finset.analyticAt_fun_prod Finset.univ (fun j _=>Finset.analyticAt_fun_prod Finset.univ (fun _i _=>h _ j))

theorem filled_analytic (l k : ℕ) (neg : Bool) {h B logB : X→ℂ}
    {q : Fin (l+k)→X→ℂ} {x : X}
    (hh : AnalyticAt ℂ h x) (hB : AnalyticAt ℂ B x) (hl : AnalyticAt ℂ logB x)
    (hq : ∀ i,AnalyticAt ℂ (q i) x)
    (ha : ∀ i,AnalyticAt ℂ arcoshLift (W neg (h x) (B x) (q i x)))
    (hd : ∀ i j,1-rho neg (h x) (B x) (q i x)*rho neg (h x) (B x) (q j x)≠0) :
    AnalyticAt ℂ (fun y=>filledNumerator l k neg (h y) (B y) (logB y) (fun i=>q i y)) x := by
  let u := fun (i : Fin (l+k)) (y : X)=>rho neg (h y) (B y) (q i y)
  have hu (i) : AnalyticAt ℂ (u i) x := (upperRoot_analytic_of_germ (ha i)).comp_of_eq
    (hh.add (hB.mul (analyticAt_const.sub ((Complex.analyticAt_cos).comp (hq i))))) rfl
  have hden (i j) : AnalyticAt ℂ (fun y=>1-u i y*u j y) x := analyticAt_const.sub ((hu i).mul (hu j))
  have hdiv (i j) : AnalyticAt ℂ (fun y=>dividedPair neg (h y) (B y) (q i y) (q j y)) x :=
    ((((analyticAt_const.mul hB).mul (hu i)).mul (hu j))).div ((hden i j).pow 2) (pow_ne_zero 2 (hd i j))
  have hpair (i j) : AnalyticAt ℂ (fun y=>pair neg (h y) (B y) (q i y) (q j y)) x := by
    simp_rw [sine_pair]
    exact ((Complex.analyticAt_sin.comp (((hq i).sub (hq j)).div_const)).pow 2).mul (hdiv i j)
  have hone (i) : AnalyticAt ℂ (fun y=>ISO.oneBody (u i y)) x :=
    (analyticAt_const.mul (hu i)).div (analyticAt_const.sub ((hu i).pow 2))
      (by rw [pow_two];exact hd i i)
  apply AnalyticAt.mul (((analyticAt_const.mul hl).div_const).cexp.mul (Finset.analyticAt_fun_prod Finset.univ (fun i _=>hone i)))
  apply AnalyticAt.mul
  · apply AnalyticAt.mul
    · exact unordered_analytic (fun i j : Fin l=>hdiv (i.castAdd k) (j.castAdd k))
    · exact Finset.analyticAt_fun_prod Finset.univ (fun j _=>Finset.analyticAt_fun_prod Finset.univ (fun i _=>hpair (i.castAdd k) (j.natAdd l)))
  · exact unordered_analytic (fun i j : Fin k=>hpair (i.natAdd l) (j.natAdd l))

end LinIsing.UISDC.Noncollinear
