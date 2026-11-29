import IsingCommon.ISOSignedJets

/-! The chain/product rule at arbitrary order. The coefficient of f^(k)
is a(s)φ'(s)^k; every other term involves only lower derivatives of f.
The coefficient functions are analytic wherever a and φ are analytic. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators

def chainCoefficient (a φ : ℂ → ℂ) : ℕ → ℕ → ℂ → ℂ
  | 0,j => if j=0 then a else 0
  | k+1,0 => deriv (chainCoefficient a φ k 0)
  | k+1,j+1 => fun z => deriv (chainCoefficient a φ k (j+1)) z+chainCoefficient a φ k j z*deriv φ z

theorem chain_coefficient_zero (a φ : ℂ → ℂ) {k j : ℕ} (h : k<j) : chainCoefficient a φ k j=0 := by
  induction k generalizing j with
  | zero => simp [chainCoefficient,Nat.ne_of_gt h]
  | succ k ih =>
    cases j with
    | zero => omega
    | succ j => funext z; simp [chainCoefficient,ih (j:=j+1) (by omega),ih (j:=j) (by omega)]

theorem chain_coefficient_leading (a φ : ℂ → ℂ) (k : ℕ) (z : ℂ) :
    chainCoefficient a φ k k z=a z*(deriv φ z)^k := by
  induction k with
  | zero => simp [chainCoefficient]
  | succ k ih =>
    simp only [chainCoefficient,chain_coefficient_zero a φ (Nat.lt_succ_self k),deriv_zero,Pi.zero_apply,zero_add,ih,pow_succ]
    ring

theorem chain_coefficient_analytic {a φ : ℂ → ℂ} {z : ℂ} (ha : AnalyticAt ℂ a z) (hφ : AnalyticAt ℂ φ z)
    (k j : ℕ) : AnalyticAt ℂ (chainCoefficient a φ k j) z := by
  induction k generalizing j with
  | zero =>
    by_cases h : j=0
    · simpa [chainCoefficient,h] using ha
    · simp [chainCoefficient,h]; exact analyticAt_const
  | succ k ih =>
    cases j with
    | zero => exact (ih 0).deriv
    | succ j => exact (ih (j+1)).deriv.add ((ih j).mul hφ.deriv)

theorem analytic_energy_derivative {f : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ f z) (j : ℕ) :
    AnalyticAt ℂ (iteratedDeriv j f) z := by
  induction j with
  | zero => simpa using h
  | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem sum_shift_if_last_zero (g : ℕ → ℂ) (k : ℕ) (h : g (k+1)=0) :
    ∑ j∈Finset.range (k+1),g j=g 0+∑ j∈Finset.range (k+1),g (j+1) := by
  have hl := Finset.sum_range_succ g (k+1)
  have hr := Finset.sum_range_succ' g (k+1)
  rw [h,add_zero] at hl
  rw [←hl,hr,add_comm]

theorem chain_sum_step (a φ : ℂ → ℂ) (z : ℂ) (k : ℕ) (F : ℕ → ℂ) :
    (∑ j∈Finset.range (k+1),(deriv (chainCoefficient a φ k j) z*F j+
      chainCoefficient a φ k j z*deriv φ z*F (j+1)))=
      ∑ j∈Finset.range (k+2),chainCoefficient a φ (k+1) j z*F j := by
  let d := fun j => deriv (chainCoefficient a φ k j) z*F j
  let s := fun j => chainCoefficient a φ k j z*deriv φ z*F (j+1)
  have hd : d (k+1)=0 := by simp [d,chain_coefficient_zero a φ (Nat.lt_succ_self k)]
  have he : (∑ j∈Finset.range (k+2),chainCoefficient a φ (k+1) j z*F j)=d 0+
      ∑ j∈Finset.range (k+1),(d (j+1)+s j) := by
    rw [Finset.sum_range_succ' _ (k+1)]
    simp only [chainCoefficient,add_mul,d,s]
    abel
  rw [he]
  change (∑ j∈Finset.range (k+1),(d j+s j))=_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,sum_shift_if_last_zero d k hd]
  abel

theorem analytic_product_chain_jet (a φ f : ℂ → ℂ) (k : ℕ) {z : ℂ}
    (ha : AnalyticAt ℂ a z) (hφ : AnalyticAt ℂ φ z) (hf : AnalyticAt ℂ f (φ z)) :
    iteratedDeriv k (fun s => a s*f (φ s)) z=
      ∑ j∈Finset.range (k+1),chainCoefficient a φ k j z*iteratedDeriv j f (φ z) := by
  induction k generalizing z with
  | zero => simp [chainCoefficient]
  | succ k ih =>
    have h : iteratedDeriv k (fun s => a s*f (φ s))=ᶠ[𝓝 z] (fun v => ∑ j∈Finset.range (k+1),chainCoefficient a φ k j v*iteratedDeriv j f (φ v)) := by
      filter_upwards [ha.eventually_analyticAt,hφ.eventually_analyticAt,hφ.continuousAt.tendsto.eventually hf.eventually_analyticAt] with s hs hψ hF
      exact ih hs hψ hF
    have hd (j : ℕ) : HasDerivAt (fun v => chainCoefficient a φ k j v*iteratedDeriv j f (φ v))
        (deriv (chainCoefficient a φ k j) z*iteratedDeriv j f (φ z)+
          chainCoefficient a φ k j z*deriv φ z*iteratedDeriv (j+1) f (φ z)) z := by
      have hc := (chain_coefficient_analytic ha hφ k j).differentiableAt.hasDerivAt
      have hF := ((analytic_energy_derivative hf j).differentiableAt.hasDerivAt.comp z hφ.differentiableAt.hasDerivAt)
      convert! hc.mul hF using 1
      simp only [iteratedDeriv_succ,Function.comp_apply]; ring
    rw [iteratedDeriv_succ,h.deriv_eq,(HasDerivAt.fun_sum (u:=Finset.range (k+1)) (fun j _ => hd j)).deriv]
    exact chain_sum_step a φ z k (fun j => iteratedDeriv j f (φ z))

end
end LinIsing.ISO
