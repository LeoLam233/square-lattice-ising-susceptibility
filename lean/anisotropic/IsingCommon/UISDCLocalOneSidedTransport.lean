import IsingCommon.UISDCLocalFormalTransport
import IsingCommon.UISDCLocalUnifiedTargets
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Finite-order chain and product rules on the actual side of a boundary.
Only inequalities for the indicator use shrinking Cauchy circles. The trace
identities are limits of finite Taylor-coefficient formulas in the interior. -/

namespace LinIsing.UISDC.Negative.Transport
noncomputable section
open Set Filter
open scoped Topology BigOperators

def jetAt (f : ℂ→ℂ) (z : ℂ) (j : ℕ) : ℂ := iteratedDeriv j f z/(j.factorial:ℂ)

def recentered (f : ℂ→ℂ) (z : ℂ) (u : ℂ) := f (z+u)-f z

theorem translated_taylor (f : ℂ→ℂ) (z : ℂ) :
    analyticTaylorCoefficient (fun u=>f (z+u))=jetAt f z := by
  funext j
  simp only [analyticTaylorCoefficient,jetAt,iteratedDeriv_comp_const_add,add_zero]

theorem jetAt_continuous {f : ℂ→ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (j : ℕ) :
    ContinuousAt (fun x=>jetAt f x j) z := by
  have h : ContinuousAt (iteratedDeriv j f) z := by
    simpa only [iteratedDeriv_eq_iterate] using (hf.iterated_deriv j).continuousAt
  exact h.div_const _

theorem recentered_analytic {g : ℂ→ℂ} {z : ℂ} (hg : AnalyticAt ℂ g z) :
    AnalyticAt ℂ (recentered g z) 0 :=
  (hg.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero _)).sub analyticAt_const

theorem recentered_taylor {g : ℂ→ℂ} {z : ℂ} (hg : AnalyticAt ℂ g z) (j : ℕ) :
    analyticTaylorCoefficient (recentered g z) j=if j=0 then 0 else jetAt g z j := by
  cases j with
  | zero => simp [analyticTaylorCoefficient,recentered]
  | succ m =>
    have ha : AnalyticAt ℂ (fun u : ℂ=>g (z+u)) 0 :=
      hg.fun_comp_of_eq (analyticAt_const.fun_add analyticAt_id) (add_zero z)
    unfold analyticTaylorCoefficient recentered jetAt
    rw [iteratedDeriv_fun_sub ha.contDiffAt (analyticAt_const (v:=g z)).contDiffAt,iteratedDeriv_comp_const_add]
    simp [iteratedDeriv_const]

theorem centered_taylor_tendsto {g : ℂ→ℂ} {z : ℂ} (hg : AnalyticAt ℂ g z) (j : ℕ) :
    Tendsto (fun x=>analyticTaylorCoefficient (recentered g x) j) (𝓝 z)
      (𝓝 (analyticTaylorCoefficient (recentered g z) j)) := by
  rw [recentered_taylor hg]
  by_cases hj : j=0
  · rw [ite_eq_left hj]
    exact tendsto_const_nhds.congr' (by filter_upwards [hg.eventually_analyticAt] with x hx;rw [recentered_taylor hx,ite_eq_left hj])
  · rw [ite_eq_right hj]
    exact (jetAt_continuous hg j).tendsto.congr' (by
      filter_upwards [hg.eventually_analyticAt] with x hx
      rw [recentered_taylor hx,ite_eq_right hj])

theorem jetAt_comp {f g : ℂ→ℂ} {z : ℂ} (hf : AnalyticAt ℂ f (g z)) (hg : AnalyticAt ℂ g z) :
    jetAt (f∘g) z=composeCoefficients (jetAt f (g z)) (analyticTaylorCoefficient (recentered g z)) := by
  let h := fun u : ℂ=>f (g z+u)
  have hh : AnalyticAt ℂ h 0 := hf.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero _)
  have hzero : recentered g z 0=0 := by simp [recentered]
  have he : h∘recentered g z=fun u : ℂ=>(f∘g) (z+u) := by
    funext u
    dsimp only [h,recentered,Function.comp_apply]
    congr 1
    abel
  rw [←translated_taylor f (g z),composeCoefficients_analytic hh (recentered_analytic hg) hzero,he,
    translated_taylor]

theorem jetAt_mul {u v : ℂ→ℂ} {z : ℂ} (hu : AnalyticAt ℂ u z) (hv : AnalyticAt ℂ v z) :
    jetAt (fun x=>u x*v x) z=cauchyProduct (jetAt u z) (jetAt v z) := by
  have hua : AnalyticAt ℂ (fun w : ℂ=>u (z+w)) 0 := hu.fun_comp_of_eq (analyticAt_const.fun_add analyticAt_id) (add_zero z)
  have hva : AnalyticAt ℂ (fun w : ℂ=>v (z+w)) 0 := hv.fun_comp_of_eq (analyticAt_const.fun_add analyticAt_id) (add_zero z)
  rw [←translated_taylor u z,←translated_taylor v z,cauchyProduct_analyticTaylorCoefficient hua hva]
  exact (translated_taylor (fun x=>u x*v x) z).symm

theorem jetAt_add {u v : ℂ→ℂ} {z : ℂ} (hu : AnalyticAt ℂ u z) (hv : AnalyticAt ℂ v z) (j : ℕ) :
    jetAt (fun x=>u x+v x) z j=jetAt u z j+jetAt v z j := by
  simp only [jetAt,iteratedDeriv_fun_add hu.contDiffAt hv.contDiffAt,add_div]

theorem tendsto_formal_composition {X : Type*} {l : Filter X} {a b : X→ℕ→ℂ} {A B : ℕ→ℂ}
    (ha : ∀ j,Tendsto (fun x=>a x j) l (𝓝 (A j))) (hb : ∀ j,Tendsto (fun x=>b x j) l (𝓝 (B j))) (j : ℕ) :
    Tendsto (fun x=>composeCoefficients (a x) (b x) j) l (𝓝 (composeCoefficients A B j)) := by
  simp only [composeCoefficients_formula]
  exact tendsto_finsetSum Finset.univ (fun c _=>(ha c.length).mul (tendsto_finsetProd Finset.univ (fun i _=>hb (c.blocksFun i))))

theorem tendsto_formal_product {X : Type*} {l : Filter X} {a b : X→ℕ→ℂ} {A B : ℕ→ℂ}
    (ha : ∀ j,Tendsto (fun x=>a x j) l (𝓝 (A j))) (hb : ∀ j,Tendsto (fun x=>b x j) l (𝓝 (B j))) (j : ℕ) :
    Tendsto (fun x=>cauchyProduct (a x) (b x) j) l (𝓝 (cauchyProduct A B j)) := by
  simp only [cauchyProduct_eq_sum]
  exact tendsto_finsetSum _ (fun k _=>(ha k).mul (hb (j-k)))

theorem sided_analytic_composition {f ψ : ℂ→ℂ} {z : ℂ} {l : Filter ℂ} {a : ℕ→ℂ}
    (hl : l≤𝓝 z) (hψ : AnalyticAt ℂ ψ z) (hf : ∀ᶠ x in l,AnalyticAt ℂ f (ψ x))
    (ha : ∀ j,Tendsto (fun x=>jetAt f (ψ x) j) l (𝓝 (a j))) (j : ℕ) :
    Tendsto (fun x=>jetAt (f∘ψ) x j) l (𝓝 (composeCoefficients a (analyticTaylorCoefficient (recentered ψ z)) j)) := by
  apply (tendsto_formal_composition ha (fun m=>(centered_taylor_tendsto hψ m).mono_left hl) j).congr'
  filter_upwards [hf,hψ.eventually_analyticAt.filter_mono hl] with x hx hψx
  exact (congrFun (jetAt_comp hx hψx) j).symm

theorem sided_physical_normalization {f ψ pref reg : ℂ→ℂ} {z : ℂ} {l : Filter ℂ} {a : ℕ→ℂ}
    (hl : l≤𝓝 z) (hψ : AnalyticAt ℂ ψ z) (hp : AnalyticAt ℂ pref z) (hr : AnalyticAt ℂ reg z)
    (hf : ∀ᶠ x in l,AnalyticAt ℂ f (ψ x))
    (ha : ∀ j,Tendsto (fun x=>jetAt f (ψ x) j) l (𝓝 (a j))) (j : ℕ) :
    Tendsto (fun x=>jetAt (Quantitative.transportedPhysical f pref ψ reg) x j) l
      (𝓝 (cauchyProduct (composeCoefficients a (analyticTaylorCoefficient (recentered ψ z))) (jetAt pref z) j+jetAt reg z j)) := by
  have hcomp := sided_analytic_composition hl hψ hf ha
  have hprod := tendsto_formal_product hcomp (fun m=>(jetAt_continuous hp m).tendsto.mono_left hl) j
  apply (hprod.add ((jetAt_continuous hr j).tendsto.mono_left hl)).congr'
  filter_upwards [hψ.eventually_analyticAt.filter_mono hl,hp.eventually_analyticAt.filter_mono hl,
    hr.eventually_analyticAt.filter_mono hl,hf] with x hψx hpx hrx hfx
  have hc := hfx.comp hψx
  change cauchyProduct (jetAt (f ∘ ψ) x) (jetAt pref x) j+jetAt reg x j=_
  rw [cauchyProduct_comm,←jetAt_mul hpx hc,←jetAt_add (hpx.fun_mul hc) hrx]
  rfl

end
end LinIsing.UISDC.Negative.Transport
