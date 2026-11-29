import IsingCommon.UISDCChartDifferential

/-! The bona fide chart (h,B) in the original K variables. Its Jacobian in
(z,w), as printed in the manuscript, differs by the physical doubling. -/
noncomputable section
namespace LinIsing.UISDC.RegularFace
open Set Complex
open scoped Topology

def doubleMap (K : Coupling) : Coupling := (z K,w K)
def halveMap (K : Coupling) : Coupling := (K.1/2,K.2/2)

def doubleHomeo : Coupling ≃ₜ Coupling where
  toFun := doubleMap
  invFun := halveMap
  left_inv K := by ext1 <;> simp [doubleMap,halveMap,z,w]
  right_inv K := by ext1 <;> dsimp [doubleMap,halveMap,z,w] <;> ring
  continuous_toFun := by unfold doubleMap z w;fun_prop
  continuous_invFun := by unfold halveMap;fun_prop

def shear (e : ℝ) (X : Coupling) : Coupling := (X.1-(e:ℂ)*X.2,X.2)

def shearHomeo (e : ℝ) : Coupling ≃ₜ Coupling where
  toFun := shear e
  invFun := shear (-e)
  left_inv X := by ext1 <;> simp [shear]
  right_inv X := by ext1 <;> simp [shear]
  continuous_toFun := by unfold shear;fun_prop
  continuous_invFun := by unfold shear;fun_prop

def edgeChart (e : ℝ) (K : Coupling) : Coupling := shear e (Frontier.ratioC K,Frontier.ratioB K)

theorem doubled_jacobian (K : Coupling) (hS : S K≠0) :
    Doubled.transferJacobian (z K,w K)=(p K^2-1)/S K^3 :=
  Doubled.transferJacobian_eq hS

theorem double_analytic (K : Coupling) : AnalyticAt ℂ doubleMap K :=
  (analyticAt_const.mul analyticAt_fst).prod (analyticAt_const.mul analyticAt_snd)

theorem halve_analytic (K : Coupling) : AnalyticAt ℂ halveMap K :=
  analyticAt_fst.div_const.prod analyticAt_snd.div_const

theorem shear_analytic (e : ℝ) (X : Coupling) : AnalyticAt ℂ (shear e) X :=
  (analyticAt_fst.sub (analyticAt_const.mul analyticAt_snd)).prod analyticAt_snd

theorem physical_edge_chart {K : Coupling} (e : ℝ) (hS : S K≠0) (hp : p K^2≠1) :
    ∃ g : OpenPartialHomeomorph Coupling Coupling,K∈g.source ∧
      (g : Coupling→Coupling)=edgeChart e ∧ AnalyticAt ℂ g K ∧ AnalyticAt ℂ g.symm (g K) := by
  obtain ⟨f,hK,hf,h₁,h₂⟩ := Doubled.exists_transfer_localAnalyticEquiv (K:=doubleMap K) hS hp
  let d := doubleHomeo.toOpenPartialHomeomorph
  let s := (shearHomeo e).toOpenPartialHomeomorph
  let g := (d.trans f).trans s
  have fe (X : Coupling) : f X=Doubled.transferChart X := congrFun hf X
  have hcomp : (g : Coupling→Coupling)=edgeChart e := by
    funext x
    change shear e (f (doubleMap x))=edgeChart e x
    rw [fe]
    rfl
  refine ⟨g,⟨⟨Set.mem_univ _,hK⟩,Set.mem_univ _⟩,hcomp,?_,?_⟩
  · exact (shear_analytic e _).comp (h₁.comp (double_analytic K))
  · have he : shear (-e) (g K)=f (doubleMap K) := (shearHomeo e).left_inv _
    have hA : AnalyticAt ℂ f.symm (shear (-e) (g K)) := by
      rw [he,fe];exact h₂
    exact (halve_analytic _).comp (hA.comp (shear_analytic (-e) _))

end LinIsing.UISDC.RegularFace
