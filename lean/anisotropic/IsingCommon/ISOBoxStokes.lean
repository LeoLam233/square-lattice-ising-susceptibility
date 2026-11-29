import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-! Cubical Stokes for closed differential forms on a real parameter box.
The face integrals carry the induced alternating orientations. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators

abbrev ParameterBox (n : ℕ) := Fin n → ℝ
def coordinateBasis {n : ℕ} (i : Fin n) : ParameterBox n := Pi.single i 1

def orientedFormFace {m : ℕ} (ω : ParameterBox (m+1) → ContinuousAlternatingMap ℝ (ParameterBox (m+1)) ℂ (Fin m))
    (i : Fin (m+1)) (z : ParameterBox (m+1)) : ℂ :=
  (-1:ℤ)^i.val • ω z (i.removeNth coordinateBasis)

theorem closed_form_box_boundary {m : ℕ} {a b : ParameterBox (m+1)} (hle : a≤b)
    {ω : ParameterBox (m+1) → ContinuousAlternatingMap ℝ (ParameterBox (m+1)) ℂ (Fin m)}
    (hω : ∀ z∈Icc a b, DifferentiableAt ℝ ω z)
    (hclosed : ∀ z∈Icc a b,extDeriv ω z coordinateBasis=0) :
    (∑ i : Fin (m+1),
      ((∫ r in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), orientedFormFace ω i (i.insertNth (b i) r)) -
       (∫ r in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), orientedFormFace ω i (i.insertNth (a i) r))))=0 := by
  let F := orientedFormFace ω
  let D := fun (i : Fin (m+1)) (z : ParameterBox (m+1)) => fderiv ℝ (F i) z
  have hE (i : Fin (m+1)) (z : ParameterBox (m+1)) (hz : z∈Icc a b) :
      DifferentiableAt ℝ (fun w => ω w (i.removeNth coordinateBasis)) z :=
    ((hω z hz).hasFDerivAt.continuousAlternatingMap_apply_const _).differentiableAt
  have hF (i : Fin (m+1)) (z : ParameterBox (m+1)) (hz : z∈Icc a b) : HasFDerivAt (F i) (D i z) z :=
    ((hE i z hz).const_smul ((-1:ℤ)^i.val)).hasFDerivAt
  have hD (z : ParameterBox (m+1)) (hz : z∈Icc a b) : (∑ i,D i z (coordinateBasis i))=0 := by
    rw [←hclosed z hz,extDeriv_apply (hω z hz)]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun L : ParameterBox (m+1) →L[ℝ] ℂ => L (coordinateBasis i)) ((hE i z hz).hasFDerivAt.const_smul ((-1:ℤ)^i.val)).fderiv
  have hI : IntegrableOn (fun z => ∑ i,D i z (coordinateBasis i)) (Icc a b) := by
    apply (integrable_zero (μ:=volume.restrict (Icc a b)) (ε':=ℂ)).congr
    exact ae_restrict_of_forall_mem measurableSet_Icc (fun z hz => (hD z hz).symm)
  have hst := integral_divergence_of_hasFDerivAt_off_countable' a b hle F D ∅ countable_empty
    (fun i z hz => (hF i z hz).continuousAt.continuousWithinAt)
    (fun z hz i => hF i z ⟨fun j => (mem_univ_pi.mp hz.1 j).1.le,fun j => (mem_univ_pi.mp hz.1 j).2.le⟩) hI
  rw [←hst]
  apply setIntegral_eq_zero_of_forall_eq_zero
  exact hD

end
end LinIsing.ISO
