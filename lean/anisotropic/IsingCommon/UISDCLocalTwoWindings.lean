import IsingCommon.UISDCLocalWindingReflection
import IsingCommon.UISDCLocalPoleSeparation

/-! Reflection exchanges the two genuine moving-root equations,
continues their zeros on the same disk and transfers the original full
complex residue density with the independent physical measure. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric MeasureTheory
open IsingBulk.AnisoF002.NegativeHT.Angular
open scoped Topology BigOperators

def reflectedField {s n : ℕ} (F : Family s) (η : Fin s→ℂ) (v : Fin n→ℂ) :=
  centeredPhaseAverage n (physicalScalar F η) ((phase F:ℂ)*I) (-windingCenter n) v

theorem reflected_winding_field {s n : ℕ} (F : Family s) (η : Fin s→ℂ) (v : Fin n→ℂ) :
    reflectedField F η v=windingField F η (-v) := by
  funext z
  unfold reflectedField windingField centeredPhaseAverage
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  change edgeDispersion _ _ z (-windingCenter n+v i)=edgeDispersion _ _ z (windingCenter n+ -v i)
  rw [show -windingCenter n+v i= -(windingCenter n+ -v i) by ring,edge_dispersion_even]

theorem actual_winding_reflection {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ} (hη : η∈parameterSet F) :
    ∃ r>0,∃ σ>0,∀ᶠ d : ℕ in atTop,∃ T : complexPlane (d+1)→ℂ,
      let U := shapeBall (d+1) σ
      let W := windingRegion d σ
      AnalyticOnNhd ℂ T U ∧ AnalyticOnNhd ℂ (fun x => T (-x)) U ∧
      (∀ v∈W,let w := complexify v
        let t := T (-w)
        t∈ball (tau (d+1):ℂ) r ∧ 0<t.re ∧ reflectedField F η (w:Fin (d+1)→ℂ) t=0 ∧
        deriv (reflectedField F η (w:Fin (d+1)→ℂ)) t≠0 ∧
        ∀ z∈closedBall (tau (d+1):ℂ) r,reflectedField F η (w:Fin (d+1)→ℂ) z=0 → z=t) ∧
      ∀ j : ℕ,
        (∫ v in W,windingDensity F η j (-windingCenter (d+1)) (fun x => T (-x)) v ∂independentMeasure d)=
        (∫ v in W,windingDensity F η j (windingCenter (d+1)) T v ∂independentMeasure d) := by
  obtain ⟨r,hr,σ,hσ,h⟩ := real_pole_separation hF hη
  refine ⟨r,hr,σ,hσ,?_⟩
  filter_upwards [h] with d hd
  obtain ⟨T,hA,hT⟩ := hd
  refine ⟨T,hA,?_,?_,fun j => (first_two_winding_integrals F η j T σ).2⟩
  · intro v hv
    have hneg : -v∈shapeBall (d+1) σ := by
      change (∑ i,‖(-(v:Fin (d+1)→ℂ)) i‖^2)<σ
      simpa only [Pi.neg_apply,norm_neg] using (show (∑ i,‖(v:Fin (d+1)→ℂ) i‖^2)<σ from hv)
    exact (hA _ hneg).fun_comp_of_eq (f:=fun x => -x) analyticAt_id.neg rfl
  · intro v hv
    have hσv : ‖-v‖^2<σ := by
      rw [norm_neg]
      exact (show ‖v‖^2<σ-Real.pi^2/((d+1:ℕ):ℝ) from hv).trans_le (sub_le_self _ (by positivity))
    have hh := hT (-v) hσv
    rw [complexify_neg] at hh
    obtain ⟨h₁,h₂,h₃,_,_,_,_,h₄,h₅⟩ := hh
    simp only [reflected_winding_field,Submodule.coe_neg] at h₁ h₂ h₃ h₄ h₅ ⊢
    exact ⟨h₁,h₄,h₂,h₃,h₅⟩

end
end LinIsing.UISDC.Negative
