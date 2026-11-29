import IsingCommon.UISDCLocalShortestMomentum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Actual change of variables from the d independent torus angles to
their shortest displacements from pi. Translation on the circle preserves
restricted Lebesgue measure even when the selected representative jumps. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set MeasureTheory Real BoundaryJets.Tails
open scoped BigOperators

def halfTurn (x : ℝ) := transferShortAngle (x-π)

def independentHalfTurn {d : ℕ} (x : Fin d→ℝ) (i : Fin d) := halfTurn (x i)

theorem halfTurn_preserving :
    MeasurePreserving halfTurn (volume.restrict (Ioc (-π) π)) (volume.restrict (Ioc (-π) π)) := by
  let τ := 2*π
  let : Fact (0<τ) := ⟨two_pi_pos⟩
  let a := -π
  have hint : a+τ=π := by dsimp only [a,τ];ring
  have hp := AddCircle.measurePreserving_mk τ a
  have hr := measurePreserving_add_left (volume:Measure (AddCircle τ)) (-(π:AddCircle τ))
  have hp₂ : MeasurePreserving (Subtype.val : Ioc a (a+τ)→ℝ) (Measure.comap Subtype.val volume) (volume.restrict (Ioc a (a+τ))) := measurePreserving_subtype_coe measurableSet_Ioc
  have hs := hp₂.comp (AddCircle.measurePreserving_equivIoc τ (a:=a))
  let f := fun x : ℝ=>((AddCircle.equivIoc τ a) (-(π:AddCircle τ)+(x:AddCircle τ)):ℝ)
  have H : MeasurePreserving f (volume.restrict (Ioc a (a+τ))) (volume.restrict (Ioc a (a+τ))) := hs.comp (hr.comp hp)
  have he (x : ℝ) : f x=halfTurn x := by
    change ((AddCircle.equivIoc τ a) (-(π:AddCircle τ)+(x:AddCircle τ)):ℝ)=_
    have hrot : -(π:AddCircle τ)+(x:AddCircle τ)=((x-π:ℝ):AddCircle τ) := by rw [QuotientAddGroup.mk_sub,sub_eq_add_neg,add_comm]
    rw [hrot]
    rfl
  rw [funext he,hint] at H
  exact H

theorem independentHalfTurn_preserving (d : ℕ) :
    MeasurePreserving (independentHalfTurn (d:=d)) (volume.restrict (fundamentalCube d)) (volume.restrict (fundamentalCube d)) := by
  have H := measurePreserving_pi (fun _ : Fin d=>volume.restrict (Ioc (-π) π)) (fun _ : Fin d=>volume.restrict (Ioc (-π) π)) (fun _=>halfTurn_preserving)
  unfold fundamentalCube independentHalfTurn
  rw [volume_pi,Measure.restrict_pi_pi]
  exact H

theorem independentHalfTurn_integral {d : ℕ} {f : (Fin d→ℝ)→ℂ} (hm : Measurable f) :
    (∫ x in fundamentalCube d,f (independentHalfTurn x))=∫ y in fundamentalCube d,f y := by
  let T := independentHalfTurn (d:=d)
  let μ := volume.restrict (fundamentalCube d)
  have h : MeasurePreserving T μ μ := independentHalfTurn_preserving d
  have he := integral_map h.measurable.aemeasurable (hm.aestronglyMeasurable (μ:=μ.map T))
  rw [h.map_eq] at he
  exact he.symm

end
end LinIsing.UISDC.Negative
