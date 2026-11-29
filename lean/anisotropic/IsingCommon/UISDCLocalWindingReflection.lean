import IsingCommon.UISDCLocalRealWinding

/-! Reflection acts on each physical angular factor before integration.
The symmetric first-winding real shape ball carries the actual independent
Lebesgue measure on H0, including the Jacobian already fixed in A.2. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric MeasureTheory
open IsingBulk.AnisoF002.NegativeHT.Angular
open scoped Topology BigOperators

theorem reflected_phase_sum {n : ℕ} (φ : ℝ) (B : ℂ→ℂ) (z : ℂ) (q : Fin n→ℂ) :
    edgeGamma φ B z (-q)=edgeGamma φ B z q := by
  simp [edgeGamma,edge_dispersion_even]

theorem reflected_weight {n : ℕ} (φ : ℝ) (B : ℂ→ℂ) (l z : ℂ) (q : Fin n→ℂ) :
    edgeWeight φ B l z (-q)=edgeWeight φ B l z q := by
  unfold edgeWeight
  simp only [Pi.neg_apply,edge_dispersion_even,show ∀ x y : ℂ,(-x- -y)/2= -((x-y)/2) by intro x y;ring,Complex.sin_neg,neg_sq]

def orientedDensity {n : ℕ} (φ : ℝ) (B : ℂ→ℂ) (l : ℂ→ℂ) (q : Fin n→ℂ) (z : ℂ) (j : ℕ) :=
  (-2)*edgeWeight φ B (l z) z q / deriv (fun t => edgeGamma φ B t q) z / z^(j+1)

theorem orientedDensity_neg {n : ℕ} (φ : ℝ) (B : ℂ→ℂ) (l : ℂ→ℂ) (q : Fin n→ℂ) (z : ℂ) (j : ℕ) :
    orientedDensity φ B l (-q) z j=orientedDensity φ B l q z j := by
  simp only [orientedDensity,reflected_weight,reflected_phase_sum]

def shapeAngles {d : ℕ} (c : ℂ) (v : constrainedPlane d) (i : Fin (d+1)) := c+(complexify v:Fin (d+1)→ℂ) i

theorem reflected_shape_angles {d : ℕ} (c : ℂ) (v : constrainedPlane d) :
    shapeAngles (-c) (-v)= -(shapeAngles c v) := by
  funext i
  simp only [shapeAngles,complexify_neg,Submodule.coe_neg,Pi.neg_apply,neg_add]

def windingDensity {s d : ℕ} (F : Family s) (η : Fin s→ℂ) (j : ℕ) (c : ℂ) (T : complexPlane (d+1)→ℂ)
    (v : constrainedPlane d) := orientedDensity (phase F) (fun z => F.chart z η)
      (fun z => chosenLog F.logSheet (F.chart z η)) (shapeAngles c v) (T (complexify v)) j

theorem winding_reflection_at_shape {s d : ℕ} (F : Family s) (η : Fin s→ℂ) (j : ℕ)
    (T : complexPlane (d+1)→ℂ) (v : constrainedPlane d) :
    windingDensity F η j (-windingCenter (d+1)) (fun w => T (-w)) (-v)=
      windingDensity F η j (windingCenter (d+1)) T v := by
  simp only [windingDensity,reflected_shape_angles,complexify_neg,neg_neg,orientedDensity_neg]

def windingRegion (d : ℕ) (σ : ℝ) : Set (constrainedPlane d) :=
  {v | ‖v‖^2<σ-Real.pi^2/((d+1:ℕ):ℝ)}

theorem first_two_winding_integrals {s d : ℕ} (F : Family s) (η : Fin s→ℂ) (j : ℕ)
    (T : complexPlane (d+1)→ℂ) (σ : ℝ) :
    let p := windingDensity F η j (windingCenter (d+1)) T
    let m := windingDensity F η j (-windingCenter (d+1)) (fun w => T (-w))
    (IntegrableOn m (windingRegion d σ) (independentMeasure d) ↔ IntegrableOn p (windingRegion d σ) (independentMeasure d)) ∧
    (∫ v in windingRegion d σ,m v ∂independentMeasure d)=(∫ v in windingRegion d σ,p v ∂independentMeasure d) := by
  let p := windingDensity F η j (windingCenter (d+1)) T
  let m := windingDensity F η j (-windingCenter (d+1)) (fun w => T (-w))
  let ν := independentMeasure d
  let U := windingRegion d σ
  have he : (fun v : constrainedPlane d => -v) ⁻¹' U=U := by ext v;change ‖-v‖^2<_ ↔ ‖v‖^2<_;rw [norm_neg]
  have hP := Measure.measurePreserving_neg ν
  have hE := (Homeomorph.neg (constrainedPlane d)).measurableEmbedding
  have hfun : (fun v => m (-v))=p := funext (winding_reflection_at_shape F η j T)
  have hI := hP.integrableOn_comp_preimage hE (f:=m) (s:=U)
  have hR := hP.setIntegral_preimage_emb hE m U
  change (IntegrableOn m U ν↔IntegrableOn p U ν) ∧ (∫ v in U,m v ∂ν)=∫ v in U,p v ∂ν
  rw [he] at hI hR
  have hInt : IntegrableOn (fun v => m (-v)) U ν↔IntegrableOn m U ν := hI
  change (∫ v in U,m (-v) ∂ν)=∫ v in U,m v ∂ν at hR
  rw [hfun] at hInt hR
  exact ⟨hInt.symm,hR.symm⟩

end
end LinIsing.UISDC.Negative
