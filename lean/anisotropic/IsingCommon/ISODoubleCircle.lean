import IsingCommon.ISODoubleGeometry
import IsingCommon.ISOCauchy

/-! The actual normalized two-circle integral of ISO 187–200 and its
exchange symmetry, on equal radii in both families. -/
namespace LinIsing.ISO

noncomputable section
open Set MeasureTheory
open scoped Topology BigOperators

def doubleDensity {n : ℕ} (A B : ℕ) (E : ℂ) (v w : Fin n → ℂ) : ℂ :=
  pairProduct (fun i j => pairH (v i) (v j)*pairH (w i) (w j)) *
    ∏ i, (v i^A*w i^B)/(E-spectralTrace (v i)-spectralTrace (w i))

def doubleCircleCoefficient (n A B : ℕ) (ρ : ℝ) (E : ℂ) : ℂ :=
  ((n.factorial:ℂ)*(2*(Real.pi:ℂ))^(2*n))⁻¹ *
    ∫ x in angularCube n ×ˢ angularCube n,
      doubleDensity A B E (fun i => siteCirclePoint ρ (x.1 i)) (fun i => siteCirclePoint ρ (x.2 i))

theorem doubleDensity_swap {n : ℕ} (A B : ℕ) (E : ℂ) (v w : Fin n → ℂ) :
    doubleDensity A B E v w=doubleDensity B A E w v := by
  unfold doubleDensity
  have h (i j : Fin n) : pairH (v i) (v j)*pairH (w i) (w j)=pairH (w i) (w j)*pairH (v i) (v j) := mul_comm _ _
  simp_rw [h]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [mul_comm (v i^A),sub_sub,sub_sub,add_comm]

theorem doubleCircleCoefficient_swap (n A B : ℕ) (ρ : ℝ) (E : ℂ) :
    doubleCircleCoefficient n A B ρ E=doubleCircleCoefficient n B A ρ E := by
  unfold doubleCircleCoefficient
  congr 1
  let X := Fin n → ℝ
  let T := angularCube n ×ˢ angularCube n
  let f := fun x : X × X => doubleDensity B A E (fun i => siteCirclePoint ρ (x.1 i)) (fun i => siteCirclePoint ρ (x.2 i))
  have hp : MeasurePreserving (Prod.swap : X×X → X×X) volume volume := by
    rw [Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap
  have he : MeasurableEmbedding (Prod.swap : X×X → X×X) := (MeasurableEquiv.prodComm : X×X ≃ᵐ X×X).measurableEmbedding
  have ht : (Prod.swap : X×X → X×X) ⁻¹' T=T := by ext x; exact and_comm
  have h := hp.setIntegral_preimage_emb he f T
  rw [ht] at h
  change (∫ x in T, doubleDensity A B E (fun i => siteCirclePoint ρ (x.1 i)) (fun i => siteCirclePoint ρ (x.2 i))) = ∫ x in T, f x
  rw [←h]
  exact setIntegral_congr_fun ((cube_compact n).measurableSet.prod (cube_compact n).measurableSet) (fun x _ => doubleDensity_swap A B E _ _)

end
end LinIsing.ISO
