import IsingCommon.ISORegularSection
import IsingCommon.ISOWeightedGraphIntegral

/-! Every compact nonresonant portion of the fixed constrained graph has
a holomorphic physical integral across x, with any bounded measurable
angular cutoff and the actual determinant of the graph map. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric MeasureTheory
open scoped Topology BigOperators

def regularGraphIntegral {m : ℕ} (σ : Sign) (x v : ℝ) (K : Set (Fin m → ℝ)) (χ : (Fin m → ℝ) → ℝ) (E : ℂ) : ℂ :=
  haarFactor (m+1)*∫ a in K,(χ a:ℂ)*spatialVolume (sectionBulk σ E) (profileHomotopy σ (periodicContourProfile x)) v a

theorem physical_regular_graph_integral {m : ℕ} (hm : 0<m) (σ : Sign) {x : ℝ} (hx : 0<x) (h₂ : x<2)
    (hno : ∀ θ,onGrid σ (m+1) θ → x≠1+Real.cos θ) :
    ∃ s>0,∀ v∈Ioc 0 s,∀ K : Set (Fin m → ℝ), IsCompact K → K⊆angularCube m →
      (∀ a∈K,∀ q,isCollision σ x (m+1) q → a≠fun _ => q) →
      ∃ ρ>0,∀ χ : (Fin m → ℝ) → ℝ,Measurable χ → (∀ a∈K,0≤χ a ∧ χ a≤1) →
      AnalyticOnNhd ℂ (regularGraphIntegral σ x v K χ) (ball (x:ℂ) ρ) := by
  obtain ⟨s,hs,hT⟩ := physical_regular_section_tube σ hx h₂ hno
  refine ⟨s,hs,?_⟩
  intro v hv K hK hc hreg
  obtain ⟨ρ,hρ,hA⟩ := hT v hv K hK hc hreg
  refine ⟨ρ,hρ,?_⟩
  intro χ hχ hb
  let J := fun a : Fin m → ℝ => independentGraph σ x v a
  let B := fun a : Fin m → ℝ => (χ a:ℂ)*originalGraphJacobian σ x v a
  have hJ : Continuous J := (independent_graph_continuous σ hx h₂).comp (continuous_const.prodMk continuous_id)
  have hB : Measurable B := (Complex.continuous_ofReal.measurable.comp hχ).mul (originalGraphJacobian_measurable σ x v)
  obtain ⟨L,hL,hL'⟩ := originalGraphJacobian_ae_bound hm σ hx h₂ v
  have hBa : ∀ᵐ a ∂volume.restrict K,‖B a‖≤L := by
    filter_upwards [ae_restrict_mem (μ:=volume) hK.measurableSet,ae_restrict_of_ae hL'] with a ha hbound
    rw [show B a=(χ a:ℂ)*originalGraphJacobian σ x v a by rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hb a ha).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb a ha).2).trans hbound
  have hG := analytic_weighted_compact_graph hK hJ hB.aestronglyMeasurable hL.le hBa isOpen_ball (sectionJoint σ) (fun E hE a ha => hA a ha E hE)
  have he : regularGraphIntegral σ x v K χ=(fun E => haarFactor (m+1)*∫ a in K,B a*sectionJoint σ (E,J a)) := by
    funext E; unfold regularGraphIntegral; congr 1
    apply setIntegral_congr_fun hK.measurableSet
    intro a _
    change (χ a:ℂ)*spatialVolume (sectionBulk σ E) (profileHomotopy σ (periodicContourProfile x)) v a=B a*sectionJoint σ (E,J a)
    rw [spatialVolume_eq_product,profileHomotopy_physical]
    change (χ a:ℂ)*(_*originalGraphJacobian σ x v a)=(↑(χ a)*originalGraphJacobian σ x v a)*_
    dsimp [sectionJoint,J]; ring
  rw [he]
  exact fun E hE => analyticAt_const.mul (hG E hE)

end
end LinIsing.ISO
