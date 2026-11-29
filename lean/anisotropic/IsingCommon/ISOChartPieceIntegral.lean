import IsingCommon.ISOCutoffTopPole
import IsingCommon.ISOChartPullback

/-! Translate each smooth collision cutoff from the original Haar cube
to its genuine centered quadratic window, without any Jacobian change.
The integrand equals the actual divided numerator over its physical
denominator on a product neighborhood of energy and real chart coordinates. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric MeasureTheory
open scoped Topology BigOperators

def weightedChartKernel {m : ℕ} (σ : Sign) (x q : ℝ) (L : ℂ) (R : ℝ) (η : ℂ) (y : Fin m → ℝ) : ℂ :=
  (collisionCutoff 0 R y:ℂ)*(planeVandermonde (realTangentMap y):ℂ)*
    (chartB σ x q L (η,complexTangent (independentAngles y))/chartD σ x q L (η,complexTangent (independentAngles y)))
def localChartIntegral (m : ℕ) (σ : Sign) (x q : ℝ) (L : ℂ) (R : ℝ) (η : ℂ) : ℂ :=
  ∫ y in chartWindow m R,weightedChartKernel σ x q L R η y

theorem norm_independent_le_plane {m : ℕ} (y : Fin m → ℝ) : ‖y‖≤‖realTangentMap y‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  simpa only [Real.norm_eq_abs,sub_zero,chartRadius_zero] using coordinate_le_chartRadius 0 y i

theorem collisionCutoff_translation {m : ℕ} (q R : ℝ) (y : Fin m → ℝ) :
    collisionCutoff q R (centerVector m q+y)=collisionCutoff 0 R y := by
  unfold collisionCutoff chartQuadratic
  simp [centerVector,Pi.add_apply]

theorem finite_chart_piece_identity {m : ℕ} {σ : Sign} {x q : ℝ} (hx : 0<x) (h₂ : x<2)
    (hc : isCollision σ x (m+1) q) (v : ℝ) :
    ∀ᶠ R in 𝓝[>] (0:ℝ), ∃ ρ>0,∀ η∈ball (0:ℂ) ρ,
      regularGraphIntegral σ x v (angularCube m) (collisionCutoff q R) ((x:ℂ)+η)=
        localChartIntegral m σ x q (1+(v:ℂ)*I) R η := by
  obtain ⟨ρ,hρ,hall⟩ := Metric.mem_nhds_iff.mp (physical_chart_density_germ hx h₂ hc v)
  have hq : |q|<Real.pi := hc.1.trans_le (Real.arccos_le_pi _)
  have hR : ∀ᶠ R in 𝓝[>] (0:ℝ),R<min ρ (Real.pi-|q|) := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_min hρ (sub_pos.mpr hq)))
  filter_upwards [hR,self_mem_nhdsWithin] with R hR hp
  have hRp : 0<R := hp
  refine ⟨ρ,hρ,?_⟩
  intro η hη
  let c := centerVector m q
  let K := chartWindow m R
  let T := (fun a => a-c) ⁻¹' K
  let F := fun a : Fin m → ℝ => (collisionCutoff q R a:ℂ)*spatialVolume (sectionBulk σ ((x:ℂ)+η)) (profileHomotopy σ (periodicContourProfile x)) v a
  have hsub : T⊆angularCube m := by
    intro a ha
    apply mem_univ_pi.mpr
    intro i
    have hb := coordinate_le_chartRadius q a i
    have hrad : chartRadius q a≤R := chartWindow_mem.mp ha
    have hangle := (abs_add_le q (a i-q)).trans (add_le_add le_rfl (hb.trans hrad))
    rw [show q+(a i-q)=a i by ring] at hangle
    exact abs_le.mp (hangle.trans (by linarith [hR.trans_le (min_le_right _ _)]))
  have hzero (a : Fin m → ℝ) (ha : a∈angularCube m \ T) : F a=0 := by
    have hnot : ¬‖realTangentMap (a-c)‖≤R := fun h => ha.2 (chartWindow_mem.mpr h)
    simp only [F,collisionCutoff_outside hRp (le_of_lt (lt_of_not_ge hnot)),ofReal_zero,zero_mul]
  have hi := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ:=volume) (cube_compact m).measurableSet hsub hzero
  have ht : (fun y : Fin m → ℝ => c+y) ⁻¹' T=K := by
    ext y; change c+y-c∈K ↔ y∈K; rw [add_sub_cancel_left]
  have hmove := (measurePreserving_add_left (volume : Measure (Fin m → ℝ)) c).setIntegral_preimage_emb (measurableEmbedding_addLeft c) F T
  rw [ht] at hmove
  change haarFactor (m+1)*(∫ a in angularCube m,F a)=_
  rw [hi,←hmove,←integral_const_mul]
  apply setIntegral_congr_fun (chartWindow_compact m R).measurableSet
  intro y hy
  have hyρ : ‖y‖<ρ := ((norm_independent_le_plane y).trans (chartWindow_mem.mp hy)).trans_lt (hR.trans_le (min_le_left _ _))
  have hpar : (η,y)∈ball (0 : ℂ × (Fin m → ℝ)) ρ := by
    rw [mem_ball,dist_zero_right]; exact max_lt (by simpa only [mem_ball,dist_zero_right] using hη) hyρ
  have he := hall hpar
  change haarFactor (m+1)*((collisionCutoff q R (c+y):ℂ)*spatialVolume _ _ v (c+y))=weightedChartKernel σ x q _ R η y
  rw [collisionCutoff_translation, mul_left_comm,he]
  unfold weightedChartKernel; ring

end
end LinIsing.ISO
