import IsingCommon.UISDCGibbsIntegerAverages

/-! Joint fixed spaces and genuine centered square averages for two
commuting Hilbert-space translations. -/
noncomputable section
namespace LinIsing.UISDC.Gibbs.IntegerShift
open Function Filter Set
open scoped BigOperators Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem commuting_projection (U : IntegerShift E) (T : E →ₗᵢ[ℝ] E)
    (h : ∀ j x,T (U.translate j x)=U.translate j (T x)) (x : E) :
    T (U.projection x)=U.projection (T x) := by
  have eq (L : ℕ) : T (U.centered L x)=U.centered L (T x) := by
    unfold centered
    simp only [map_smul,map_sum,h]
  exact tendsto_nhds_unique ((T.continuous.tendsto _).comp (U.centered_tendsto x))
    ((U.centered_tendsto (T x)).congr (fun L => (eq L).symm))

theorem projection_test (U : IntegerShift E) (x w : E) (hw : U.forward w=w) :
    inner ℝ (U.projection x) w=inner ℝ x w := by
  let K := U.forward.eqLocus (1:E→L[ℝ]E)
  let w' : K := ⟨w,hw⟩
  exact K.inner_orthogonalProjectionOnto_eq_of_mem_right w' x

/-- The projections characterize the genuine simultaneous translation
projection by fixedness under every power and by the orthogonality test. -/
theorem square_projection (U V : IntegerShift E)
    (h : ∀ i j x,V.translate j (U.translate i x)=U.translate i (V.translate j x)) (x : E) :
    let z := U.projection (V.projection x)
    Tendsto (fun L : ℕ => U.centered L (V.centered L x)) atTop (𝓝 z) ∧
    (∀ i,U.translate i z=z) ∧ (∀ j,V.translate j z=z) ∧
    (∀ w,U.forward w=w → V.forward w=w → inner ℝ z w=inner ℝ x w) := by
  dsimp only
  refine ⟨?_,U.projection_fixed _,?_,?_⟩
  · apply (U.centered_tendsto (V.projection x)).congr_dist
    apply squeeze_zero (fun _ => dist_nonneg) (fun L => U.centered_contraction L _ _)
    simpa only [dist_comm] using tendsto_iff_dist_tendsto_zero.mp (V.centered_tendsto x)
  · intro j
    rw [U.commuting_projection (V.translate j) (fun i w => h i j w),V.projection_fixed]
  · intro w hu hv
    rw [U.projection_test _ _ hu,V.projection_test _ _ hv]

end LinIsing.UISDC.Gibbs.IntegerShift
