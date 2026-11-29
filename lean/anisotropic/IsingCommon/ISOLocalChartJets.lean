import IsingCommon.ISOChartPieceIntegral
import IsingCommon.ISOIntegratedJets
import IsingCommon.ISOPositiveChart

/-! Energy differentiation is taken under the actual localized Haar
integral. The angular weight is independent of energy, including its
full Vandermonde. Every subcritical term has the manuscript's common
integrable bound across the closed upper half-disk. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric MeasureTheory
open scoped Topology BigOperators

def cutoffIntegral {m : ℕ} (R : ℝ) (G : ℂ → (Fin m → ℝ) → ℂ) (η : ℂ) : ℂ :=
  ∫ y in chartWindow m R,(collisionCutoff 0 R y:ℂ)*G η y

theorem near_chart_quotient_analytic {m : ℕ} {σ : Sign} {x q ε : ℝ} (hx : 0<x) (h₂ : x<2)
    (hc : isCollision σ x (m+1) q) (he : 0<ε) :
    let L := 1+(ε:ℂ)*I
    ∃ ρ>0,∀ η : ℂ,‖η‖<ρ → 0<η.im → ∀ y : Fin m → ℝ,‖y‖<ρ →
      AnalyticAt ℂ (chartB σ x q L) (η,complexTangent (independentAngles y)) ∧
      AnalyticAt ℂ (chartD σ x q L) (η,complexTangent (independentAngles y)) ∧
      chartD σ x q L (η,complexTangent (independentAngles y))≠0 := by
  let L := 1+(ε:ℂ)*I
  let A := fun w : ℂ × (Fin m → ℝ) => (w.1,independentAngles w.2)
  let Z := fun w : ℂ × (Fin m → ℝ) => (w.1,complexTangent (independentAngles w.2))
  have ha : Continuous A := continuous_fst.prodMk ((independentAngles_continuous m).comp continuous_snd)
  have hz : Continuous Z := continuous_fst.prodMk ((complexAngles_continuous (m+1)).comp ((independentAngles_continuous m).comp continuous_snd))
  have ha₀ : A 0=0 := by simp [A,independentAngles_zero]
  have hz₀ : Z 0=0 := by
    apply Prod.ext
    · rfl
    · change complexTangent (independentAngles (0 : Fin m → ℝ))=0
      rw [independentAngles_zero]; funext i; simp [complexTangent]
  obtain ⟨c,hc',hg⟩ := physical_chart_denominator_gap (Nat.succ_pos m) hx h₂ hc he
  have hA := (ha₀ ▸ ha.continuousAt : Tendsto A (𝓝 0) (𝓝 0)).eventually hg
  have hZ : Tendsto Z (𝓝 0) (𝓝 0) := hz₀ ▸ hz.continuousAt
  have hB := hZ.eventually (chartB_analytic (n:=m+1) σ L hx h₂ hc.1).eventually_analyticAt
  have hD := hZ.eventually (chartD_analytic (n:=m+1) σ L hx h₂ hc.1).eventually_analyticAt
  obtain ⟨ρ,hρ,hR⟩ := Metric.mem_nhds_iff.mp (hA.and (hB.and hD))
  refine ⟨ρ,hρ,?_⟩
  intro η hη hi y hy
  have h := hR (show (η,y)∈ball 0 ρ by rw [mem_ball,dist_zero_right]; exact max_lt hη hy)
  have hgap := h.1 (independentAngles_sum y) hi.le
  have hn : η≠0 := by intro h; rw [h] at hi; exact lt_irrefl _ hi
  have hh : 0<c*(‖η‖+tangentQ (independentAngles y)) := by rw [independentAngles_quadratic]; positivity
  exact ⟨h.2.1,h.2.2,norm_pos_iff.mp (hh.trans_le hgap)⟩

theorem physical_local_chart_jets {m : ℕ} {σ : Sign} {x q ε : ℝ} (hx : 0<x) (h₂ : x<2)
    (hc : isCollision σ x (m+1) q) (he : 0<ε) :
    let L := 1+(ε:ℂ)*I
    ∀ᶠ R in 𝓝[>] (0:ℝ),∃ ρ>0,∀ η : ℂ,‖η‖<ρ → 0<η.im → ∀ j : ℕ,
      iteratedDeriv j (localChartIntegral m σ x q L R) η=cutoffIntegral (m:=m) R (localDensityDerivative σ x q L j) η := by
  let L : ℂ := 1+(ε:ℂ)*I
  obtain ⟨ρ,hρ,hR⟩ := near_chart_quotient_analytic hx h₂ hc he
  have hsmall : ∀ᶠ R in 𝓝[>] (0:ℝ),R<ρ := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hρ)
  filter_upwards [hsmall] with R hsmall
  refine ⟨ρ,hρ,?_⟩
  intro η hη hi j
  let K := chartWindow m R
  let U := ball (0:ℂ) ρ ∩ openUpper
  let J := fun y : Fin m → ℝ => complexTangent (independentAngles y)
  let g := fun w : ChartParam (m+1) => chartB σ x q L w/chartD σ x q L w
  let b := fun y : Fin m → ℝ => (collisionCutoff 0 R y:ℂ)*(planeVandermonde (realTangentMap y):ℂ)
  have hJ : Continuous J := (complexAngles_continuous (m+1)).comp (independentAngles_continuous m)
  have hb : Continuous b := (continuous_ofReal.comp (collisionCutoff_smooth (d:=1) (m:=m) 0 R).continuous).mul
    (continuous_ofReal.comp (independentVandermonde_continuous m))
  have hu : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  have hK : IsCompact K := chartWindow_compact m R
  obtain ⟨B,hB⟩ := hK.bddAbove_image hb.norm.continuousOn
  have hBa : ∀ᵐ y ∂volume.restrict K,‖b y‖≤max 0 B := by
    filter_upwards [ae_restrict_mem (μ:=volume) hK.measurableSet] with y hy
    exact (hB ⟨y,hy,rfl⟩).trans (le_max_right _ _)
  have hG (z : ℂ) (hz : z∈U) (y : Fin m → ℝ) (hy : y∈K) : AnalyticAt ℂ g (z,J y) := by
    obtain ⟨h₁,h₂,h₃⟩ := hR z (by simpa only [mem_ball,dist_zero_right] using hz.1) hz.2 y
      (((norm_independent_le_plane y).trans (chartWindow_mem.mp hy)).trans_lt hsmall)
    exact h₁.div h₂ h₃
  have hj := iterated_weighted_graph_derivative hK hJ hb.aestronglyMeasurable (le_max_left 0 B) hBa hu j g hG
    (E:=η) (show η∈U from ⟨by simpa only [mem_ball,dist_zero_right] using hη,hi⟩)
  rw [show localChartIntegral m σ x q L R = (fun z => ∫ y in K,b y*g (z,J y)) from rfl,hj]
  apply setIntegral_congr_fun hK.measurableSet
  intro y _
  change ((collisionCutoff 0 R y:ℂ)*(planeVandermonde (realTangentMap y):ℂ))*_=(collisionCutoff 0 R y:ℂ)*((planeVandermonde (realTangentMap y):ℂ)*_)
  rw [mul_assoc]

theorem uniform_cutoff_integral_bound {m s : ℕ} (hm : 0<m) {G : ℂ → (Fin m → ℝ) → ℂ} (hG : UniformLocalMajorant m s G) :
    ∀ᶠ R in 𝓝[>] (0:ℝ),∃ ρ>0,∃ M : ℝ,∀ η : ℂ,0≤η.im → ‖η‖<ρ → ‖cutoffIntegral R G η‖≤M := by
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  obtain ⟨δ,C,hδ,_,hI,h⟩ := hG
  have hsmall : ∀ᶠ R in 𝓝[>] (0:ℝ),R<δ := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)
  filter_upwards [hsmall] with R hR
  let K := chartWindow m R
  have hs : K⊆localBall m δ := by
    intro y hy; change dist (realTangentMap y) 0<δ; rw [dist_zero_right]; exact (chartWindow_mem.mp hy).trans_lt hR
  refine ⟨δ,hδ,∫ y in K,C*localProfile m s y,?_⟩
  intro η hη hi
  apply norm_integral_le_of_norm_le (hI.mono_set hs)
  have hne : ∀ᵐ y : Fin m → ℝ,y≠0 := compl_mem_ae_iff.mpr (measure_singleton _)
  filter_upwards [ae_restrict_mem (μ:=volume) (chartWindow_compact m R).measurableSet,ae_restrict_of_ae hne] with y hy hny
  have hp : 0<‖realTangentMap y‖ := norm_pos_iff.mpr ((realTangentLinearEquiv m).map_ne_zero_iff.mpr hny)
  have hb := h hη hi hp ((chartWindow_mem.mp hy).trans_lt hR)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (collisionCutoff_range 0 R y).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (collisionCutoff_range 0 R y).2).trans hb

end
end LinIsing.ISO
