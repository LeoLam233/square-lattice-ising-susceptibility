import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import IsingCommon.ISOMinimalSeparant
import IsingCommon.UISDCLocalA4AngularPreparation
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import IsingCommon.UISDCBoundaryTargets
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import IsingCommon.ISOSchwarzTrace

/-! UISDC 2708–2723, Picard existence on a common complex disk and the
actual solution obtained at an interior initial point. The local uniqueness
argument uses real-time uniqueness on a short segment and analytic identity.
The copied declarations and their pinned sources are in workers/A2/reuse-declarations.tsv. -/

/- ODEDiskSpace -/
namespace LinIsing.UISDC.SeparantProof.ODE
noncomputable section
open Set Metric Filter Complex
open scoped Topology BoundedContinuousFunction
set_option maxHeartbeats 1000000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {b : ℂ} {r : ℝ}

def diskExtend (f : ball b r →ᵇ E) (z : ℂ) : E :=
  by classical exact if hz : z ∈ ball b r then f ⟨z,hz⟩ else 0

omit [NormedSpace ℂ E] [CompleteSpace E] in
@[simp] theorem diskExtend_apply (f : ball b r →ᵇ E) {z : ℂ}
    (hz : z ∈ ball b r) : diskExtend f z = f ⟨z,hz⟩ := by
  simp [diskExtend,hz]

def HolomorphicDisk (b : ℂ) (r : ℝ) : Set (ball b r →ᵇ E) :=
  {f | DifferentiableOn ℂ (diskExtend f) (ball b r)}

omit [NormedSpace ℂ E] [CompleteSpace E] in
theorem diskExtend_continuousOn (f : ball b r →ᵇ E) :
    ContinuousOn (diskExtend f) (ball b r) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have he : (ball b r).domRestrict (diskExtend f) = f := by
    funext z
    exact diskExtend_apply f z.property
  rw [he]
  exact f.continuous

omit [NormedSpace ℂ E] [CompleteSpace E] in
theorem diskExtend_tendstoUniformlyOn {ι : Type*} {l : Filter ι}
    {F : ι → ball b r →ᵇ E} {f : ball b r →ᵇ E}
    (h : Tendsto F l (𝓝 f)) :
    TendstoUniformlyOn (fun i => diskExtend (F i)) (diskExtend f) l (ball b r) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp h ε hε] with i hi z hz
  simpa only [diskExtend_apply _ hz] using
    (BoundedContinuousFunction.dist_coe_le_dist (f := f) (g := F i) ⟨z,hz⟩).trans_lt
      (by simpa only [dist_comm] using hi)

theorem holomorphicDisk_isClosed : IsClosed (HolomorphicDisk b r : Set (ball b r →ᵇ E)) := by
  apply IsSeqClosed.isClosed
  intro F f hF hlim
  exact (diskExtend_tendstoUniformlyOn hlim).tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall hF) isOpen_ball

omit [NormedSpace ℂ E] [CompleteSpace E] in
theorem diskExtend_const (v : E) :
    EqOn (diskExtend (BoundedContinuousFunction.const (ball b r) v)) (fun _ => v)
      (ball b r) := by
  intro z hz
  simp [diskExtend_apply _ hz]

omit [CompleteSpace E] in
theorem const_mem_holomorphicDisk (v : E) :
    BoundedContinuousFunction.const (ball b r) v ∈ HolomorphicDisk b r := by
  exact (differentiableOn_const (c := v)).congr (diskExtend_const v)

/-- A primitive on the disk, normalized at its center. This is produced by
complex integration (Morera), not by a real-time ODE existence theorem. -/
theorem exists_normalized_primitive (hr : 0 < r) {F : ℂ → E}
    (hF : DifferentiableOn ℂ F (ball b r)) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ z ∈ ball b r, ‖F z‖ ≤ M) (v : E) :
    ∃ g : ball b r →ᵇ E,
      diskExtend g b = v ∧
      (∀ z ∈ ball b r, HasDerivAt (diskExtend g) (F z) z) ∧
      ∀ z ∈ ball b r, ‖diskExtend g z - v‖ ≤ M * r := by
  obtain ⟨G,hGb,hG⟩ := hF.isExactOn_ball.with_val_at b v
  have hnorm (z : ℂ) (hz : z ∈ ball b r) : ‖G z - v‖ ≤ M * r := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w hw => (hG w hw).hasDerivWithinAt) hbound (convex_ball b r)
      (mem_ball_self hr) hz
    rw [hGb] at h
    exact h.trans (mul_le_mul_of_nonneg_left (le_of_lt (mem_ball_iff_norm.mp hz)) hM)
  let g : ball b r →ᵇ E := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z => G z) (continuousOn_iff_continuous_domRestrict.mp
      (fun z hz => (hG z hz).continuousAt.continuousWithinAt))
    (M * r + ‖v‖) (fun z => by
      calc
        ‖G z‖ ≤ ‖G z - v‖ + ‖v‖ := by simpa using norm_add_le (G z - v) v
        _ ≤ M * r + ‖v‖ := add_le_add (hnorm z z.property) le_rfl)
  have heq : EqOn (diskExtend g) G (ball b r) := by
    intro z hz
    simp only [diskExtend_apply _ hz]
    rfl
  refine ⟨g, (heq (mem_ball_self hr)).trans hGb, ?_, ?_⟩
  · intro z hz
    exact (hG z hz).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) heq)
  · intro z hz
    rw [heq hz]
    exact hnorm z hz

end
end LinIsing.UISDC.SeparantProof.ODE

/- ODEContraction -/
namespace LinIsing.UISDC.SeparantProof.ODE
noncomputable section
open Set Metric Filter Complex
open scoped Topology BoundedContinuousFunction NNReal
set_option maxHeartbeats 1000000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- A complex disk solution with an explicitly sufficient common radius. -/
theorem exists_solution_on_disk
    (V : ℂ × E → E) (b : ℂ) (v : E) (r R M : ℝ) (L : ℝ≥0)
    (hr : 0 < r) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hV : AnalyticOnNhd ℂ V (ball b r ×ˢ closedBall v R))
    (hbound : ∀ z ∈ ball b r, ∀ w ∈ closedBall v R, ‖V (z,w)‖ ≤ M)
    (hlip : ∀ z ∈ ball b r, LipschitzOnWith L (fun w => V (z,w)) (closedBall v R))
    (hMr : M * r ≤ R) (hLr : (L : ℝ) * r < 1) :
    ∃ Y : ℂ → E, Y b = v ∧ AnalyticOnNhd ℂ Y (ball b r) ∧
      (∀ z ∈ ball b r, HasDerivAt Y (V (z,Y z)) z) ∧
      ∀ z ∈ ball b r, dist (Y z) v ≤ R := by
  let S : Set (ball b r →ᵇ E) :=
    HolomorphicDisk b r ∩ closedBall (BoundedContinuousFunction.const (ball b r) v) R
  have hSclosed : IsClosed S := holomorphicDisk_isClosed.inter isClosed_closedBall
  let : CompleteSpace S := hSclosed.isComplete.completeSpace_coe
  have hvS : BoundedContinuousFunction.const (ball b r) v ∈ S :=
    ⟨const_mem_holomorphicDisk v,mem_closedBall_self hR⟩
  let : Nonempty S := ⟨⟨_,hvS⟩⟩
  have hstate (f : S) (z : ℂ) (hz : z ∈ ball b r) :
      diskExtend f.val z ∈ closedBall v R := by
    change dist (diskExtend f.val z) v ≤ R
    rw [diskExtend_apply _ hz]
    exact (BoundedContinuousFunction.dist_coe_le_dist
      (f := f.val) (g := BoundedContinuousFunction.const (ball b r) v) ⟨z,hz⟩).trans
        f.property.2
  have hfield (f : S) :
      DifferentiableOn ℂ (fun z => V (z,diskExtend f.val z)) (ball b r) := by
    intro z hz
    exact ((hV (z,diskExtend f.val z) ⟨hz,hstate f z hz⟩).differentiableAt.comp z
      (differentiableAt_id.prodMk
        (f.property.1.differentiableAt (isOpen_ball.mem_nhds hz)))).differentiableWithinAt
  have hnext (f : S) : ∃ g : ball b r →ᵇ E,
      diskExtend g b = v ∧
      (∀ z ∈ ball b r, HasDerivAt (diskExtend g) (V (z,diskExtend f.val z)) z) ∧
      ∀ z ∈ ball b r, ‖diskExtend g z - v‖ ≤ M * r :=
    exists_normalized_primitive hr (hfield f) hM
      (fun z hz => hbound z hz _ (hstate f z hz)) v
  let nextRaw (f : S) : ball b r →ᵇ E := Classical.choose (hnext f)
  have hnext_spec (f : S) :
      diskExtend (nextRaw f) b = v ∧
      (∀ z ∈ ball b r, HasDerivAt (diskExtend (nextRaw f)) (V (z,diskExtend f.val z)) z) ∧
      ∀ z ∈ ball b r, ‖diskExtend (nextRaw f) z - v‖ ≤ M * r :=
    Classical.choose_spec (hnext f)
  have hnext_mem (f : S) : nextRaw f ∈ S := by
    constructor
    · exact fun z hz => ((hnext_spec f).2.1 z hz).differentiableAt.differentiableWithinAt
    · apply (BoundedContinuousFunction.dist_le hR).mpr
      intro z
      have h := ((hnext_spec f).2.2 z z.property).trans hMr
      simpa only [dist_eq_norm,BoundedContinuousFunction.const_apply,
        diskExtend_apply _ z.property] using h
  let next : S → S := fun f => ⟨nextRaw f,hnext_mem f⟩
  have hcontract : ContractingWith ⟨(L : ℝ) * r,mul_nonneg L.coe_nonneg hr.le⟩ next := by
    refine ⟨hLr,LipschitzWith.of_dist_le_mul (fun f g => ?_)⟩
    change dist (nextRaw f) (nextRaw g) ≤ (L : ℝ) * r * dist f.val g.val
    apply (BoundedContinuousFunction.dist_le (by positivity)).mpr
    intro z
    have hd : ∀ w ∈ ball b r,
        HasDerivWithinAt (fun w => diskExtend (nextRaw f) w - diskExtend (nextRaw g) w)
          (V (w,diskExtend f.val w) - V (w,diskExtend g.val w)) (ball b r) w :=
      fun w hw => (((hnext_spec f).2.1 w hw).sub ((hnext_spec g).2.1 w hw)).hasDerivWithinAt
    have hb : ∀ w ∈ ball b r,
        ‖V (w,diskExtend f.val w) - V (w,diskExtend g.val w)‖ ≤
          (L : ℝ) * dist f.val g.val := by
      intro w hw
      have h := (hlip w hw).dist_le_mul _ (hstate f w hw) _ (hstate g w hw)
      rw [dist_eq_norm] at h
      refine h.trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
      rw [diskExtend_apply _ hw,diskExtend_apply _ hw]
      exact BoundedContinuousFunction.dist_coe_le_dist (f := f.val) (g := g.val) ⟨w,hw⟩
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_ball b r)
      (mem_ball_self hr) z.property
    simp only [(hnext_spec f).1,(hnext_spec g).1,sub_self,sub_zero] at h
    have hzr : ‖(z : ℂ) - b‖ ≤ r := (mem_ball_iff_norm.mp z.property).le
    calc
      dist (nextRaw f z) (nextRaw g z) =
          ‖diskExtend (nextRaw f) z - diskExtend (nextRaw g) z‖ := by
        rw [diskExtend_apply _ z.property,diskExtend_apply _ z.property,dist_eq_norm]
      _ ≤ ((L : ℝ) * dist f.val g.val) * ‖(z : ℂ) - b‖ := h
      _ ≤ ((L : ℝ) * dist f.val g.val) * r := by gcongr
      _ = (L : ℝ) * r * dist f.val g.val := by ring
  let f : S := hcontract.fixedPoint next
  have hfix : next f = f := hcontract.fixedPoint_isFixedPt
  have hraw : nextRaw f = f.val := congrArg Subtype.val hfix
  refine ⟨diskExtend f.val, ?_, ?_, ?_, hstate f⟩
  · simpa only [hraw] using (hnext_spec f).1
  · exact f.property.1.analyticOnNhd isOpen_ball
  · simpa only [hraw] using (hnext_spec f).2.1

end
end LinIsing.UISDC.SeparantProof.ODE

/- ODEObligation -/
namespace LinIsing.UISDC.SeparantProof
noncomputable section
open Set Metric

/-- Local holomorphic ODE existence with a radius shared by all nearby
initial data. This is the precise uniformity needed when an interior initial
    point approaches the boundary jet. `ODEExistence.lean` produces the radius;
    it is not supplied by a caller of the paper's general criterion. -/
def UniformHolomorphicODEExistence : Prop :=
  ∀ (d : ℕ) (V : ℂ × (Fin d → ℂ) → (Fin d → ℂ))
    (a : ℂ) (u : Fin d → ℂ),
    AnalyticAt ℂ V (a,u) →
    ∃ (ε δ : ℝ), 0 < ε ∧ 0 < δ ∧
      ∀ (b : ℂ) (v : Fin d → ℂ), dist b a < ε → dist v u < ε →
      ∃ Y : ℂ → (Fin d → ℂ), Y b = v ∧
        AnalyticOnNhd ℂ Y (ball b δ) ∧
        ∀ z ∈ ball b δ, HasDerivAt Y (V (z,Y z)) z

/-- The corresponding local uniqueness statement, isolated from existence.
It concerns genuine complex derivatives of the vector-valued solutions. -/
def HolomorphicODELocalUniqueness : Prop :=
  ∀ (d : ℕ) (V : ℂ × (Fin d → ℂ) → (Fin d → ℂ))
    (a : ℂ) (u : Fin d → ℂ),
    AnalyticAt ℂ V (a,u) →
    ∀ (Y Z : ℂ → (Fin d → ℂ)),
      Y a = u → Z a = u →
      (∀ᶠ z in nhds a, HasDerivAt Y (V (z,Y z)) z) →
      (∀ᶠ z in nhds a, HasDerivAt Z (V (z,Z z)) z) →
      Y =ᶠ[nhds a] Z

end
end LinIsing.UISDC.SeparantProof

/- ODEExistence -/
namespace LinIsing.UISDC.SeparantProof
noncomputable section
open Set Metric Filter Complex
open scoped Topology NNReal
set_option maxHeartbeats 1000000

theorem uniform_holomorphic_ode_existence : UniformHolomorphicODEExistence := by
  intro d V a u hV
  obtain ⟨L,S,hS,hLip⟩ := (hV.contDiffAt : ContDiffAt ℂ 1 V (a,u)).exists_lipschitzOnWith
  have hnorm : ∀ᶠ p in 𝓝 (a,u), ‖V p‖ < ‖V (a,u)‖ + 1 :=
    hV.continuousAt.norm.eventually (gt_mem_nhds (by linarith))
  obtain ⟨ρ,hρ,hρdata⟩ := Metric.mem_nhds_iff.mp
    (hV.eventually_analyticAt.and (Filter.Eventually.and hS hnorm))
  let ε : ℝ := ρ / 4
  let M : ℝ := ‖V (a,u)‖ + 1
  let δ : ℝ := min ε (min (ε / (M + 1)) (1 / (2 * ((L : ℝ) + 1))))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hL : 0 < (L : ℝ) + 1 := by positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδε : δ ≤ ε := min_le_left _ _
  have hδM : δ * (M + 1) ≤ ε := by
    apply (le_div_iff₀ (by positivity : 0 < M + 1)).mp
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hδL : δ * (2 * ((L : ℝ) + 1)) ≤ 1 := by
    apply (le_div_iff₀ (mul_pos (by norm_num) hL)).mp
    exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε,δ,hε,hδ,?_⟩
  intro b v hb hv
  have hnear (z : ℂ) (hz : z ∈ ball b δ) (w : Fin d → ℂ)
      (hw : w ∈ closedBall v ε) : (z,w) ∈ ball (a,u) ρ := by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    constructor
    · have hz' := Metric.mem_ball.mp hz
      have ht := dist_triangle z b a
      dsimp [ε] at hb hδε
      linarith
    · have hw' := Metric.mem_closedBall.mp hw
      have ht := dist_triangle w v u
      dsimp [ε] at hv hw'
      linarith
  have hVan : AnalyticOnNhd ℂ V (ball b δ ×ˢ closedBall v ε) := by
    rintro ⟨z,w⟩ ⟨hz,hw⟩
    exact (hρdata (hnear z hz w hw)).1
  have hbound : ∀ z ∈ ball b δ, ∀ w ∈ closedBall v ε, ‖V (z,w)‖ ≤ M := by
    intro z hz w hw
    exact (hρdata (hnear z hz w hw)).2.2.le
  have hlocalLip : ∀ z ∈ ball b δ,
      LipschitzOnWith L (fun w => V (z,w)) (closedBall v ε) := by
    intro z hz w hw w' hw'
    have hp := hLip (hρdata (hnear z hz w hw)).2.1 (hρdata (hnear z hz w' hw')).2.1
    simpa only [Prod.edist_eq,edist_self,zero_max] using hp
  have hMr : M * δ ≤ ε := by nlinarith
  have hLr : (L : ℝ) * δ < 1 := by nlinarith [L.coe_nonneg]
  obtain ⟨Y,hYb,hYa,hYd,_⟩ := ODE.exists_solution_on_disk V b v δ ε M L
    hδ hε.le hM.le hVan hbound hlocalLip hMr hLr
  exact ⟨Y,hYb,hYa,hYd⟩

end
end LinIsing.UISDC.SeparantProof

/- ODEUniqueness -/
namespace LinIsing.UISDC.SeparantProof
noncomputable section
open Set Filter Metric
open scoped Topology
set_option maxHeartbeats 1000000

theorem holomorphic_ode_local_uniqueness : HolomorphicODELocalUniqueness := by
  intro d V a u hV Y Z hYa hZa hY hZ
  have hYa' : AnalyticAt ℂ Y a :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr
      (hY.mono (fun _ h => h.differentiableAt))
  have hZa' : AnalyticAt ℂ Z a :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr
      (hZ.mono (fun _ h => h.differentiableAt))
  obtain ⟨K,S,hS,hLip⟩ := (hV.contDiffAt : ContDiffAt ℂ 1 V (a,u)).exists_lipschitzOnWith
  obtain ⟨r,hr,hrS⟩ := Metric.mem_nhds_iff.mp hS
  let line : ℝ → ℂ := fun t => a + (t : ℂ)
  have hline (t : ℝ) : HasDerivAt line (1 : ℂ) t := by
    simpa [line] using (Complex.ofRealCLM.hasDerivAt (x := t)).const_add a
  have htend : Tendsto line (𝓝 (0 : ℝ)) (𝓝 a) := by
    simpa [line] using (hline 0).continuousAt.tendsto
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, dist (line t) a < r :=
    htend.eventually (Metric.ball_mem_nhds a hr)
  have hboth (t : ℝ) (ht : dist (line t) a < r) {v : Fin d → ℂ}
      (hv : v ∈ ball u r) : (line t,v) ∈ S := by
    apply hrS
    simpa only [Metric.mem_ball,Prod.dist_eq,max_lt_iff] using And.intro ht hv
  have hv : ∀ᶠ t : ℝ in 𝓝 0,
      LipschitzOnWith K (fun v : Fin d → ℂ => V (line t,v)) (ball u r) := by
    filter_upwards [hnear] with t ht
    intro v hv w hw
    simpa only [Prod.edist_eq,edist_self,zero_max] using
      hLip (hboth t ht hv) (hboth t ht hw)
  have hYball : ∀ᶠ t : ℝ in 𝓝 0, Y (line t) ∈ ball u r := by
    have hYu : Tendsto Y (𝓝 a) (𝓝 u) := by simpa [hYa] using hYa'.continuousAt.tendsto
    exact (hYu.comp htend).eventually (Metric.ball_mem_nhds u hr)
  have hZball : ∀ᶠ t : ℝ in 𝓝 0, Z (line t) ∈ ball u r := by
    have hZu : Tendsto Z (𝓝 a) (𝓝 u) := by simpa [hZa] using hZa'.continuousAt.tendsto
    exact (hZu.comp htend).eventually (Metric.ball_mem_nhds u hr)
  have hy : ∀ᶠ t : ℝ in 𝓝 0,
      HasDerivAt (Y ∘ line) (V (line t,Y (line t))) t ∧ Y (line t) ∈ ball u r := by
    filter_upwards [htend.eventually hY,hYball] with t ht hb
    exact ⟨by simpa only [one_smul] using ht.scomp t (hline t),hb⟩
  have hz : ∀ᶠ t : ℝ in 𝓝 0,
      HasDerivAt (Z ∘ line) (V (line t,Z (line t))) t ∧ Z (line t) ∈ ball u r := by
    filter_upwards [htend.eventually hZ,hZball] with t ht hb
    exact ⟨by simpa only [one_smul] using ht.scomp t (hline t),hb⟩
  have heq : (Y ∘ line) =ᶠ[𝓝 (0 : ℝ)] (Z ∘ line) :=
    ODE_solution_unique_of_eventually hv hy hz (by simp [line,hYa,hZa])
  rcases hYa'.eventually_eq_or_eventually_ne hZa' with h | h
  · exact h
  · have hpunc : Tendsto line (𝓝[>] (0 : ℝ)) (𝓝[≠] a) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨htend.mono_left nhdsWithin_le_nhds,?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      change line t ≠ a
      intro he
      have he0 : (t : ℂ) = 0 := by simpa [line] using he
      have ht0 : t = 0 := Complex.ofReal_eq_zero.mp he0
      exact (ne_of_gt ht) ht0
    have hf : ∀ᶠ t : ℝ in 𝓝[>] 0, False := by
      filter_upwards [hpunc.eventually h,heq.filter_mono nhdsWithin_le_nhds] with t hn he
      exact hn he
    exact False.elim hf.exists.choose_spec

end
end LinIsing.UISDC.SeparantProof

namespace LinIsing.UISDC.SeparantProof
open Complex Set

def realCollar (a b R : ℝ) : Set ℂ := Ioo a b ×ℂ Ioo (-R) R
def upperCollar (a b R : ℝ) : Set ℂ := realCollar a b R ∩ {z : ℂ | 0 < z.im}
def closedUpperCollar (a b R : ℝ) : Set ℂ := realCollar a b R ∩ {z : ℂ | 0 ≤ z.im}

theorem ofReal_mem_closedUpperCollar {a b R x : ℝ}
    (hR : 0 < R) (hx : x ∈ Ioo a b) : (x : ℂ) ∈ closedUpperCollar a b R := by
  exact ⟨⟨hx, by simpa using And.intro (neg_lt_zero.mpr hR) hR⟩, by simp⟩

end LinIsing.UISDC.SeparantProof

/- ODECollar -/
namespace LinIsing.UISDC.SeparantProof
noncomputable section
open Set Metric Filter Complex
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

theorem ode_continuation_across_collar
    {d : ℕ} {V : ℂ × (Fin d → ℂ) → (Fin d → ℂ)}
    {F : ℂ → (Fin d → ℂ)} {chart : ℂ → ℂ} {a b R x : ℝ}
    {u : Fin d → ℂ}
    (hR : 0 < R) (hx : x ∈ Ioo a b)
    (hchart : AnalyticOnNhd ℂ chart (realCollar a b R))
    (hF : AnalyticOnNhd ℂ F (upperCollar a b R))
    (hV : AnalyticAt ℂ V (chart (x : ℂ),u))
    (htrace : Tendsto F (𝓝[upperCollar a b R] (x : ℂ)) (𝓝 u))
    (hODE : ∀ᶠ z in 𝓝[upperCollar a b R] (x : ℂ),
      HasDerivAt F ((deriv chart z) • V (chart z,F z)) z) :
    ∃ Y : ℂ → (Fin d → ℂ), AnalyticAt ℂ Y (chart (x : ℂ)) ∧
      F =ᶠ[𝓝[upperCollar a b R] (x : ℂ)] (fun z => Y (chart z)) := by
  have hxreal : (x : ℂ) ∈ realCollar a b R :=
    (ofReal_mem_closedUpperCollar hR hx).1
  have hchartx := hchart (x : ℂ) hxreal
  obtain ⟨ε,δ,hε,hδ,hex⟩ := uniform_holomorphic_ode_existence d V
    (chart (x : ℂ)) u hV
  have hnear : ∀ᶠ z in 𝓝 (x : ℂ), z ∈ realCollar a b R ∧
      dist (chart z) (chart (x : ℂ)) < ε ∧
      dist (chart z) (chart (x : ℂ)) < δ / 4 := by
    filter_upwards [(show IsOpen (realCollar a b R) from
        isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds hxreal,
      hchartx.continuousAt.tendsto.eventually (ball_mem_nhds _ hε),
      hchartx.continuousAt.tendsto.eventually (ball_mem_nhds _ (by positivity : 0 < δ / 4))]
      with z hz hze hzd
    exact ⟨hz,hze,hzd⟩
  obtain ⟨r₁,hr₁,hr₁data⟩ := Metric.mem_nhds_iff.mp hnear
  have hp : Tendsto (fun z => (chart z,F z))
      (𝓝[upperCollar a b R] (x : ℂ)) (𝓝 (chart (x : ℂ),u)) :=
    (hchartx.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).prodMk_nhds htrace
  have hdata : ∀ᶠ z in 𝓝[upperCollar a b R] (x : ℂ),
      dist (F z) u < ε ∧ AnalyticAt ℂ V (chart z,F z) ∧
      HasDerivAt F ((deriv chart z) • V (chart z,F z)) z := by
    filter_upwards [htrace.eventually (ball_mem_nhds u hε),
      hp.eventually hV.eventually_analyticAt,hODE] with z hz hv hd
    exact ⟨hz,hv,hd⟩
  obtain ⟨r₂,hr₂,hr₂data⟩ := Metric.mem_nhdsWithin_iff.mp hdata
  let r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  let Q : Set ℂ := ball (x : ℂ) r ∩ {z : ℂ | 0 < z.im}
  have hQr₁ : ∀ z ∈ Q, z ∈ ball (x : ℂ) r₁ :=
    fun _ hz => ball_subset_ball (min_le_left _ _) hz.1
  have hQr₂ : ∀ z ∈ Q, z ∈ ball (x : ℂ) r₂ :=
    fun _ hz => ball_subset_ball (min_le_right _ _) hz.1
  have hQcollar : Q ⊆ upperCollar a b R :=
    fun z hz => ⟨(hr₁data (hQr₁ z hz)).1,hz.2⟩
  have hQopen : IsOpen Q := isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  have hQconn : IsPreconnected Q :=
    ((convex_ball (x : ℂ) r).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hQnonempty : Q.Nonempty := by
    refine ⟨(x : ℂ) + (r / 2 : ℝ) * I, ?_, ?_⟩
    · rw [mem_ball_iff_norm]
      simpa only [add_sub_cancel_left,norm_mul,Complex.norm_real,norm_I,mul_one,
        Real.norm_eq_abs,abs_of_pos (half_pos hr)] using half_lt_self hr
    · simpa using half_pos hr
  obtain ⟨q,hq⟩ := hQnonempty
  have hqdata := hr₂data ⟨hQr₂ q hq,hQcollar hq⟩
  obtain ⟨Y,hYq,hYa,hYd⟩ := hex (chart q) (F q)
    (hr₁data (hQr₁ q hq)).2.1 hqdata.1
  have hchartQ (z : ℂ) (hz : z ∈ Q) : chart z ∈ ball (chart q) δ := by
    have hz' := (hr₁data (hQr₁ z hz)).2.2
    have hq' := (hr₁data (hQr₁ q hq)).2.2
    have ht := dist_triangle (chart z) (chart (x : ℂ)) (chart q)
    rw [dist_comm (chart (x : ℂ)) (chart q)] at ht
    exact show dist (chart z) (chart q) < δ by linarith
  have hxY : chart (x : ℂ) ∈ ball (chart q) δ := by
    have hq' := (hr₁data (hQr₁ q hq)).2.2
    rw [Metric.mem_ball,dist_comm]
    linarith
  have hFQ : AnalyticOnNhd ℂ F Q := hF.mono hQcollar
  have hYQ : AnalyticOnNhd ℂ (fun z => Y (chart z)) Q :=
    fun z hz => (hYa _ (hchartQ z hz)).comp (hchart _ (hQcollar hz).1)
  let W : ℂ × (Fin d → ℂ) → (Fin d → ℂ) :=
    fun p => (deriv chart p.1) • V (chart p.1,p.2)
  have hW : AnalyticAt ℂ W (q,F q) := by
    have hcq := hchart q (hQcollar hq).1
    have hc : AnalyticAt ℂ (fun p : ℂ × (Fin d → ℂ) => chart p.1) (q,F q) :=
      hcq.comp analyticAt_fst
    have hcd : AnalyticAt ℂ (deriv chart) q := hcq.deriv
    have hd : AnalyticAt ℂ (fun p : ℂ × (Fin d → ℂ) => deriv chart p.1) (q,F q) :=
      by simpa only [Function.comp_apply] using!
        (hcd.comp (analyticAt_fst (𝕜 := ℂ) (p := (q,F q))))
    have hp' : AnalyticAt ℂ (fun p : ℂ × (Fin d → ℂ) => (chart p.1,p.2)) (q,F q) :=
      hc.prod analyticAt_snd
    have hVq : AnalyticAt ℂ V (chart q,F q) := hqdata.2.1
    have hv : AnalyticAt ℂ (fun p : ℂ × (Fin d → ℂ) => V (chart p.1,p.2)) (q,F q) := by
      exact AnalyticAt.comp (f := fun p : ℂ × (Fin d → ℂ) => (chart p.1,p.2)) hVq hp'
    exact hd.smul hv
  have hFode : ∀ᶠ z in 𝓝 q, HasDerivAt F (W (z,F z)) z := by
    filter_upwards [hQopen.mem_nhds hq] with z hz
    exact (hr₂data ⟨hQr₂ z hz,hQcollar hz⟩).2.2
  have hYode : ∀ᶠ z in 𝓝 q,
      HasDerivAt (fun z => Y (chart z)) (W (z,Y (chart z))) z := by
    filter_upwards [hQopen.mem_nhds hq] with z hz
    exact (hYd _ (hchartQ z hz)).scomp z (hchart z (hQcollar hz).1).differentiableAt.hasDerivAt
  have heqgerm : F =ᶠ[𝓝 q] (fun z => Y (chart z)) :=
    holomorphic_ode_local_uniqueness d W q (F q) hW F (fun z => Y (chart z))
      rfl hYq hFode hYode
  have heq : EqOn F (fun z => Y (chart z)) Q :=
    hFQ.eqOn_of_preconnected_of_eventuallyEq hYQ hQconn hq heqgerm
  refine ⟨Y,hYa _ hxY,?_⟩
  filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (x : ℂ) hr),
    self_mem_nhdsWithin] with z hz hzc
  exact heq ⟨hz,hzc.2⟩

end
end LinIsing.UISDC.SeparantProof

/-! Long manuscript 2708–2715. The last variable of the actual finite
polynomial is isolated. Derivation in that variable gives its formal
partial derivative, and the unique local branch gives the companion
holomorphic vector field for the lower genuine derivatives. -/
namespace LinIsing.UISDC.SeparantProof
noncomputable section
open Set Filter MvPolynomial
open scoped Topology BigOperators
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

def topPolynomial {n : ℕ} (P : MvPolynomial (Fin (n+1)) ℂ)
    (p : (Fin n → ℂ) × ℂ) : ℂ := eval (Fin.lastCases p.2 p.1) P

theorem topPolynomial_analytic {n : ℕ} (P : MvPolynomial (Fin (n+1)) ℂ)
    (p : (Fin n → ℂ) × ℂ) : AnalyticAt ℂ (topPolynomial P) p := by
  have hv (i : Fin (n+1)) : AnalyticAt ℂ (fun q : (Fin n → ℂ) × ℂ => Fin.lastCases (motive:=fun _ : Fin (n+1) => ℂ) q.2 q.1 i) p := by
    induction i using Fin.lastCases with
    | last => simpa only [Fin.lastCases_last] using (analyticAt_snd (𝕜:=ℂ) (p:=p))
    | cast i => simpa only [Fin.lastCases_castSucc] using!
        (((ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℂ] ℂ).analyticAt p.1).comp analyticAt_fst)
  exact AnalyticAt.aeval_mvPolynomial hv P

theorem topPolynomial_partial {n : ℕ} (P : MvPolynomial (Fin (n+1)) ℂ)
    (w : Fin n → ℂ) (y : ℂ) : HasDerivAt (fun t => topPolynomial P (w,t))
      (eval (Fin.lastCases y w) (pderiv (Fin.last n) P)) y := by
  let d := fun i : Fin (n+1) => if i=Fin.last n then (1:ℂ) else 0
  have hv (i : Fin (n+1)) : HasDerivAt (fun t : ℂ => Fin.lastCases t w i) (d i) y := by
    induction i using Fin.lastCases with
    | last => simpa [d] using! hasDerivAt_id y
    | cast i => simpa [d] using hasDerivAt_const y (w i)
  have hh := ISO.polynomial_curve_derivative P hv
  simpa [topPolynomial,d,Fin.sum_univ_castSucc] using hh

theorem topPolynomial_split {n : ℕ} (v : Fin (n+1) → ℂ) :
    Fin.lastCases (v (Fin.last n)) (fun i => v i.castSucc) = v := by
  funext i
  induction i using Fin.lastCases <;> simp

theorem top_implicit {n : ℕ} {P : MvPolynomial (Fin (n+1)) ℂ} (v : Fin (n+1) → ℂ)
    (hzero : eval v P=0) (hs : eval v (pderiv (Fin.last n) P)≠0) :
    ∃ G : (Fin n → ℂ) → ℂ, AnalyticAt ℂ G (fun i => v i.castSucc) ∧
      G (fun i => v i.castSucc)=v (Fin.last n) ∧
      ∀ᶠ w in 𝓝 ((fun i => v i.castSucc),v (Fin.last n)), topPolynomial P w=0 ↔ G w.1=w.2 := by
  apply _root_.BoundaryJets.Differential.exists_analytic_implicit_branch (topPolynomial_analytic P _)
  · simpa only [topPolynomial,topPolynomial_split] using hzero
  · rwa [(topPolynomial_partial P _ _).deriv,topPolynomial_split]

def jetValue (f : ℂ → ℂ) (z : ℂ) : ℕ → ℂ
  | 0 => z
  | i+1 => iteratedDeriv i f z

theorem jetValue_eq_argument {r : ℕ} (f : ℂ → ℂ) (z : ℂ) (i : Fin (r+2)) :
    jetValue f z i.val=ISO.jetArguments r f z i := by
  induction i using Fin.cases <;> rfl

theorem jetValue_analytic {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (i : ℕ) :
    AnalyticAt ℂ (fun z => jetValue f z i) z := by
  cases i with
  | zero => exact analyticAt_id
  | succ i => exact ISO.analytic_energy_derivative hf i

def finiteJet (n : ℕ) (f : ℂ → ℂ) (z : ℂ) : Fin n → ℂ := fun i => jetValue f z i

def finiteJetSystem (n : ℕ) (G : (Fin n → ℂ) → ℂ) : ℂ × (Fin n → ℂ) → (Fin n → ℂ) :=
  fun p i => if i.val=0 then 1 else if h : i.val+1<n then p.2 ⟨i.val+1,h⟩ else G p.2

theorem finiteJetSystem_analytic {n : ℕ} {G : (Fin n → ℂ) → ℂ}
    {u : Fin n → ℂ} (hG : AnalyticAt ℂ G u) (a : ℂ) :
    AnalyticAt ℂ (finiteJetSystem n G) (a,u) := by
  apply AnalyticAt.pi
  intro i
  by_cases hi : i.val=0
  · simpa [finiteJetSystem,hi] using
      (analyticAt_const (𝕜:=ℂ) (v:=(1:ℂ)) (x:=(a,u)))
  · by_cases hh : i.val+1<n
    · simpa [finiteJetSystem,hi,hh] using!
        (((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin n => ℂ) ⟨i.val+1,hh⟩).analyticAt u).comp
          (analyticAt_snd (𝕜:=ℂ) (p:=(a,u))))
    · simpa [finiteJetSystem,hi,hh] using! hG.comp (analyticAt_snd (𝕜:=ℂ) (p:=(a,u)))

theorem finiteJet_analytic {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (n : ℕ) :
    AnalyticAt ℂ (finiteJet n f) z := AnalyticAt.pi (fun i => jetValue_analytic hf i)

theorem jetValue_hasDerivAt {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (i : ℕ) : HasDerivAt (fun y => jetValue f y i)
      (if i=0 then 1 else jetValue f z (i+1)) z := by
  cases i with
  | zero => simpa [jetValue] using! hasDerivAt_id z
  | succ i =>
    simpa [jetValue,iteratedDeriv_succ] using! (ISO.analytic_energy_derivative hf i).differentiableAt.hasDerivAt

theorem finiteJet_comp_hasDerivAt {n : ℕ} {f chart : ℂ → ℂ}
    {G : (Fin n → ℂ) → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f (chart z)) (hc : AnalyticAt ℂ chart z)
    (hG : G (finiteJet n f (chart z))=jetValue f (chart z) n) :
    HasDerivAt (fun w => finiteJet n f (chart w))
      ((deriv chart z) • finiteJetSystem n G (chart z,finiteJet n f (chart z))) z := by
  apply hasDerivAt_pi.mpr
  intro i
  have hd := (jetValue_hasDerivAt hf i.val).scomp z hc.differentiableAt.hasDerivAt
  by_cases hi : i.val=0
  · simpa [finiteJet,finiteJetSystem,hi,Pi.smul_apply,smul_eq_mul] using! hd
  · by_cases hh : i.val+1<n
    · simpa [finiteJet,finiteJetSystem,hi,hh,Pi.smul_apply,smul_eq_mul] using! hd
    · have hin : i.val+1=n := by omega
      simpa [finiteJet,finiteJetSystem,hi,hh,Pi.smul_apply,smul_eq_mul,hin,hG] using! hd

end
end LinIsing.UISDC.SeparantProof

/-! At a nonzero trace of the separant the implicit branch, or the
uniform complex ODE disk started at a genuine interior initial point,
extends the given solution from its specified side. -/
namespace LinIsing.UISDC.SeparantProof
noncomputable section
open Set Filter Complex Metric MvPolynomial
open scoped Topology BigOperators
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

theorem upper_neBot (x : ℝ) : NeBot (𝓝[ISO.openUpper] (x:ℂ)) := by
  apply mem_closure_iff_nhdsWithin_neBot.mp
  change (x:ℂ)∈closure {w : ℂ | 0<w.im}
  rw [closure_setOfPred_lt_im]
  simp

theorem rect_filter {x a b R : ℝ} (hR : 0<R) (hx : x∈Ioo a b) :
    𝓝[upperCollar a b R] (x:ℂ) = 𝓝[ISO.openUpper] (x:ℂ) :=
  nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds
    ((show IsOpen (realCollar a b R) from isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds
      (ofReal_mem_closedUpperCollar hR hx).1))

theorem nonzero_separant_germ {r : ℕ} {P : MvPolynomial (Fin (r+2)) ℂ}
    {f ψ : ℂ → ℂ} {a b R x : ℝ} (hR : 0<R) (hx : x∈Ioo a b)
    (hψ : AnalyticOnNhd ℂ ψ (realCollar a b R))
    (hf : ∀ z∈upperCollar a b R, AnalyticAt ℂ f (ψ z))
    (hrel : ∀ z∈upperCollar a b R, eval (ISO.jetArguments r f (ψ z)) P=0)
    (v : Fin (r+2) → ℂ)
    (htrace : ∀ i, Tendsto (fun z => ISO.jetArguments r f (ψ z) i)
      (𝓝[upperCollar a b R] (x:ℂ)) (𝓝 (v i)))
    (hs : eval v (pderiv (Fin.last (r+1)) P)≠0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (ψ (x:ℂ)) ∧
      (fun z => f (ψ z)) =ᶠ[𝓝[upperCollar a b R] (x:ℂ)] (fun z => g (ψ z)) := by
  let L := 𝓝[upperCollar a b R] (x:ℂ)
  have : NeBot L := by dsimp only [L]; rw [rect_filter hR hx]; exact upper_neBot x
  have hp : ContinuousAt (fun w : Fin (r+2) → ℂ => eval w P) v :=
    (AnalyticAt.aeval_mvPolynomial (fun i =>
      (ContinuousLinearMap.proj i : (Fin (r+2) → ℂ) →L[ℂ] ℂ).analyticAt v) P).continuousAt
  have htz : Tendsto (fun z => eval (ISO.jetArguments r f (ψ z)) P) L (𝓝 (eval v P)) :=
    hp.tendsto.comp (tendsto_pi_nhds.mpr htrace)
  have hpzero : eval v P=0 := by
    apply tendsto_nhds_unique htz
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin (s:=upperCollar a b R) (a:=(x:ℂ))] with z hz
    exact (hrel z hz).symm
  let F := fun z => finiteJet (r+1) f (ψ z)
  let u := fun i : Fin (r+1) => v i.castSucc
  have hF (z : ℂ) (i : Fin (r+1)) : F z i=ISO.jetArguments r f (ψ z) i.castSucc :=
    jetValue_eq_argument f (ψ z) i.castSucc
  have htop (z : ℂ) : jetValue f (ψ z) (r+1)=ISO.jetArguments r f (ψ z) (Fin.last (r+1)) :=
    jetValue_eq_argument f (ψ z) (Fin.last (r+1))
  have htlow : Tendsto F L (𝓝 u) := tendsto_pi_nhds.mpr (fun i => by simpa only [hF] using htrace i.castSucc)
  have hth : Tendsto (fun z => jetValue f (ψ z) (r+1)) L (𝓝 (v (Fin.last (r+1)))) := by
    simpa only [htop] using htrace (Fin.last (r+1))
  obtain ⟨G,hGa,hGu,hGi⟩ := top_implicit v hpzero hs
  have hbranch : ∀ᶠ z in L,G (F z)=jetValue f (ψ z) (r+1) := by
    filter_upwards [(htlow.prodMk_nhds hth).eventually hGi,
        self_mem_nhdsWithin (s:=upperCollar a b R) (a:=(x:ℂ))] with z hz hzc
    apply hz.mp
    have he : F z = fun i => ISO.jetArguments r f (ψ z) i.castSucc := funext (hF z)
    simpa only [topPolynomial,he,htop,topPolynomial_split] using hrel z hzc
  have hxreal := (ofReal_mem_closedUpperCollar hR hx).1
  by_cases hr : r=0
  · subst r
    let H := fun z : ℂ => (fun _ : Fin 1 => z)
    have hH : AnalyticAt ℂ H (ψ (x:ℂ)) := AnalyticAt.pi (fun _ => analyticAt_id)
    have hcoord : ψ (x:ℂ) = v 0 := tendsto_nhds_unique
      ((hψ _ hxreal).continuousAt.tendsto.mono_left (show L≤𝓝 (x:ℂ) from nhdsWithin_le_nhds)) (htrace 0)
    have hu : H (ψ (x:ℂ))=u := by
      funext i
      obtain rfl : i=0 := Fin.ext (by have hi:=i.isLt;omega)
      exact hcoord
    have hid (z) : F z=H (ψ z) := by
      funext i
      obtain rfl : i=0 := Fin.ext (by have hi:=i.isLt;omega)
      rfl
    refine ⟨fun z => G (H z),hGa.comp_of_eq hH hu,?_⟩
    filter_upwards [hbranch] with z hz
    rw [hid] at hz
    exact hz.symm
  · have hr₀ : 0<r := Nat.pos_of_ne_zero hr
    have hFa : AnalyticOnNhd ℂ F (upperCollar a b R) := fun z hz =>
      (finiteJet_analytic (hf z hz) (r+1)).comp (hψ z hz.1)
    have hV := finiteJetSystem_analytic hGa (ψ (x:ℂ))
    have hODE : ∀ᶠ z in L,HasDerivAt F ((deriv ψ z) • finiteJetSystem (r+1) G (ψ z,F z)) z := by
      filter_upwards [hbranch,self_mem_nhdsWithin (s:=upperCollar a b R) (a:=(x:ℂ))] with z hz hzc
      exact finiteJet_comp_hasDerivAt (hf _ hzc) (hψ _ hzc.1) hz
    obtain ⟨Y,hY,hYeq⟩ := ode_continuation_across_collar hR hx hψ hFa hV htlow hODE
    let i : Fin (r+1) := ⟨1,by omega⟩
    have ha : AnalyticAt ℂ (fun z => Y z i) (ψ (x:ℂ)) :=
      ((ContinuousLinearMap.proj i : (Fin (r+1) → ℂ) →L[ℂ] ℂ).analyticAt _).comp hY
    refine ⟨fun z => Y z i,ha,?_⟩
    filter_upwards [hYeq] with z hz
    simpa only [F,finiteJet,jetValue,i,iteratedDeriv_zero] using congrFun hz i

theorem image_open {U V : Set ℂ} {ψ : ℂ → ℂ}
    (hψ : AnalyticOnNhd ℂ ψ U) (hd : ∀ z∈U, deriv ψ z≠0)
    (hV : IsOpen V) (hVU : V⊆U) : IsOpen (ψ '' V) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,hz,rfl⟩
  rw [←(hψ z (hVU hz)).hasStrictDerivAt.map_nhds_eq (hd z (hVU hz))]
  exact Filter.image_mem_map (hV.mem_nhds hz)

theorem chart_germ_extends {U : Set ℂ} (hU : IsOpen U) {ψ f g : ℂ → ℂ} {x : ℝ}
    (hx : (x:ℂ)∈U) (hψ : AnalyticOnNhd ℂ ψ U) (hinj : InjOn ψ U)
    (hd : ∀ z∈U,deriv ψ z≠0) (hg : AnalyticAt ℂ g (ψ (x:ℂ)))
    (heq : (fun z => f (ψ z)) =ᶠ[𝓝[ISO.openUpper] (x:ℂ)] (fun z => g (ψ z))) :
    Targets.Extends (ψ '' Targets.upperHalf U) f (ψ (x:ℂ)) := by
  have hall : ∀ᶠ z in 𝓝 (x:ℂ), z∈U ∧ AnalyticAt ℂ g (ψ z) ∧
      (z∈ISO.openUpper → f (ψ z)=g (ψ z)) :=
    (show ∀ᶠ z in 𝓝 (x:ℂ), z∈U from hU.mem_nhds hx).and (((hψ _ hx).continuousAt.tendsto.eventually
      ((isOpen_analyticAt ℂ g).mem_nhds hg)).and (eventually_nhdsWithin_iff.mp heq))
  obtain ⟨s,hs,hsub⟩ := Metric.mem_nhds_iff.mp hall
  let B := ball (x:ℂ) s
  let V := ψ '' B
  let I := ψ '' Targets.upperHalf U ∩ V
  have hBU : B⊆U := fun _ hz => (hsub hz).1
  have he : I=ψ '' (B∩ISO.openUpper) := by
    ext y
    constructor
    · rintro ⟨⟨z,hz,rfl⟩,⟨w,hw,hwe⟩⟩
      have h := hinj (hBU hw) hz.1 hwe
      exact ⟨z,⟨h ▸ hw,hz.2⟩,rfl⟩
    · rintro ⟨z,⟨hz,hu⟩,rfl⟩
      exact ⟨⟨z,⟨hBU hz,hu⟩,rfl⟩,⟨z,hz,rfl⟩⟩
  have hpre : IsPreconnected I := by
    rw [he]
    apply ((convex_ball (x:ℂ) s).inter (convex_halfSpace_im_gt 0)).isPreconnected.image
    exact hψ.continuousOn.mono (fun z hz => hBU hz.1)
  have hxcl : (x:ℂ)∈closure (B∩ISO.openUpper) := by
    apply mem_closure_iff_nhdsWithin_neBot.mpr
    rw [nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (x:ℂ) hs))]
    exact upper_neBot x
  have hc : ψ (x:ℂ)∈closure I := by
    rw [he]
    exact mem_closure_image (hψ _ hx).continuousAt hxcl
  obtain ⟨v,hv⟩ := closure_nonempty_iff.mp ⟨_,hc⟩
  have heqI : EqOn g f I := by
    rw [he]
    rintro _ ⟨z,⟨hz,hu⟩,rfl⟩
    exact ((hsub hz).2.2 hu).symm
  refine ⟨V,image_open hψ hd isOpen_ball hBU,⟨(x:ℂ),mem_ball_self hs,rfl⟩,g,?_,v,hv,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact (hsub hz).2.1.differentiableAt.differentiableWithinAt
  · change ψ (x:ℂ)∈closure (connectedComponentIn I v)
    rw [hpre.connectedComponentIn hv]
    exact hc
  · change EqOn g f (connectedComponentIn I v)
    rw [hpre.connectedComponentIn hv]
    exact heqI

end
end LinIsing.UISDC.SeparantProof

/-! Long manuscript 2690–2729. Minimality, the boundary IFT and
interior-initial-value ODE, continuous zero trace on a genuinely open
boundary arc, reflection and return by the complex identity theorem. -/
namespace LinIsing.UISDC.SeparantProof
noncomputable section
open Set Filter Complex Metric MvPolynomial
open scoped Topology BigOperators
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

theorem rectangle_inside {U : Set ℂ} (hU : IsOpen U) {x : ℝ} (hx : (x:ℂ)∈U) :
    ∃ R>0, realCollar (x-R) (x+R) R ⊆ U := by
  obtain ⟨s,hs,hb⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let R := s/3
  have hR : 0<R := by dsimp [R]; positivity
  refine ⟨R,hR,?_⟩
  intro z hz
  apply hb
  have hr : x-R<z.re ∧ z.re<x+R := hz.1
  have hi : -R<z.im ∧ z.im<R := hz.2
  have har : |z.re-x|<R := abs_lt.mpr ⟨by linarith [hr.1],by linarith [hr.2]⟩
  have hai : |z.im|<R := abs_lt.mpr hi
  rw [Metric.mem_ball,dist_eq_norm]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,sub_zero]
  dsimp [R] at *
  linarith

def traceJet (r : ℕ) (G : Fin (r+1) → ℂ → ℂ) (z : ℂ) : Fin (r+2) → ℂ :=
  Fin.cons z (fun i => G i z)

theorem trace_continuous {r : ℕ} {G : Fin (r+1) → ℂ → ℂ} {K : Set ℂ}
    (hG : ∀ i, ContinuousOn (G i) K) (i : Fin (r+2)) :
    ContinuousOn (fun z => traceJet r G z i) K := by
  induction i using Fin.cases with
  | zero => exact continuousOn_id
  | succ i => exact hG i

theorem trace_matches {r : ℕ} {G : Fin (r+1) → ℂ → ℂ} {f : ℂ → ℂ} {S : Set ℂ}
    (heq : ∀ i,EqOn (G i) (iteratedDeriv i.val f) S) {z : ℂ} (hz : z∈S) :
    traceJet r G z=ISO.jetArguments r f z := by
  funext i
  induction i using Fin.cases with
  | zero => rfl
  | succ i => exact heq i hz

theorem arc_zero {D : Set ℂ} {f : ℂ → ℂ} {r : ℕ} {P : MvPolynomial (Fin (r+2)) ℂ}
    (hf : AnalyticOnNhd ℂ f D) (hP : EqOn (fun z => eval (ISO.jetArguments r f z) P) (fun _ => 0) D)
    {a : ℝ} (ha : 0<a) {ψ : ℂ → ℂ}
    (hψ : AnalyticOnNhd ℂ ψ (ball 0 a)) (hinj : InjOn ψ (ball 0 a))
    (hd : ∀ z∈ball 0 a,deriv ψ z≠0) (hmap : ψ '' Targets.upperHalf (ball 0 a) ⊆ D)
    (htr : ∀ j≤r, ∃ g : ℂ → ℂ, ContinuousOn g (ψ '' Targets.closedHalf (ball 0 a)) ∧
      EqOn g (iteratedDeriv j f) (ψ '' Targets.upperHalf (ball 0 a)))
    (hdense : ψ '' Targets.realArc (ball 0 a) ⊆ closure {q∈ψ '' Targets.realArc (ball 0 a) |
      ¬Targets.Extends (ψ '' Targets.upperHalf (ball 0 a)) f q}) :
    EqOn (ISO.separantValue r P f) (fun _ => 0) (ψ '' Targets.upperHalf (ball 0 a)) := by
  let U : Set ℂ := ball 0 a
  let K := ψ '' Targets.closedHalf U
  let A := ψ '' Targets.realArc U
  let S := ψ '' Targets.upperHalf U
  let B := {q∈A | ¬Targets.Extends S f q}
  have hG (i : Fin (r+1)) := htr i.val (by omega)
  choose G hG using hG
  let T := traceJet r G
  let Q := pderiv (Fin.last (r+1)) P
  have hTA (i) : ContinuousOn (fun z => T z i) K := trace_continuous (fun i => (hG i).1) i
  have hTeq {z} (hz : z∈S) : T z=ISO.jetArguments r f z := trace_matches (fun i => (hG i).2) hz
  have hSK : S⊆K := image_mono (fun _ h => ⟨h.1,h.2.le⟩)
  have hAK : A⊆K := image_mono (fun _ h => ⟨h.1,h.2.ge⟩)
  have hBK : B⊆K := fun q hq => hAK hq.1
  have hφK {x : ℝ} (hx : (x:ℂ)∈U) : ψ (x:ℂ)∈K := ⟨(x:ℂ),⟨hx,by simp⟩,rfl⟩
  have hTlim {x : ℝ} (hx : (x:ℂ)∈U) (i) :
      Tendsto (fun z => ISO.jetArguments r f (ψ z) i) (𝓝[ISO.openUpper] (x:ℂ)) (𝓝 (T (ψ (x:ℂ)) i)) := by
    have hm : MapsTo ψ (Targets.upperHalf U) K := fun z hz => hSK ⟨z,hz,rfl⟩
    have hnear : 𝓝[Targets.upperHalf U] (x:ℂ)=𝓝[ISO.openUpper] (x:ℂ) :=
      nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hx))
    rw [←hnear]
    have hψL := (hψ _ hx).continuousAt.continuousWithinAt.tendsto_nhdsWithin hm
    have htt : Tendsto (fun q => T q i) (𝓝[K] (ψ (x:ℂ))) (𝓝 (T (ψ (x:ℂ)) i)) := hTA i _ (hφK hx)
    apply (htt.comp hψL).congr'
    filter_upwards [self_mem_nhdsWithin (s:=Targets.upperHalf U)] with z hz
    exact congrFun (hTeq ⟨z,hz,rfl⟩) i
  have hbad : ∀ q∈B,eval (T q) Q=0 := by
    rintro q ⟨⟨z,hz,rfl⟩,hob⟩
    have hz' : (z.re:ℂ)=z := Complex.ext (by simp) (by simpa only [Complex.ofReal_im] using hz.2.symm)
    have hx : (z.re:ℂ)∈U := hz' ▸ hz.1
    have hh : ¬Targets.Extends S f (ψ (z.re:ℂ)) := hz' ▸ hob
    rw [←hz']
    by_contra hs
    obtain ⟨R,hR,hrect⟩ := rectangle_inside (U:=U) isOpen_ball hx
    have hi : z.re∈Ioo (z.re-R) (z.re+R) := ⟨by linarith,by linarith⟩
    have hm {w : ℂ} (hw : w∈upperCollar (z.re-R) (z.re+R) R) : ψ w∈S :=
      ⟨w,⟨hrect hw.1,hw.2⟩,rfl⟩
    obtain ⟨g,hg,he⟩ := nonzero_separant_germ hR hi (hψ.mono hrect)
      (fun _ hw => hf _ (hmap (hm hw))) (fun _ hw => hP (hmap (hm hw)))
      (T (ψ (z.re:ℂ))) (fun i => by rw [rect_filter hR hi]; exact hTlim hx i) hs
    rw [rect_filter hR hi] at he
    exact hh (chart_germ_extends (U:=U) isOpen_ball hx hψ hinj hd hg he)
  have hEval (w : Fin (r+2) → ℂ) : ContinuousAt (fun v : Fin (r+2) → ℂ => eval v Q) w :=
    (AnalyticAt.aeval_mvPolynomial (fun i =>
      (ContinuousLinearMap.proj i : (Fin (r+2) → ℂ) →L[ℂ] ℂ).analyticAt w) Q).continuousAt
  have hallzero (q : ℂ) (hq : q∈A) : eval (T q) Q=0 := by
    have : NeBot (𝓝[B] q) := mem_closure_iff_nhdsWithin_neBot.mp (hdense hq)
    have htl : Tendsto T (𝓝[B] q) (𝓝 (T q)) :=
      tendsto_pi_nhds.mpr (fun i => (hTA i q (hAK hq)).mono hBK)
    apply tendsto_nhds_unique ((hEval _).tendsto.comp htl)
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin (s:=B) (a:=q)] with z hz
    exact (hbad z hz).symm
  let V := fun z => ISO.separantValue r P f (ψ z)
  have hV : AnalyticOnNhd ℂ V (ball (0:ℂ) a ∩ ISO.openUpper) := by
    intro z hz
    exact (ISO.polynomial_curve_analytic Q
      (fun i => ISO.jet_arguments_analytic (hf _ (hmap ⟨z,hz,rfl⟩)) i)).comp (hψ z hz.1)
  have hlim (x : ℝ) (hx : (x:ℂ)∈U) : Tendsto V (𝓝[ISO.openUpper] (x:ℂ)) (𝓝 0) := by
    have hxA : ψ (x:ℂ)∈A := ⟨(x:ℂ),⟨hx,by simp⟩,rfl⟩
    have H:=((hEval _).tendsto.comp (tendsto_pi_nhds.mpr (hTlim hx)))
    change Tendsto V (𝓝[ISO.openUpper] (x:ℂ)) (𝓝 (eval (T (ψ (x:ℂ))) Q)) at H
    rwa [hallzero _ hxA] at H
  have hZ := ISO.schwarz_reflect_zero_trace (x:=0) ha hV hlim
  rintro _ ⟨z,hz,rfl⟩
  exact hZ hz

theorem manuscript_separant : Targets.separantCriterionTarget := by
  intro D f hD hconn hdiff hcharts z hz r P hP hrel
  have hf := hdiff.analyticOnNhd hD
  have hj (w : ℂ) : (Fin.cases w (fun j : Fin (r+1) => iteratedDeriv j.val f w)) =
      ISO.jetArguments r f w := by funext i; induction i using Fin.cases <;> rfl
  have H : ISO.hasGermRelation f z := ⟨r,P,hP,by simpa only [hj] using hrel⟩
  obtain ⟨n,Q,hQ⟩ := ISO.least_relation_exists H
  let F := fun w => eval (ISO.jetArguments n f w) Q
  have hF : AnalyticOnNhd ℂ F D := fun w hw => ISO.polynomial_curve_analytic Q
    (fun i => ISO.jet_arguments_analytic (hf w hw) i)
  have hSep : AnalyticOnNhd ℂ (ISO.separantValue n Q f) D := fun w hw =>
    ISO.polynomial_curve_analytic (pderiv (Fin.last (n+1)) Q) (fun i => ISO.jet_arguments_analytic (hf w hw) i)
  have hQall : EqOn F (fun _ => 0) D := hF.eqOn_of_preconnected_of_eventuallyEq
    (fun _ _ => analyticAt_const) hconn.isPreconnected hz hQ.2.1
  obtain ⟨a,ha,ψ,hψ,hinj,hd,hS,_,hT,hO⟩ := hcharts n
  let U := ball (0:ℂ) a
  let S := ψ '' Targets.upperHalf U
  have hside := arc_zero hf hQall ha hψ hinj hd hS hT hO
  have hSopen : IsOpen S := image_open hψ hd (isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im))
    inter_subset_left
  let w : ℂ := ((a/2:ℝ):ℂ)*I
  have hw : w∈Targets.upperHalf U := by
    constructor
    · change dist w 0<a
      rw [dist_zero_right,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (half_pos ha)]
      exact half_lt_self ha
    · simpa [w,Complex.mul_im] using half_pos ha
  have hp : ψ w∈S := ⟨w,hw,rfl⟩
  have hsepAll := hSep.eqOn_of_preconnected_of_eventuallyEq (g:=fun _ => 0)
    (fun _ _ => analyticAt_const) hconn.isPreconnected (hS hp)
    (Filter.eventually_of_mem (hSopen.mem_nhds hp) (fun u hu => hside hu))
  exact ISO.least_separant_germ_nonzero hQ
    (Filter.eventually_of_mem (hD.mem_nhds hz) (fun u hu => hsepAll hu))

end
end LinIsing.UISDC.SeparantProof

