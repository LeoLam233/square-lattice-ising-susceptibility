import IsingCommon.ISOLocalChartJets
import IsingCommon.ISOTailOnRay

/-! Separate the true kth derivative of an entire cutoff chart into
its highest pole and the lower pole integral. Take the common complex
rotation after integration on the same ray as every other chart. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric MeasureTheory
open scoped Topology BigOperators

def localTopTerm {m : ℕ} (σ : Sign) (x q : ℝ) (L : ℂ) (j : ℕ) (η : ℂ) (y : Fin m → ℝ) : ℂ :=
  (planeVandermonde (realTangentMap y):ℂ)*topPoleTerm (chartB σ x q L) (chartD σ x q L) j (η,complexTangent (independentAngles y))

theorem cutoff_jet_split {m : ℕ} {σ : Sign} {x q ε : ℝ} (hx : 0<x) (h₂ : x<2) (hc : isCollision σ x (m+1) q) (he : 0<ε) (j : ℕ) :
    let L := 1+(ε:ℂ)*I
    ∀ᶠ R in 𝓝[>] (0:ℝ),∃ ρ>0,∀ η : ℂ,‖η‖<ρ → 0<η.im →
      IntegrableOn (fun y : Fin m → ℝ => (collisionCutoff 0 R y:ℂ)*localTopTerm σ x q L j η y) (chartWindow m R) volume ∧
      iteratedDeriv j (localChartIntegral m σ x q L R) η=
        cutoffIntegral (m:=m) R (localTopTerm σ x q L j) η+cutoffIntegral (m:=m) R (localLowerTerm σ x q L j) η := by
  let L : ℂ := 1+(ε:ℂ)*I
  let B := chartB (n:=m+1) σ x q L
  let D := chartD (n:=m+1) σ x q L
  obtain ⟨ρ,hρ,hg⟩ := near_chart_quotient_analytic hx h₂ hc he
  have hR : ∀ᶠ R in 𝓝[>] (0:ℝ),R<ρ := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hρ)
  filter_upwards [hR,physical_local_chart_jets (m:=m) hx h₂ hc he] with R hR hj
  obtain ⟨r,hr,hj⟩ := hj
  refine ⟨min r ρ,lt_min hr hρ,?_⟩
  intro η hη hi
  let K := chartWindow m R
  let Z := fun y : Fin m → ℝ => (η,complexTangent (independentAngles y))
  let χ := fun y : Fin m → ℝ => (collisionCutoff 0 R y:ℂ)
  let V := fun y : Fin m → ℝ => (planeVandermonde (realTangentMap y):ℂ)
  have hZ : Continuous Z := continuous_const.prodMk ((complexAngles_continuous (m+1)).comp (independentAngles_continuous m))
  have hχ : Continuous χ := continuous_ofReal.comp (collisionCutoff_smooth (d:=1) (m:=m) 0 R).continuous
  have hV : Continuous V := continuous_ofReal.comp (independentVandermonde_continuous m)
  have hpt (y : Fin m → ℝ) (hy : y∈K) : AnalyticAt ℂ B (Z y) ∧ AnalyticAt ℂ D (Z y) ∧ D (Z y)≠0 :=
    hg η (hη.trans_le (min_le_right _ _)) hi y (((norm_independent_le_plane y).trans (chartWindow_mem.mp hy)).trans_lt hR)
  have htop : IntegrableOn (fun y => χ y*localTopTerm σ x q L j η y) K volume := by
    apply ContinuousOn.integrableOn_compact (chartWindow_compact m R)
    intro y hy
    obtain ⟨hb,hd,hne⟩ := hpt y hy
    exact (hχ.continuousAt.mul (hV.continuousAt.mul ((topPoleTerm_continuousAt hb hd hne j).comp (f:=Z) hZ.continuousAt))).continuousWithinAt
  have hlow : IntegrableOn (fun y => χ y*localLowerTerm σ x q L j η y) K volume := by
    apply ContinuousOn.integrableOn_compact (chartWindow_compact m R)
    intro y hy
    obtain ⟨hb,hd,hne⟩ := hpt y hy
    have hn := ((poleNumerator_analytic hb hd j).2.continuousAt.comp (f:=Z) hZ.continuousAt)
    have hD := hd.continuousAt.comp (f:=Z) hZ.continuousAt
    exact (hχ.continuousAt.mul ((hV.continuousAt.mul hn).div (hD.pow j) (pow_ne_zero j hne))).continuousWithinAt
  refine ⟨htop,?_⟩
  rw [hj η (hη.trans_le (min_le_left _ _)) hi j]
  change (∫ y in K,χ y*localDensityDerivative σ x q L j η y)=_+_
  rw [cutoffIntegral,cutoffIntegral,←integral_add htop hlow]
  apply setIntegral_congr_fun (chartWindow_compact m R).measurableSet
  intro y hy
  obtain ⟨hb,hd,hne⟩ := hpt y hy
  have hs := highest_energy_pole j hb hd hne
  change χ y*(V y*iteratedDeriv j (fun z => B (z,(Z y).2)/D (z,(Z y).2)) η)=
    χ y*(V y*topPoleTerm B D j (Z y))+χ y*(V y*lowerPoleNumerator B D j (Z y)/(D (Z y))^j)
  change iteratedDeriv j _ η=topPoleTerm B D j (Z y)+lowerPoleNumerator B D j (Z y)/(D (Z y))^j at hs
  rw [hs]; ring

theorem rotated_top_integral {m : ℕ} (σ : Sign) (x q : ℝ) (L : ℂ) (k : ℕ) (R t : ℝ)
    (hi : IntegrableOn (fun y : Fin m → ℝ => (collisionCutoff 0 R y:ℂ)*localTopTerm σ x q L k (L^2*(t:ℂ)) y) (chartWindow m R) volume) :
    (phaseRotation (derivativePhase (m+1) k L)*cutoffIntegral (m:=m) R (localTopTerm σ x q L k) (L^2*(t:ℂ))).re=
      rotatedTopCutoff m σ x q L k R t := by
  let ω := phaseRotation (derivativePhase (m+1) k L)
  let G := fun y : Fin m → ℝ => (collisionCutoff 0 R y:ℂ)*localTopTerm σ x q L k (L^2*(t:ℂ)) y
  change (ω*∫ y in chartWindow m R,G y).re=_
  rw [←integral_const_mul]
  have he := integral_re (hi.const_mul ω)
  change (∫ y in chartWindow m R,(ω*G y).re)=(∫ y in chartWindow m R,ω*G y).re at he
  rw [←he]
  apply setIntegral_congr_fun (chartWindow_compact m R).measurableSet
  intro y _
  let u := topPoleTerm (chartB σ x q L) (chartD σ x q L) k (rayChart L (t,independentAngles y))
  change (ω*((collisionCutoff 0 R y:ℂ)*((planeVandermonde (realTangentMap y):ℂ)*u))).re=
    collisionCutoff 0 R y*planeVandermonde (realTangentMap y)*(ω*u).re
  rw [show ω*((collisionCutoff 0 R y:ℂ)*((planeVandermonde (realTangentMap y):ℂ)*u))=
    ((collisionCutoff 0 R y*planeVandermonde (realTangentMap y):ℝ):ℂ)*(ω*u) by push_cast; ring]
  simp [Complex.mul_re]

theorem tilted_offset_germ {ε : ℝ} (he : 0<ε) :
    Tendsto (fun t : ℝ => (1+(ε:ℂ)*I)^2*(t:ℂ)) (𝓝[>] 0) (𝓝[openUpper] 0) := by
  have h := tilted_ray_upper (x:=0) he
  unfold ray at h
  simpa only [Complex.ofReal_zero,zero_add] using h

theorem complete_critical_chart_divergence {m : ℕ} (hm : 0<m) {σ : Sign} {x q ε : ℝ}
    (hx : 0<x) (h₂ : x<2) (hc : isCollision σ x (m+1) q) (he : 0<ε) :
    let L := 1+(ε:ℂ)*I
    let k := criticalOrder (m+1)
    ∀ᶠ R in 𝓝[>] (0:ℝ),Tendsto (fun t : ℝ => (phaseRotation (derivativePhase (m+1) k L)*
      iteratedDeriv k (localChartIntegral m σ x q L R) (L^2*(t:ℂ))).re) (𝓝[>] 0) atTop := by
  let L : ℂ := 1+(ε:ℂ)*I
  let k := criticalOrder (m+1)
  let ω := phaseRotation (derivativePhase (m+1) k L)
  have hL : L≠0 := by intro h; have h' := congrArg Complex.re h; simp [L,Complex.mul_re] at h'
  have low := actual_lower_poles_uniform hm hx h₂ hc he (j:=k) le_rfl
  filter_upwards [cutoff_jet_split hx h₂ hc he k,physical_complete_top_cutoff hm hL hx h₂ hc,uniform_cutoff_integral_bound hm low] with R hs ht hl
  obtain ⟨r,hr,hS⟩ := hs
  obtain ⟨ρ,hρ,M,hM⟩ := hl
  let η := fun t : ℝ => L^2*(t:ℂ)
  have hη : Tendsto η (𝓝[>] 0) (𝓝[openUpper] 0) := tilted_offset_germ he
  have hv := hη.eventually (self_mem_nhdsWithin : openUpper∈𝓝[openUpper] (0:ℂ))
  have hn : ∀ᶠ t in 𝓝[>] (0:ℝ),‖η t‖<min r ρ := by
    have hc' : Tendsto η (𝓝[>] 0) (𝓝 (0:ℂ)) := hη.mono_right nhdsWithin_le_nhds
    simpa only [mem_ball,dist_zero_right] using hc'.eventually (ball_mem_nhds 0 (lt_min hr hρ))
  apply tendsto_atTop_mono' _ _ (tendsto_atTop_add_const_right _ (-(‖ω‖*M)) ht)
  filter_upwards [hv,hn] with t him hnorm
  have hsplit := hS (η t) (hnorm.trans_le (min_le_left _ _)) him
  have hlow := hM (η t) (show 0≤(η t).im from le_of_lt him) (hnorm.trans_le (min_le_right _ _))
  rw [hsplit.2,mul_add,Complex.add_re,rotated_top_integral σ x q L k R t hsplit.1]
  have hreal : -(‖ω‖*M)≤(ω*cutoffIntegral (m:=m) R (localLowerTerm σ x q L k) (η t)).re := by
    have hu : |(ω*cutoffIntegral (m:=m) R (localLowerTerm σ x q L k) (η t)).re|≤‖ω‖*M := (Complex.abs_re_le_norm _).trans (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left hlow (norm_nonneg _))
    exact (abs_le.mp hu).1
  linarith

end
end LinIsing.ISO
