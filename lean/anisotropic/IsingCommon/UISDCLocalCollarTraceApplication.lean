import IsingCommon.UISDCLocalPhysicalTraceChart
import IsingCommon.UISDCManuscriptCollarJets

/-! Application of the proved all-orders negative-odd trace of the
noncollinear collar.  The eventual agreement is of physical functions.
The coefficients read off on the ray therefore agree with all inward limits. -/

namespace LinIsing.UISDC.Negative.Transport
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators

def upperHalf : Set ℂ := {w | 0<w.im}

theorem collar_half_limits {b δ : ℝ} (hδ : 0<δ)
    {A : ℂ→ℂ} {sheet : ℤ} (hF : Collar.Admissible (singletonCollar b δ A sheet)) (u : Fin 0→ℂ) :
    let g := fun w=>Collar.mixedTail (singletonCollar b δ A sheet) 1 w u
    ∃ c : ℕ→ℂ,∀ j,Tendsto (fun w=>jetAt g w j) (𝓝[upperHalf] (b:ℂ)) (𝓝 (c j)) := by
  let F := singletonCollar b δ A sheet
  let g := fun w=>Collar.mixedTail F 1 w u
  obtain ⟨y,hy,H⟩ := Noncollinear.complete_negative_odd_trace F hF rfl
  let T := fun (j : ℕ) (z : ℂ)=>∑' N,iteratedDeriv j (Noncollinear.oddExtended F u N) z
  have hT (j : ℕ) : ContinuousOn (T j) (Collar.strip F.a F.b y) ∧
      EqOn (T j) (iteratedDeriv j g) (Collar.inside F.a F.b y) :=
    H u (subset_closure (singleton_parameter b δ A sheet u)) j
  let S := Collar.strip (b-δ) (b+δ) y
  let U := Collar.inside (b-δ) (b+δ) y
  have hs : (b:ℂ)∈S := ⟨⟨by change b-δ≤b;linarith only [hδ],by change b≤b+δ;linarith only [hδ]⟩,
    ⟨le_rfl,hy.le⟩⟩
  have hre : ∀ᶠ z : ℂ in 𝓝 (b:ℂ),z.re∈Ioo (b-δ) (b+δ) :=
    continuous_re.continuousAt.eventually (Ioo_mem_nhds (by change b-δ<b;linarith only [hδ])
      (by change b<b+δ;linarith only [hδ]))
  have him : ∀ᶠ z : ℂ in 𝓝 (b:ℂ),z.im<y := continuous_im.continuousAt.eventually (Iio_mem_nhds hy)
  have hu : ∀ᶠ z : ℂ in 𝓝[upperHalf] (b:ℂ),z∈U := by
    filter_upwards [hre.filter_mono nhdsWithin_le_nhds,him.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin (s:=upperHalf)] with z hz hzy hzi
    exact ⟨⟨⟨hz.1.le,hz.2.le⟩,⟨hzi.le,hzy.le⟩⟩,hzi⟩
  have hs' : Tendsto id (𝓝[upperHalf] (b:ℂ)) (𝓝[S] (b:ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨nhdsWithin_le_nhds,hu.mono (fun _ hz=>hz.1)⟩
  refine ⟨fun j=>T j b/(j.factorial:ℂ),?_⟩
  intro j
  have hc := (((hT j).1 (x:=(b:ℂ)) hs).tendsto.comp hs').div_const (j.factorial:ℂ)
  apply hc.congr'
  filter_upwards [hu] with z hz
  exact congrArg (fun v : ℂ=>v/(j.factorial:ℂ)) ((hT j).2 hz)

theorem analytic_target_of_local_coordinate {f g h : ℂ→ℂ} {z : ℂ} (hh : AnalyticAt ℂ h z)
    (hd : deriv h z≠0) (hf : AnalyticAt ℂ f z) (heq : f=ᶠ[𝓝 z] g∘h) : AnalyticAt ℂ g (h z) := by
  let H := hh.hasStrictDerivAt
  let v := H.localInverse _ _ _ hd
  have hv : AnalyticAt ℂ v (h z) := hh.analyticAt_localInverse hd
  have hleft : v (h z)=z := (H.eventually_left_inverse hd).self_of_nhds
  have hright : ∀ᶠ w in 𝓝 (h z),h (v w)=w := H.eventually_right_inverse hd
  have hvt : Tendsto v (𝓝 (h z)) (𝓝 z) := by simpa only [hleft] using hv.continuousAt.tendsto
  apply (hf.comp_of_eq hv hleft).congr
  filter_upwards [hvt.eventually heq,hright] with w h₁ h₂
  simpa only [Function.comp_apply,h₂] using h₁

theorem whole_side_jets_of_collar {s : ℕ} {F : Family s}
    (hF : Admissible F) {η : Fin s→ℂ} (hη : η∈parameterSet F) :
    ∃ r>0,(∀ᶠ t in 𝓝[inwardDomain F η r] (0:ℂ),AnalyticAt ℂ (full F η) t) ∧
      (∀ᶠ ε : ℝ in 𝓝[>] 0,-(ε:ℂ)∈inwardDomain F η r) ∧
      ∀ j,Tendsto (fun t=>jetAt (full F η) t j) (𝓝[inwardDomain F η r] (0:ℂ)) (𝓝 (boundaryJet F η j)) := by
  let b := Real.cos (phase F)
  let B := fun t=>F.chart t η
  let h := fun t : ℂ=>(b:ℂ)+B t*t
  let u : Fin 0→ℂ := fun i=>Fin.elim0 i
  obtain ⟨δ,hδ,A,hAd,hh,h0,hd,heg⟩ := edge_energy_coordinate hF hη
  let g := fun w=>Collar.mixedTail (singletonCollar b δ A F.logSheet) 1 w u
  change ∀ᶠ t in 𝓝 (0:ℂ),full F η t=(g∘h) t at heg
  have hreg : deriv h 0≠0 := hd.symm ▸ Complex.slitPlane_ne_zero (admissible_chart_slit hF hη)
  have hder : ∀ᶠ t in 𝓝 (0:ℂ),deriv h t≠0 := hh.deriv.continuousAt.eventually_ne hreg
  obtain ⟨c,hc⟩ := collar_half_limits hδ hAd u
  obtain ⟨r,hr,hρ,hdata⟩ := physical_inward_holomorphy hF (K:={η}) isCompact_singleton (singleton_subset_iff.mpr hη)
  obtain ⟨hf,_,hmem,hjet⟩ := hdata η (mem_singleton _)
  let D := inwardDomain F η r
  have hside : Tendsto h (𝓝[D] (0:ℂ)) (𝓝[upperHalf] (b:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    have hh0 : Tendsto h (𝓝 (0:ℂ)) (𝓝 (b:ℂ)) := by simpa only [h0] using hh.continuousAt.tendsto
    refine ⟨hh0.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin (s:=D)] with t ht
    change 0<((b:ℂ)+B t*t).im
    simpa only [Complex.add_im,Complex.ofReal_im,zero_add] using ht.2
  have Fana : ∀ᶠ t in 𝓝[D] (0:ℂ),AnalyticAt ℂ (full F η) t := by
    filter_upwards [self_mem_nhdsWithin (s:=D)] with t ht
    have hclip : t∈ball (0:ℂ) F.radius := mem_ball_zero_iff.mpr (ht.1.trans_le hρ)
    have hcont := (chart_slice_differentiable hF hη hclip).continuousAt.mul continuousAt_id
    have hb := (isOpen_ball.mem_nhds (show t∈ball (0:ℂ) r from mem_ball_zero_iff.mpr ht.1))
    have hy := (continuous_im.continuousAt.comp hcont).eventually (Ioi_mem_nhds ht.2)
    apply hf.analyticAt
    filter_upwards [hb,hy] with z hz hz'
    exact ⟨mem_ball_zero_iff.mp hz,hz'⟩
  have Gana : ∀ᶠ t in 𝓝[D] (0:ℂ),AnalyticAt ℂ g (h t) := by
    filter_upwards [hh.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,hder.filter_mono nhdsWithin_le_nhds,
      Fana,heg.eventually_nhds.filter_mono nhdsWithin_le_nhds] with t hh' hd' hf' heg'
    exact analytic_target_of_local_coordinate hh' hd' hf' heg'
  have hreal : Tendsto (fun ε : ℝ=>-(ε:ℂ)) (𝓝[>] (0:ℝ)) (𝓝[D] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,hmem⟩
    have hrt : Tendsto (fun ε : ℝ=>-(ε:ℂ)) (𝓝 (0:ℝ)) (𝓝 (0:ℂ)) := by
      have H := (Complex.continuous_ofReal.continuousAt (x:=(0:ℝ))).neg.tendsto
      change Tendsto (fun ε : ℝ=>-(ε:ℂ)) (𝓝 (0:ℝ)) (𝓝 (-((0:ℝ):ℂ))) at H
      simpa only [Complex.ofReal_zero,neg_zero] using H
    exact hrt.mono_left nhdsWithin_le_nhds
  refine ⟨r,hr,Fana,hmem,?_⟩
  intro j
  have H := sided_analytic_composition nhdsWithin_le_nhds hh Gana (fun m=>(hc m).comp hside) j
  have T : Tendsto (fun t=>jetAt (full F η) t j) (𝓝[D] (0:ℂ)) _ := H.congr' (by
    filter_upwards [heg.eventually_nhds.filter_mono nhdsWithin_le_nhds] with t he
    have eqf : full F η=ᶠ[𝓝 t] (g∘h) := he
    exact congrArg (fun v : ℂ=>v/(j.factorial:ℂ)) (eqf.iteratedDeriv_eq j).symm)
  have ht := tendsto_nhds_unique (T.comp hreal) (hjet j)
  exact ht ▸ T

end
end LinIsing.UISDC.Negative.Transport
