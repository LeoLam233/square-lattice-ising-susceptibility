import IsingCommon.UISDCLocalParameterDensity
import IsingCommon.UISDCFrechetJets

/-! Compact parameter differentiation of the actual odd torus integrals.
The analytic two-scalar kernel precedes composition with the given
Frechet-holomorphic chart on its original parameter polydisk. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Complex Filter Metric MeasureTheory BoundaryJets.Tails
open scoped Topology BigOperators

def freeOddIntegral (d : ℕ) (φ : ℝ) (sheet : ℤ) (p : ℂ × ℂ) : ℂ :=
  ∫ x in fundamentalCube d,freeOddKernel φ sheet (p,realAngleInclusion x)

theorem free_integral_is_physical {s : ℕ} (F : Family s) (η : Fin s→ℂ) (d : ℕ) (t : ℂ) :
    freeOddIntegral d (phase F) F.logSheet (t,F.chart t η)=oddTorusTerm F η d t := by
  unfold freeOddIntegral oddTorusTerm
  apply setIntegral_congr_fun (fundamentalCube_measurable d)
  intro x _
  exact free_kernel_is_physical F η t x

theorem fixed_free_integral_holomorphic {s d : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ}
    (hη : η∈parameterSet F) (ho : Odd (d+1)) :
    ∃ V : Set (ℂ × ℂ),IsOpen V ∧ (0,F.chart 0 η)∈V ∧
      DifferentiableOn ℂ (freeOddIntegral d (phase F) F.logSheet) V := by
  let p₀ : ℂ × ℂ := (0,F.chart 0 η)
  let G := freeOddKernel (d:=d) (phase F) F.logSheet
  let T := Icc (fun _ : Fin d=>-Real.pi) (fun _=>Real.pi)
  have hT : IsCompact T := isCompact_Icc
  have hST : fundamentalCube d⊆T := fun x hx=>⟨fun i=>(hx i (mem_univ i)).1.le,fun i=>(hx i (mem_univ i)).2⟩
  let embed := realAngleInclusion (d:=d)
  have hE : Continuous embed := continuous_pi (fun i=>Complex.continuous_ofReal.comp (continuous_apply i))
  let ι := fun q : (ℂ × ℂ)×(Fin d→ℝ)=>(q.1,embed q.2)
  have hι : Continuous ι := continuous_fst.prodMk (hE.comp continuous_snd)
  let O := ι ⁻¹' {q | AnalyticAt ℂ G q}
  have hO : IsOpen O := (isOpen_analyticAt ℂ G).preimage hι
  have horig : ({p₀}:Set (ℂ × ℂ))×ˢ T⊆O := by
    rintro ⟨p,x⟩ ⟨hp,_⟩
    obtain rfl : p=p₀ := hp
    exact free_kernel_analytic_at_center hF hη ho x
  obtain ⟨V,W,hV,_,hp,hW,hvw⟩ := generalized_tube_lemma isCompact_singleton hT hO horig
  have hvalid {p : ℂ × ℂ} (hp : p∈V) {x : Fin d→ℝ} (hx : x∈T) : AnalyticAt ℂ G (p,embed x) :=
    show (p,x)∈O from hvw ⟨hp,hW hx⟩
  refine ⟨V,hV,hp (mem_singleton _),?_⟩
  intro p hpin
  let K := fun (p : ℂ × ℂ) (x : Fin d→ℝ)=>G (p,embed x)
  let dK := fun (p : ℂ × ℂ) (x : Fin d→ℝ)=>(fderiv ℂ G (p,embed x)).comp
    (ContinuousLinearMap.inl ℂ (ℂ × ℂ) (Fin d→ℂ))
  have hcont {z : ℂ × ℂ} (hz : z∈V) : ContinuousOn (K z) T := by
    intro x hx
    exact ((hvalid hz hx).continuousAt.comp (f:=fun x=>(z,embed x)) (continuous_const.prodMk hE).continuousAt).continuousWithinAt
  have hdiff {z : ℂ × ℂ} (hz : z∈V) {x : Fin d→ℝ} (hx : x∈T) : HasFDerivAt (fun q=>K q x) (dK z x) z := by
    have hG : HasFDerivAt G (fderiv ℂ G (z,embed x)) (z,embed x) := (hvalid hz hx).differentiableAt.hasFDerivAt
    exact hG.comp z (hasFDerivAt_prodMk_left (𝕜:=ℂ) z (embed x))
  have hdcont (q : (ℂ × ℂ)×(Fin d→ℝ)) (hp' : q.1∈V) (hq : q.2∈T) : ContinuousAt (fun v=>dK v.1 v.2) q :=
    (((hvalid hp' hq).contDiffAt.continuousAt_fderiv one_ne_zero).comp (f:=ι) hι.continuousAt).clm_comp continuousAt_const
  obtain ⟨R,hR,hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hpin)
  let P := closedBall p (R/2)
  have hR' := half_pos hR
  have hPV : P⊆V := (closedBall_subset_ball (half_lt_self hR)).trans hball
  have hP : P∈𝓝 p := closedBall_mem_nhds p hR'
  obtain ⟨M,hM⟩ := ((isCompact_closedBall p (R/2)).prod hT).exists_bound_of_continuousOn
    (show ContinuousOn (fun q : (ℂ × ℂ)×(Fin d→ℝ)=>dK q.1 q.2) (P×ˢT)
      from fun q hq=>(hdcont q (hPV hq.1) hq.2).continuousWithinAt)
  have hm : ∀ᶠ z in 𝓝 p,AEStronglyMeasurable (K z) (volume.restrict (fundamentalCube d)) :=
    Filter.eventually_of_mem (hV.mem_nhds hpin) (fun z hz=>((hcont hz).mono hST).aestronglyMeasurable (fundamentalCube_measurable d))
  have hi : Integrable (K p) (volume.restrict (fundamentalCube d)) :=
    ((hcont hpin).integrableOn_compact hT).mono_set hST
  have hdm : AEStronglyMeasurable (dK p) (volume.restrict (fundamentalCube d)) := by
    apply ContinuousOn.aestronglyMeasurable _ (fundamentalCube_measurable d)
    intro x hx
    exact ((hdcont (p,x) hpin (hST hx)).comp (f:=fun x=>(p,x)) (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  have ha := ae_restrict_mem (μ:=volume) (fundamentalCube_measurable d)
  have hb : ∀ᵐ x∂volume.restrict (fundamentalCube d),∀ z∈P,‖dK z x‖≤M :=
    ha.mono (fun x hx z hz=>hM (z,x) ⟨hz,hST hx⟩)
  have hD : ∀ᵐ x∂volume.restrict (fundamentalCube d),∀ z∈P,HasFDerivAt (fun u=>K u x) (dK z x) z :=
    ha.mono (fun x hx z hz=>hdiff (hPV hz) (hST hx))
  let : IsFiniteMeasure (volume.restrict (fundamentalCube d)) := fundamentalCube_finite d
  exact (hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜:=ℂ) (μ:=volume.restrict (fundamentalCube d))
    (F:=K) (F':=dK) (bound:=fun _=>M) hP hm hi hdm hb (integrable_const _) hD).differentiableAt.differentiableWithinAt

theorem particle_parameter_jet_holomorphic {s : ℕ} {F : Family s} (hF : Admissible F) (m j : ℕ) :
    DifferentiableOn ℂ (fun η=>normalizedParticleJet F η m j 0) (parameterSet F) := by
  intro η hη
  let d := 2*m
  let p₀ : ℂ×(Fin s→ℂ) := (0,η)
  obtain ⟨V,hV,hv,hfree⟩ := fixed_free_integral_holomorphic hF hη (show Odd (d+1) from ⟨m,rfl⟩)
  let u := fun p : ℂ×(Fin s→ℂ)=>(p.1,F.chart p.1 p.2)
  let W := ball (0:ℂ) F.radius×ˢparameterSet F
  have hW : IsOpen W := isOpen_ball.prod (parameterSet_isOpen F)
  obtain ⟨_,_,_,_,_,hR,_,hhol,_⟩ := hF
  have hu : DifferentiableOn ℂ u W := differentiableOn_fst.prodMk hhol
  let U := W∩u ⁻¹' V
  have hU : IsOpen U := hu.continuousOn.isOpen_inter_preimage hW hV
  have hz : p₀∈U := ⟨⟨mem_ball_self hR,hη⟩,hv⟩
  let f := fun p : ℂ×(Fin s→ℂ)=>oddTorusTerm F p.2 d p.1
  have hf : DifferentiableOn ℂ f U := by
    have hh := (hfree.comp (hu.mono (inter_subset_left (s:=W) (t:=u ⁻¹' V))) (fun _ hx=>hx.2))
    apply hh.congr
    intro p _
    exact (free_integral_is_physical F p.2 d p.1).symm
  let I := Noncollinear.mixedDirections (d:=s) j []
  let g := Noncollinear.directionalJets I f
  have hg := Noncollinear.jets_holomorphic hU hf I (Noncollinear.mixed_direction_norm j [])
  let incl := fun ξ : Fin s→ℂ=>((0:ℂ),ξ)
  have hIncl : DifferentiableAt ℂ incl η := (differentiableAt_const _).prodMk differentiableAt_id
  have hjoint : DifferentiableAt ℂ (fun ξ=>g (incl ξ)) η :=
    (hg.differentiableAt (hU.mem_nhds hz)).comp η hIncl
  have hd : DifferentiableAt ℂ (fun ξ=>g (incl ξ)/(j.factorial:ℂ)) η := by
    simpa only [div_eq_mul_inv] using hjoint.mul_const ((j.factorial:ℂ)⁻¹)
  apply DifferentiableAt.differentiableWithinAt
  apply hd.congr_of_eventuallyEq
  have hevent := hIncl.continuousAt.eventually (hU.mem_nhds hz)
  filter_upwards [hevent] with ξ hξ
  have he := Noncollinear.mixed_jet_holomorphic hU hf hξ [] j
  simpa only [normalizedParticleJet,Complex.ofReal_zero,neg_zero,Collar.mixedDerivative,Collar.parameterDerivative,
    I,f,g,incl] using congrArg (fun z : ℂ=>z/(j.factorial:ℂ)) he.symm

end
end LinIsing.UISDC.Negative
