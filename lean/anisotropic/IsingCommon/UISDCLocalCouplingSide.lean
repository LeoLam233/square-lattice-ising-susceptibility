import IsingCommon.UISDCLocalCouplingFactor
import IsingCommon.UISDCLocalCurveFamily

/-! The regular negative edge in the original pair of temperature
couplings. The local physical component and the canonical inward germ
agree before identifying normalized boundary derivatives. -/
namespace LinIsing.UISDC.Negative.Transport
noncomputable section
open Set Filter Complex Metric
open scoped Topology

theorem physical_negative_half_side {V : ℂ→Coupling} {z₀ : ℂ} {b : ℝ}
    (hv : ContinuousAt V z₀) (hK : V z₀∈frontier domainH) (hs : S (V z₀)≠0)
    (hp : p (V z₀)^2≠1) (hb : |b|<1) (hi : (Frontier.ratioB (V z₀)).im<0)
    (he : Frontier.ratioC (V z₀)+Frontier.ratioB (V z₀)=(b:ℂ)) :
    ∀ᶠ z in 𝓝 z₀,V z∈domainH ↔ 0<(Frontier.ratioC (V z)+Frontier.ratioB (V z)-(b:ℂ)).im := by
  have hrep : RegularFace.represents (V z₀) b (-1) := by
    change A (V z₀)=S (V z₀)*(b:ℂ)+T (V z₀)*((-1:ℝ):ℂ)
    unfold Frontier.ratioB Frontier.ratioC at he
    field_simp [hs] at he
    push_cast
    linear_combination he
  obtain ⟨g,hg,hge,hA,_,_,R,hR,_,hside⟩ := RegularFace.physical_edge_side (phase:=.high) hK hs hp
    (by norm_num : |(-1:ℝ)|=1) hb hi.ne hrep
  have hvS := hv.eventually (g.open_source.mem_nhds hg)
  have hvB := (hA.continuousAt.comp hv).eventually (ball_mem_nhds (g (V z₀)) hR)
  filter_upwards [hvS,hvB] with z hzs hzr
  have H := (hside (g (V z)) hzr).2.1
  rw [g.left_inv hzs] at H
  have hco : (g (V z)).1=Frontier.ratioC (V z)+Frontier.ratioB (V z) := by
    rw [hge]
    simp [RegularFace.edgeChart,RegularFace.shear]
  rw [hco] at H
  change V z∈phaseDomain .high ↔ _
  rw [H,Complex.sub_im,Complex.ofReal_im,sub_zero]
  exact mul_pos_iff_of_pos_left (by simpa only [neg_one_mul] using neg_pos.mpr hi)

theorem negative_family_side {s : ℕ} {F : Family s} {η : Fin s→ℂ} {V : ℂ→Coupling} {z₀ : ℂ}
    (hv : AnalyticAt ℂ V z₀) (hK : V z₀∈frontier domainH) (hs : S (V z₀)≠0)
    (hp : p (V z₀)^2≠1) (hF : Admissible F) (hη : η∈parameterSet F)
    (hb₀ : Frontier.ratioB (V z₀)=F.chart 0 η)
    (he : Frontier.ratioC (V z₀)+Frontier.ratioB (V z₀)=(Real.cos (phase F):ℂ)) :
    let b : ℂ := Real.cos (phase F)
    let B := fun z=>Frontier.ratioB (V z)
    let C := fun z=>Frontier.ratioC (V z)
    let ψ := fun z=>(C z+B z-b)/B z
    (∀ᶠ z in 𝓝 z₀,B z=F.chart (ψ z) η) →
    ∀ {R : ℝ},0<R → (V ⁻¹' domainH)=ᶠ[𝓝 z₀](ψ ⁻¹' inwardDomain F η R) := by
  let b : ℂ := Real.cos (phase F)
  let B := fun z=>Frontier.ratioB (V z)
  let C := fun z=>Frontier.ratioC (V z)
  let ψ := fun z=>(C z+B z-b)/B z
  change (∀ᶠ z in 𝓝 z₀,B z=F.chart (ψ z) η) → ∀ {R : ℝ},0<R → _
  intro hchart R hR
  obtain ⟨hS,hT,hA⟩ := physical_coordinate_analytics (V z₀)
  have hB : AnalyticAt ℂ B z₀ := (hT.div hS hs).comp hv
  have hC : AnalyticAt ℂ C z₀ := (hA.div hS hs).comp hv
  have hi : (B z₀).im<0 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,β,hβ,hβF⟩ := hF
    rw [show B z₀=F.chart 0 η from hb₀]
    exact (hβF η hη).trans_lt (neg_lt_zero.mpr hβ)
  have hn : B z₀≠0 := by
    change Frontier.ratioB (V z₀)≠0
    rw [hb₀]
    exact Complex.slitPlane_ne_zero (admissible_chart_slit hF hη)
  obtain ⟨hψ,hzero,_⟩ := nonramified_coordinate hB hC hn he
  have hψ₀ : ψ z₀=0 := hzero
  obtain ⟨hφ₀,hφπ⟩ := admissible_phase_bounds hF
  have hb : |Real.cos (phase F)|<1 := by
    refine abs_lt.mpr ⟨?_,?_⟩
    · simpa only [Real.cos_pi] using Real.strictAntiOn_cos ⟨hφ₀.le,hφπ.le⟩ ⟨Real.pi_pos.le,le_rfl⟩ hφπ
    · simpa only [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_rfl,Real.pi_pos.le⟩ ⟨hφ₀.le,hφπ.le⟩ hφ₀
  have H := physical_negative_half_side hv.continuousAt hK hs hp hb hi he
  have hsmall : ∀ᶠ z in 𝓝 z₀,ψ z∈ball (0:ℂ) R :=
    (show ContinuousAt ψ z₀ from hψ.continuousAt).eventually (hψ₀.symm ▸ ball_mem_nhds _ hR)
  apply eventuallyEqSet_iff.mpr
  filter_upwards [H,hchart,hB.continuousAt.eventually_ne hn,hsmall] with z h hz hnz hzr
  have ht : C z+B z-b=F.chart (ψ z) η*ψ z := by rw [←hz];dsimp only [ψ];field_simp
  change (V z∈domainH) ↔ ‖ψ z‖<R ∧ 0<(F.chart (ψ z) η*ψ z).im
  rw [←ht,h]
  exact (and_iff_right (mem_ball_zero_iff.mp hzr)).symm

end
end LinIsing.UISDC.Negative.Transport
