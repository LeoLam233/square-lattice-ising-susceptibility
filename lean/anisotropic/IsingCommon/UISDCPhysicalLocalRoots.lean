import IsingCommon.UISDCPhysicalNormalizationIdentities
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! Original 1114–1116. Both compatible thermal factors use one locally
analytic square root, with either prescribed initial value. -/
namespace LinIsing.UISDC.RealLattice
noncomputable section
open Complex Set Filter Metric
open scoped Topology

theorem physical_local_compatible_roots (phase : Phase) {K₀ : Coupling}
    (hK : K₀∈phaseDomain phase) (hS : S K₀ ≠ 0) (hT : T K₀ ≠ 0)
    {u₀ : ℂ} (hsq : u₀^2=p K₀) :
    ∃ V : Set Coupling, IsOpen V ∧ K₀∈V ∧ V⊆phaseDomain phase ∧
      ∃ U : Coupling→ℂ, U K₀=u₀ ∧ AnalyticOnNhd ℂ U V ∧
        AnalyticOnNhd ℂ (fun L => U L/S L) V ∧ ∀ L∈V,
          U L ≠ 0 ∧ U L^2=p L ∧ (U L / S L)^2=T L / S L ∧
          ∀ k : ℕ,
            let n:=particleIndex phase k
            let C := (U L/S L)^n*(T L/S L)^ISO.pairCount n*
              Angular.coefficient n false 0 (angularEnergy L)
            globalParticle phase k L =
              (match phase with | .high => globalPrefix .high L/U L | .low => globalPrefix .low L)*C := by
  let P:=fun L : Coupling=>p L/p K₀
  let U:=fun L : Coupling=>u₀*(P L)^(1/2:ℂ)
  have hp₀ : p K₀≠0 := mul_ne_zero hS hT
  have hP₀ : P K₀=1:=div_self hp₀
  have hU₀ : U K₀=u₀:=by simp [U,hP₀]
  have aS (L : Coupling) : AnalyticAt ℂ S L := by
    unfold S z
    exact Complex.analyticAt_sinh.comp (analyticAt_const.mul analyticAt_fst)
  have aT (L : Coupling) : AnalyticAt ℂ T L := by
    unfold T w
    exact Complex.analyticAt_sinh.comp (analyticAt_const.mul analyticAt_snd)
  have aP : AnalyticAt ℂ P K₀ := ((aS K₀).mul (aT K₀)).div_const (c:=p K₀)
  have hslit : P K₀∈Complex.slitPlane:= by simp [hP₀]
  have hhalf : DifferentiableOn ℂ (fun z : ℂ => z^(1/2:ℂ)) Complex.slitPlane := by
    intro z hz
    exact (Complex.hasStrictDerivAt_cpow_const hz).hasDerivAt.differentiableAt.differentiableWithinAt
  have aU : AnalyticAt ℂ U K₀ := analyticAt_const.mul ((hhalf.analyticAt
    (Complex.isOpen_slitPlane.mem_nhds hslit)).comp aP)
  have hD : IsOpen (phaseDomain phase):=by cases phase <;> [exact DomainTopology.high_open;exact DomainTopology.low_open]
  have hSn:= (aS K₀).continuousAt.eventually_ne hS
  have hTn:= (aT K₀).continuousAt.eventually_ne hT
  have hDom : ∀ᶠ L in 𝓝 K₀, L∈phaseDomain phase := hD.mem_nhds hK
  obtain ⟨r,hr,R⟩:=Metric.mem_nhds_iff.mp (hDom.and (hSn.and (hTn.and aU.eventually_analyticAt)))
  have sqU (L : Coupling) : U L^2=p L := by
    have hhalf_sq : ((P L)^(1/2:ℂ))^2=P L := by
      rw [one_div]
      exact Complex.cpow_nat_inv_pow (P L) (n:=2) (by decide)
    change (u₀*(P L)^(1/2:ℂ))^2=p L
    rw [mul_pow,hsq,hhalf_sq]
    dsimp [P]
    field_simp [hp₀]
  refine ⟨ball K₀ r,isOpen_ball,mem_ball_self hr,fun L hL=>(R hL).1,U,hU₀,
    fun L hL=>(R hL).2.2.2,fun L hL=>(R hL).2.2.2.div (aS L) (R hL).2.1,?_⟩
  intro L hL
  obtain ⟨hd,hsl,htl,_⟩:=R hL
  have hp : p L≠0:=mul_ne_zero hsl htl
  have hn : U L ≠ 0:=fun h=>hp (by rw [←sqU,h];norm_num)
  exact ⟨hn,sqU L,compatible_angular_normalizations phase hd hsl htl (sqU L)⟩

end
end LinIsing.UISDC.RealLattice
