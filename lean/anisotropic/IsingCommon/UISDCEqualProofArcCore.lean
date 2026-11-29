import IsingCommon.UISDCEqualProofParity
import IsingCommon.ISORegularEnergyTrace
import Mathlib.Order.Interval.Set.Infinite

/-! UISDC 1574–1580, 1629–1657 and 2690–2729. In each interior
positive energy interval avoid the finitely many genuine endpoint and
pair-sum values of the head. On a single open upper half-disk the true
full parity sum has jets continuous up to its straight boundary. -/
namespace LinIsing.UISDC.Radial.Chart
noncomputable section
open Set Filter Complex Metric Asymptotics ISO EqualRatio
open IsingManuscript.UISDC
open scoped Topology BigOperators
set_option maxHeartbeats 800000

theorem avoid_head_events {a b : ℝ} (hab : a<b) (K : ℕ) (neg : Bool) :
    ∃ x∈Ioo a b,∀ n≤K,x∉signedExceptions neg n := by
  classical
  let S:=(Finset.range (K+1)).biUnion (signedExceptions neg)
  obtain ⟨x,hx,hS⟩:=(Set.Ioo_infinite hab).exists_notMem_finset S
  exact ⟨x,hx,fun n hn h => hS (Finset.mem_biUnion.mpr ⟨n,Finset.mem_range.mpr (by omega),h⟩)⟩

theorem physical_finite_head_disk (high neg : Bool) {x : ℝ} (hx : 0<x) (hx' : x<2) (K : ℕ)
    (he : ∀ n≤K,x∉signedExceptions neg n) :
    ∃ G : ℂ→ℂ,∃ R>0,AnalyticOnNhd ℂ G (ball (x:ℂ) R) ∧
      EqOn G (finiteParticleHead (physicalPhase high) (momentumCharacter neg) K) (ball (x:ℂ) R∩openUpper) := by
  let p:=physicalPhase high
  let S:=headIndices p K
  have hh (i : ℕ) : ∃ f : ℂ→ℂ,i∈S →
      AnalyticAt ℂ f (x:ℂ) ∧ f=ᶠ[𝓝[openUpper] (x:ℂ)] particleCoefficient (momentumCharacter neg) (particleNumber p i) := by
    by_cases hi : i∈S
    · obtain ⟨g,R,hR,hg,hE⟩:=signed_regular_coefficient neg hx hx' (he _ (Finset.mem_filter.mp hi).2)
      refine ⟨g,fun _ => ⟨hg _ (mem_ball_self hR),?_⟩⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (x:ℂ) hR),self_mem_nhdsWithin (s:=openUpper)] with z hz hu
      exact (hE ⟨hz,hu⟩).trans (signed_common_coefficient (Or.inl (show 0<z.im from hu).ne') _ neg)
    · exact ⟨0,fun h => (hi h).elim⟩
  choose g hg using hh
  let G:=fun z : ℂ => ∑ i∈S,g i z
  have hG : AnalyticAt ℂ G (x:ℂ):=Finset.analyticAt_fun_sum _ (fun i hi => (hg i hi).1)
  have hEq : G=ᶠ[𝓝[openUpper] (x:ℂ)] finiteParticleHead p (momentumCharacter neg) K := by
    filter_upwards [(Filter.eventually_all_finset S).mpr (fun i hi => (hg i hi).2)] with z hz
    rw [finite_head_formula]
    exact Finset.sum_congr rfl hz
  obtain ⟨u,hu,hA⟩:=Metric.mem_nhds_iff.mp hG.eventually_analyticAt
  obtain ⟨v,hv,hB⟩:=Metric.mem_nhdsWithin_iff.mp hEq
  refine ⟨G,min u v,lt_min hu hv,fun z hz => hA (ball_subset_ball (min_le_left _ _) hz),?_⟩
  exact fun z hz => hB ⟨ball_subset_ball (min_le_right _ _) hz.1,hz.2⟩

theorem disk_in_closed_energy_strip {a b x Y : ℝ} (ha : a<x) (hb : x<b) (hY : 0<Y) :
    ∃ ρ>0,ball (x:ℂ) ρ∩{z | 0≤z.im}⊆Collar.strip a b Y := by
  have hlo : ∀ᶠ z : ℂ in 𝓝 (x:ℂ),a<z.re := continuous_re.continuousAt (Ioi_mem_nhds ha)
  have hhi : ∀ᶠ z : ℂ in 𝓝 (x:ℂ),z.re<b := continuous_re.continuousAt (Iio_mem_nhds hb)
  have him : ∀ᶠ z : ℂ in 𝓝 (x:ℂ),z.im<Y := continuous_im.continuousAt (Iio_mem_nhds hY)
  have hN:=hlo.and (hhi.and him)
  obtain ⟨ρ,hρ,H⟩:=Metric.eventually_nhds_iff.mp hN
  refine ⟨ρ,hρ,?_⟩
  rintro z ⟨hz,hi⟩
  obtain ⟨h₁,h₂,h₃⟩:=H hz
  exact ⟨⟨h₁.le,h₂.le⟩,hi,h₃.le⟩

theorem manuscript_regular_energy_disk (high neg : Bool) (r : ℕ) {a b : ℝ}
    (ha : 0<a) (hab : a<b) (hb : b<2) :
    ∃ x∈Ioo a b,∃ ρ>0,∀ j≤r,∃ g : ℂ→ℂ,
      ContinuousOn g (ball (x:ℂ) ρ∩{z | 0≤z.im}) ∧
      EqOn g (iteratedDeriv j (fullEnergy (physicalPhase high) (momentumCharacter neg))) (ball (x:ℂ) ρ∩openUpper) := by
  let K:=if high then 2*r+5 else 2*r+4
  have hK : 2≤K:=by cases high <;> simp [K]
  have hp : K%2=1 ↔ high=true := by cases high <;> simp [K]
  have hKR : r≤highestTailDerivative (K+2) := by
    apply (highestTailDerivative_spec (n:=K+2) (by omega)).mp
    have he : (K+2)^2=K^2+4*K+4:=by ring
    have hr : 2*r≤K:=by cases high <;> simp [K]
    omega
  obtain ⟨x,hx,havoid⟩:=avoid_head_events hab K neg
  obtain ⟨G,R,hR,hG,hGE⟩:=physical_finite_head_disk high neg (ha.trans hx.1) (hx.2.trans hb) K havoid
  obtain ⟨Y,hY,_,_,H⟩:=manuscript_isotropic_budget a b hab.le (Or.inl ⟨ha,hb⟩) (K+2) (by omega)
  obtain ⟨_,_,hS⟩:=H neg
  obtain ⟨S,hS,_⟩:=hS (some high)
  obtain ⟨ρ,hρ,hstrip⟩:=disk_in_closed_energy_strip hx.1 hx.2 hY
  refine ⟨x,hx,min R ρ,lt_min hR hρ,?_⟩
  intro j hj
  obtain ⟨T,hT,_⟩:=hS j (hj.trans hKR)
  let p:=physicalPhase high
  let σ:=momentumCharacter neg
  let U:=ball (x:ℂ) R∩openUpper
  have hU : IsOpen U:=isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  have hinc : ball (x:ℂ) (min R ρ)∩{z | 0≤z.im}⊆Collar.strip a b Y:=fun _ hz =>
    hstrip ⟨ball_subset_ball (min_le_right _ _) hz.1,hz.2⟩
  have hg (i : ℕ) {z : ℂ} (hz : z∈ball (x:ℂ) R) : AnalyticAt ℂ (iteratedDeriv i G) z := by
    induction i with
    | zero => simpa only [iteratedDeriv_zero] using hG z hz
    | succ i ih => rw [iteratedDeriv_succ];exact ih.deriv
  have hGC : ContinuousOn (iteratedDeriv j G) (ball (x:ℂ) (min R ρ)∩{z | 0≤z.im}) :=
    fun z hz => (hg j (ball_subset_ball (min_le_left _ _) hz.1)).continuousAt.continuousWithinAt
  refine ⟨fun z => iteratedDeriv j G z+S j z,hGC.add (T.mono hinc),?_⟩
  rintro z ⟨hz,hu⟩
  have hz' : z∈U:=⟨ball_subset_ball (min_le_left _ _) hz,hu⟩
  have hf : G=ᶠ[𝓝 z] finiteParticleHead p σ K:=Filter.eventually_of_mem (hU.mem_nhds hz') hGE
  have htail : Collar.tail (some high) (K+2) (fun n => Angular.signedIsotropicCoefficient n neg)=ᶠ[𝓝 z] tailEnergy p σ K :=
    Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_im).mem_nhds hu) (fun w hw =>
      parity_tail_exact high neg (by omega) hp (Or.inl (show 0<w.im from hw).ne'))
  rw [physical_jet_head_tail_split p σ K j (Or.inl (show 0<z.im from hu).ne')]
  exact congrArg₂ (·+·) (hf.iteratedDeriv_eq j)
    ((hT ⟨hinc ⟨hz,(show 0<z.im from hu).le⟩,hu⟩).trans (htail.iteratedDeriv_eq j))

end
end LinIsing.UISDC.Radial.Chart
