import IsingCommon.ExactPhase

/-! Axis models are closed under finite sums, including the case
of no collision. Only functions on the actual physical ray occur here. -/
namespace LinIsing.ISO.Sharp
noncomputable section
open Complex Filter Set MeasureTheory Metric Asymptotics
open BoundaryJets.Appendix BoundaryJets.RadialContinuation
open IsingBulk.AnisoF002.NegativeHT.Angular
open LinIsing.UISDC.Radial.Chart
open scoped BigOperators Topology Real
variable {n m : ℕ} {x q : ℝ} {σ : Sign}
set_option maxHeartbeats 1000000


def AxisModel (n : ℕ) (f : ℂ → ℂ) (C : ℂ) : Prop :=
  ∃ P B : ℂ → ℂ, AnalyticAt ℂ P 0 ∧ AnalyticAt ℂ B 0 ∧ B 0=C ∧
    ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), f (I*t) = P (I*t) + B (I*t) * shapeFn n (I*t)

variable {f g : ℂ → ℂ} {C C' : ℂ}

theorem AxisModel.analytic (n : ℕ) (hf : AnalyticAt ℂ f 0) : AxisModel n f 0 :=
  ⟨f,fun _=>0,hf,analyticAt_const,rfl,by simp⟩

theorem AxisModel.add (hf : AxisModel n f C) (hg : AxisModel n g C') :
    AxisModel n (fun z=>f z+g z) (C+C') := by
  obtain ⟨p,b,hp,hb,he,h⟩ := hf
  obtain ⟨r,c,hr,hc,hf,h'⟩ := hg
  refine ⟨fun z=>p z+r z,fun z=>b z+c z,hp.add hr,hb.add hc,by simp [he,hf],?_⟩
  filter_upwards [h,h'] with t ht ht'
  rw [ht,ht']
  ring

theorem AxisModel.finSum {ι : Type*} {F : ι → ℂ → ℂ} {c : ι → ℂ} (s : Finset ι)
    (h : ∀ i∈s,AxisModel n (F i) (c i)) :
    AxisModel n (fun z=>∑ i∈s,F i z) (∑ i∈s,c i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using AxisModel.analytic n (analyticAt_const (v:=(0:ℂ)) (E:=ℂ))
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self _ _)).add
        (ih (fun i hi=>h i (Finset.mem_insert_of_mem hi)))

theorem chart_model (hm : 0<m) (hx : 0<x) (hx' : x<2) (hc : isCollision σ x (m+1) q) :
    ∀ᶠ R in 𝓝[>] (0:ℝ),AxisModel (m+1) (localChartIntegral m σ x q 1 R)
      (jetUnit (m+1) * (weight (m+1) x q:ℂ)) := by
  filter_upwards [vertical_decomposition hm hx hx' hc] with R hR
  obtain ⟨p,b,hp,hb,he,h⟩ := hR
  let a := scale (m+1) x q
  have ha : 0<a := scale_pos (Nat.succ_pos m) hx hx' hc
  let zt := fun z : ℂ => -I*z
  have ht : AnalyticAt ℂ zt 0 := analyticAt_const.mul analyticAt_id
  have ht0 : zt 0=0 := by simp [zt]
  have hB := hb.comp_of_eq ht ht0
  refine ⟨fun z=>p (zt z)+b (zt z)*axisRegular (m+1) a z,fun z=>b (zt z)*axisUnit (m+1) a,
    (hp.comp_of_eq ht ht0).add (hB.mul (regular_analytic _ _)),hB.mul analyticAt_const,?_,?_⟩
  · dsimp only; rw [ht0,he];exact phase_center hm hx hx' hc
  filter_upwards [h,self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht' htpos
  have ze : zt (I*t)=t := by rw [show zt (I*t)=-I*(I*t) by rfl,←mul_assoc,neg_mul,I_mul_I,neg_neg,one_mul]
  rw [ze,ht',physical_model hm ha htpos,add_assoc]

end
end LinIsing.ISO.Sharp

