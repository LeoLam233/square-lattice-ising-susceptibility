import IsingCommon.ISOPhysicalSum
import IsingCommon.ISOSeparantReflection
import IsingCommon.ISOExteriorContinuation

/-! Original theorem 77–84. The real statistical identifications use
exactly the manuscript's two published real-axis inputs. The complex
boundary and differential-transcendence conclusions are unconditional. -/
namespace LinIsing.ISO
noncomputable section
open Filter Set Complex Metric
open scoped Topology

theorem physical_main : PhysicalMainContract :=
  ⟨physical_reduced_identification,physical_field_identification,physical_domains,
    physical_reduced_boundary,physical_field_boundary,physical_reduced_dt,physical_field_dt⟩

/-- Ordinary continuation of the real inverse-temperature germ to w.
Every path is allowed, including different endpoint germs obtained
by winding in the exterior. -/
def continuedRealBetaAt (J : ℝ) (w : ℂ) (β : ℂ → ℂ) : Prop :=
  ∃ x : ℝ,1<x ∧ ∃ (γ : Set.Icc (0:ℝ) 1 → ℂ) (G : Set.Icc (0:ℝ) 1 → ℂ → ℂ),
    Continuous γ ∧ (∀ t,γ t∈complexDomain .low) ∧ continuousGermContinuation γ G ∧
    γ ⟨0,by norm_num⟩=(x:ℂ) ∧ γ ⟨1,by norm_num⟩=w ∧
    G ⟨0,by norm_num⟩=ᶠ[𝓝 (x:ℂ)] highBeta J ∧ G ⟨1,by norm_num⟩=ᶠ[𝓝 w] β

theorem boundary_for_real_continued_beta {J : ℝ} (hJ : 0<J) {z : ℂ} (hz : ‖z‖=1) {r : ℝ} (hr : 0<r)
    {β : ℂ → ℂ} (hc : ∀ w∈Metric.ball z r∩complexDomain .low,continuedRealBetaAt J w β) :
    ¬extendsThrough (complexDomain .low) (fun s => β s*reduced .low s) z := by
  let U := Metric.ball z r∩complexDomain .low
  have hboth (w : ℂ) (hw : w∈U) : AnalyticAt ℂ β w ∧ Complex.exp (2*(J:ℂ)*β w)=lowExponential w := by
    obtain ⟨x,hx,γ,G,hγ,hd,hG,hstart,hend,h₀,h₁⟩ := hc w hw
    let t₀ : Set.Icc (0:ℝ) 1 := ⟨0,by norm_num⟩
    let t₁ : Set.Icc (0:ℝ) 1 := ⟨1,by norm_num⟩
    have h₀' : G t₀=ᶠ[𝓝 (γ t₀)] highBeta J := by rw [show γ t₀=(x:ℂ) from hstart]; exact h₀
    have hi := exterior_beta_sheet_of_continuation hγ hd hG hJ hx t₀ hstart h₀' t₁
    rw [show γ t₁=w from hend] at hi
    obtain ⟨V,b,_,hv,ha,hb⟩ := hG t₁
    have he := hb.self_of_nhds
    rw [show γ t₁=w from hend] at he hv
    exact ⟨(ha w hv).congr (he.trans h₁),by rw [←h₁.self_of_nhds]; exact hi.self_of_nhds⟩
  exact (physical_field_boundary J hJ).2 z hz r hr β ⟨fun w hw => (hboth w hw).1,fun w hw => (hboth w hw).2⟩

end
end LinIsing.ISO
