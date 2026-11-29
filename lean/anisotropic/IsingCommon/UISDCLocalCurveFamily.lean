import IsingCommon.UISDCLocalPhysicalTransport

/-! UISDC 2129–2145 and 2665–2678. Build the actual admissible negative
family from a transverse curve by inverting its edge coordinate. -/
namespace LinIsing.UISDC.Negative.Transport
noncomputable section
open Set Filter Complex Metric
open scoped Topology

def curveFamily (p r : ℕ) (sheet : ℤ) (R : ℝ) (A : ℂ→ℂ) : Family 0 where
  denominator:=p
  numerator:=r
  center:=fun i=>Fin.elim0 i
  polyradius:=fun i=>Fin.elim0 i
  radius:=R
  chart:=fun t _=>A t
  logSheet:=sheet

theorem curve_family_mem (p r : ℕ) (sheet : ℤ) (R : ℝ) (A : ℂ→ℂ) (u : Fin 0→ℂ) :
    u∈parameterSet (curveFamily p r sheet R A) := fun i _=>Fin.elim0 i

theorem curve_family_admissible {p r : ℕ} (hp : 3≤p) (ho : Odd p) (hr : 0<r)
    (hr' : 2*r<p) (hc : r.Coprime p) {A : ℂ→ℂ} (ha : AnalyticAt ℂ A 0)
    (hi : (A 0).im<0) (sheet : ℤ) : ∃ R>0,Admissible (curveFamily p r sheet R A) := by
  have hbounded : ∀ᶠ t in 𝓝 (0:ℂ),‖A t‖<‖A 0‖+1 :=
    ha.continuousAt.norm.eventually (Iio_mem_nhds (by linarith : ‖A 0‖<‖A 0‖+1))
  obtain ⟨R,hR,hball⟩ := Metric.mem_nhds_iff.mp (ha.eventually_analyticAt.and hbounded)
  refine ⟨R,hR,hp,ho,hr,hr',hc,hR,(fun i=>Fin.elim0 i),?_,?_,?_⟩
  · intro z hz
    exact ((hball hz.1).1.differentiableAt.comp z differentiableAt_fst).differentiableWithinAt
  · exact ⟨‖A 0‖+1,fun t ht _ _=>(hball ht).2.le⟩
  · exact ⟨-(A 0).im,neg_pos.mpr hi,fun _ _=>by simp [curveFamily]⟩

theorem graph_of_physical_coordinate {z₀ b : ℂ} {B C : ℂ→ℂ}
    (hB : AnalyticAt ℂ B z₀) (hC : AnalyticAt ℂ C z₀) (hi : (B z₀).im<0)
    (hb : C z₀+B z₀=b) (hd : deriv (fun z=>C z+B z) z₀≠0) :
    let ψ := fun z=>(C z+B z-b)/B z
    ∃ A : ℂ→ℂ,AnalyticAt ℂ A 0 ∧ A 0=B z₀ ∧ (∀ᶠ z in 𝓝 z₀,B z=A (ψ z)) := by
  let ψ := fun z=>(C z+B z-b)/B z
  have hne : B z₀≠0 := fun h=>by rw [h,Complex.zero_im] at hi;exact hi.false
  obtain ⟨hψ,hzero,hD⟩ := nonramified_coordinate hB hC hne hb
  have hD' : deriv ψ z₀≠0 := hD.symm ▸ div_ne_zero hd hne
  let H := hψ.hasStrictDerivAt
  let φ := H.localInverse _ _ _ hD'
  have hφ : AnalyticAt ℂ φ 0 := hzero ▸ hψ.analyticAt_localInverse hD'
  have hleft : ∀ᶠ z in 𝓝 z₀,φ (ψ z)=z := H.eventually_left_inverse hD'
  have hψ₀ : ψ z₀=0 := hzero
  have hz : φ 0=z₀ := by simpa only [hψ₀] using hleft.self_of_nhds
  refine ⟨fun t=>B (φ t),hB.comp_of_eq hφ hz,congrArg B hz,?_⟩
  exact hleft.mono fun z h=>congrArg B h.symm

theorem curve_produces_family {p r : ℕ} (hp : 3≤p) (ho : Odd p) (hr : 0<r)
    (hr' : 2*r<p) (hc : r.Coprime p) (sheet : ℤ) {z₀ : ℂ} {B C : ℂ→ℂ}
    (hB : AnalyticAt ℂ B z₀) (hC : AnalyticAt ℂ C z₀) (hi : (B z₀).im<0)
    (hs : C z₀+B z₀=(Real.cos (2*Real.pi*r/p):ℂ)) (hd : deriv (fun z=>C z+B z) z₀≠0) :
    ∃ F : Family 0,Admissible F ∧ F.denominator=p ∧ F.numerator=r ∧ F.logSheet=sheet ∧
      (∀ u : Fin 0→ℂ,u∈parameterSet F) ∧ ∀ u : Fin 0→ℂ,F.chart 0 u=B z₀ ∧
      ∀ᶠ z in 𝓝 z₀, B z=F.chart ((C z+B z-(Real.cos (phase F):ℂ))/B z) u := by
  obtain ⟨A,ha,hA,hg⟩ := graph_of_physical_coordinate hB hC hi hs hd
  obtain ⟨R,_,hf⟩ := curve_family_admissible hp ho hr hr' hc ha (hA.symm ▸ hi) sheet
  exact ⟨curveFamily p r sheet R A,hf,rfl,rfl,rfl,curve_family_mem _ _ _ _ _,fun _=>⟨hA,hg⟩⟩

end
end LinIsing.UISDC.Negative.Transport
