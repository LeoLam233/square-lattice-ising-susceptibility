import IsingCommon.ISOInteriorPhase
import IsingCommon.ISOExteriorPhase

/-! Select the original upper physical continuation throughout the
deformation. Inside the oscillatory interval it may go through the
real spectral axis; at endpoints and exterior points the disk root
persists. The selections coincide on all relevant open overlaps. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric
open scoped Topology

def sheetRoot (W : ℂ) : ℂ := if 0<W.im ∨ 1≤W.re then diskRoot W else upperRoot W

def sheetPhase (W : ℂ) : ℂ := I*log (sheetRoot W)
def sheetDamping (W : ℂ) : ℝ := -(sheetPhase W).im

def continuedGraphDamping (t : PhaseParameters) : ℝ :=
  phaseSlope t.1.1 t.1.2.1*t.2.1*(contourProfile t.1.1 t.1.2.2-t.1.2.1)+sheetDamping (graphSpectral t)

theorem diskRoot_solves_all (W : ℂ) : solvesDispersion W (diskRoot W) := by
  unfold diskRoot; split
  · exact quadraticRoot_solves W
  · exact dispersion_inverse (quadraticRoot_solves W)

theorem sheetRoot_solves (W : ℂ) : solvesDispersion W (sheetRoot W) := by
  unfold sheetRoot; split
  · exact diskRoot_solves_all W
  · exact upperRoot_solves W

theorem sheetDamping_eq_log (W : ℂ) : sheetDamping W= -Real.log ‖sheetRoot W‖ := by
  simp [sheetDamping,sheetPhase,Complex.mul_im,log_re]

theorem sheetRoot_at_upper {W : ℂ} (h : 0<W.im) : sheetRoot W=diskRoot W := by simp [sheetRoot,h]

theorem sheetRoot_at_oscillator {ψ : ℝ} (h₀ : 0<ψ) (hπ : ψ<Real.pi) :
    sheetRoot =ᶠ[𝓝 (Real.cos ψ:ℂ)] upperRoot := by
  have hcos : Real.cos ψ<1 := by simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hπ.le h₀
  have hR : ∀ᶠ W in 𝓝 (Real.cos ψ:ℂ), W.re<1 := continuous_re.continuousAt.eventually_lt continuousAt_const hcos
  filter_upwards [hR,upperRoot_eq_diskRoot_near_angle h₀ hπ] with W hw hm
  unfold sheetRoot; split_ifs with h
  · rcases h with h|h
    · exact (hm h).symm
    · exact (not_le.mpr hw h).elim
  · rfl

theorem sheetRoot_at_exterior {W : ℂ} (h : 1<W.re) : sheetRoot =ᶠ[𝓝 W] diskRoot := by
  filter_upwards [continuousAt_const.eventually_lt continuous_re.continuousAt h] with z hz
  simp [sheetRoot,hz.le]

theorem sheetDamping_upper_closed {W : ℂ} (hy : 0≤W.im) (hx : -1<W.re) : sheetDamping W=physicalDamping W := by
  rw [sheetDamping_eq_log,damping_eq_log]
  by_cases h : 0<W.im ∨ 1≤W.re
  · simp [sheetRoot,h]
  have hi := le_antisymm (le_of_not_gt (fun hh => h (Or.inl hh))) hy
  have h1 : W.re<1 := lt_of_not_ge (fun hh => h (Or.inr hh))
  let ψ := Real.arccos W.re
  have hp : 0<ψ := Real.arccos_pos.mpr h1
  have hπ : ψ<Real.pi := Real.arccos_lt_pi.mpr hx
  have hW : W=(Real.cos ψ:ℂ) := by apply Complex.ext <;> simp [ψ,Real.cos_arccos hx.le h1.le,hi]
  have hu : ‖upperRoot W‖=1 := by rw [hW,upperRoot_at_angle_exp hp hπ,norm_exp]; simp
  have hd : ‖diskRoot W‖=1 := by
    rcases dispersion_roots (upperRoot_solves W) (diskRoot_solves_all W) with he|he <;> simp [he,hu]
  simp [sheetRoot,h,hu,hd]

theorem continued_phase_interior {x r c : ℝ} (hx : 0<x) (h2 : x<2) (hc : |c|<endpointAngle x) (hr : |r|<endpointAngle x) :
    ∃ a>0, ∀ᶠ t : PhaseParameters in 𝓝 ((x,c,r),(0,0)), 0≤t.2.1 → 0≤t.2.2 →
      a*(t.2.2+t.2.1*(t.1.2.2-t.1.2.1)^2) ≤ continuedGraphDamping t := by
  let o : PhaseParameters := ((x,c,r),(0,0))
  obtain ⟨hp,hπ,_⟩ := interior_phase hx h2 hr
  have hW : graphSpectral o=(Real.cos (boundaryPhase x r):ℂ) := by
    simpa [graphSpectral,deformedSpectral,deformedAngle,o] using inside_spectral_boundary hx h2 hr
  have he := (graphSpectral_continuousAt o hx h2).tendsto.eventually (hW ▸ sheetRoot_at_oscillator hp hπ)
  obtain ⟨a,ha,hI⟩ := interior_phase_inequality hx h2 hc hr
  refine ⟨a,ha,?_⟩
  filter_upwards [hI,he] with t ht hu hv hy
  simpa [continuedGraphDamping,innerGraphDamping,sheetDamping,sheetPhase,insidePhase,hu,sub_eq_add_neg] using ht hv hy

theorem continued_phase_exterior {x r c : ℝ} (hx : 0<x) (h2 : x<2) (hc : |c|<endpointAngle x)
    (he : endpointAngle x < |r|) (hp : |r|≤Real.pi) :
    ∀ᶠ t : PhaseParameters in 𝓝 ((x,c,r),(0,0)), t.2.2+t.2.1*(t.1.2.2-t.1.2.1)^2 ≤ continuedGraphDamping t := by
  let o : PhaseParameters := ((x,c,r),(0,0))
  have hR : 1<(graphSpectral o).re := by simpa [graphSpectral,deformedSpectral,deformedAngle,o,←Complex.ofReal_cos] using exterior_spectral_gt_one hx h2 he hp
  have hh := (graphSpectral_continuousAt o hx h2).tendsto.eventually (sheetRoot_at_exterior hR)
  filter_upwards [exterior_phase_inequality hx h2 hc he hp,hh] with t ht hu
  simpa [continuedGraphDamping,phaseGraphDamping,sheetDamping,sheetPhase,physicalDamping,physicalPhase,hu] using ht.le

theorem continued_phase_endpoint {x c : ℝ} (hx : 0<x) (h2 : x<2) (hc : |c|<endpointAngle x) (e : Sign) :
    let r := if e=.plus then endpointAngle x else -endpointAngle x
    ∀ᶠ t : PhaseParameters in 𝓝 ((x,c,r),(0,0)), 0≤t.2.1 → 0≤t.2.2 →
      t.2.2+t.2.1*(t.1.2.2-t.1.2.1)^2 ≤ continuedGraphDamping t := by
  let r := if e=.plus then endpointAngle x else -endpointAngle x
  let o : PhaseParameters := ((x,c,r),(0,0))
  let P := fun t : PhaseParameters => Real.sin t.1.2.2*(contourProfile t.1.1 t.1.2.2-t.1.2.1)
  have hP : 0<P o := endpoint_profile_product hx h2 hc e
  have hF : ContinuousAt (fun t : PhaseParameters => contourProfile t.1.1 t.1.2.2) o :=
    (contourProfile_joint_continuousAt hx h2).comp_of_eq (g:=fun u : ℝ × ℝ => contourProfile u.1 u.2)
      (f:=fun t : PhaseParameters => (t.1.1,t.1.2.2)) (by fun_prop) rfl
  have hpc : ContinuousAt P o := by unfold P; fun_prop (disch := assumption)
  have hcosb : Real.cos (endpointAngle x)=x-1 := Real.cos_arccos (by linarith) (by linarith)
  have hcos : Real.cos r=x-1 := by cases e <;> simpa [r] using hcosb
  have hWo : graphSpectral o=1 := by dsimp [graphSpectral,deformedSpectral,deformedAngle,o]; simp [←Complex.ofReal_cos,hcos]
  have hR : ∀ᶠ t in 𝓝 o, -1<(graphSpectral t).re :=
    continuousAt_const.eventually_lt (continuous_re.continuousAt.comp' (graphSpectral_continuousAt o hx h2)) (by simp [hWo])
  filter_upwards [endpoint_phase_inequality hx h2 hc e,hR,continuousAt_const.eventually_lt hpc hP] with t ht hR hp hv hy
  have hi := endpoint_im_lower (y:=t.2.2) hv hp (le_refl (P t))
  have hnon : 0≤(graphSpectral t).im := (add_nonneg hy (mul_nonneg hp.le hv)).trans hi
  simpa [continuedGraphDamping,phaseGraphDamping,sheetDamping_upper_closed hnon hR] using ht hv hy

theorem phase_graph_pointwise {x c r : ℝ} (hx : 0<x) (h2 : x<2) (hc : |c|<endpointAngle x) (hp : |r|≤Real.pi) :
    ∃ a>0, ∀ᶠ t : PhaseParameters in 𝓝 ((x,c,r),(0,0)), 0≤t.2.1 → 0≤t.2.2 →
      a*(t.2.2+t.2.1*(t.1.2.2-t.1.2.1)^2) ≤ continuedGraphDamping t := by
  rcases lt_trichotomy |r| (endpointAngle x) with hi|he|ho
  · exact continued_phase_interior hx h2 hc hi
  · refine ⟨1,zero_lt_one,?_⟩
    rcases le_or_gt 0 r with h|h
    · rw [abs_of_nonneg h] at he; subst r
      simpa using continued_phase_endpoint hx h2 hc .plus
    · rw [abs_of_neg h] at he
      have hr : r= -endpointAngle x := by linarith
      subst r; simpa using continued_phase_endpoint hx h2 hc .minus
  · refine ⟨1,zero_lt_one,?_⟩
    filter_upwards [continued_phase_exterior hx h2 hc ho hp] with t ht _ _
    simpa using ht

end
end LinIsing.ISO
