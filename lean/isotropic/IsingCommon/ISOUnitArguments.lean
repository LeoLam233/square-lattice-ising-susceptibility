import IsingCommon.ISOBoundaryRoots

/-! Exact principal arguments of all undeformed unit roots, including
the branch endpoint. These are the original bounds of 272–273. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex

theorem boundaryPhase_le_endpoint (x r : ℝ) : boundaryPhase x r≤endpointAngle x :=
  Real.arccos_le_arccos (by linarith [Real.cos_le_one r])

theorem physical_unit_root_arg {x r : ℝ} (hx : 0<x)
    (hu : ‖sheetRoot ((x:ℂ)-cos (r:ℂ))‖=1) :
    (sheetRoot ((x:ℂ)-cos (r:ℂ))).arg= -boundaryPhase x r ∧
    (sheetRoot ((x:ℂ)-cos (r:ℂ))).arg∈Icc (-(endpointAngle x)) 0 := by
  let w := x-Real.cos r
  have hw : (x:ℂ)-cos (r:ℂ)=(w:ℂ) := by simp [w]
  have hlo : -1<w := by dsimp [w]; linarith [Real.cos_le_one r]
  have harg : (sheetRoot (w:ℂ)).arg= -Real.arccos w := by
    rcases lt_trichotomy w 1 with h|h|h
    · let ψ := Real.arccos w
      have hp : 0<ψ := Real.arccos_pos.mpr h
      have hπ : ψ<Real.pi := Real.arccos_lt_pi.mpr hlo
      have hc : Real.cos ψ=w := Real.cos_arccos hlo.le h.le
      have hR : sheetRoot (w:ℂ)=upperRoot (Real.cos ψ:ℂ) := hc ▸ (sheetRoot_at_oscillator hp hπ).self_of_nhds
      have hh := congrArg Complex.re (insidePhase_boundary hp hπ)
      simp only [insidePhase,Complex.mul_re,I_re,I_im,zero_mul,one_mul,zero_sub,log_im,ofReal_re] at hh
      rw [hR]; change _= -ψ; linarith
    · rw [h]; simp [sheetRoot_one]
    · have hs : offSegment (w:ℂ) := Or.inr (by simpa [abs_of_pos (by linarith : 0<w)] using h)
      have he := (diskRoot_spec hs).2
      rw [hw,(sheetRoot_at_exterior (W:=(w:ℂ)) h).self_of_nhds] at hu
      exact (ne_of_lt he hu).elim
  rw [hw]
  change (sheetRoot (w:ℂ)).arg= -Real.arccos w ∧ _
  refine ⟨harg,?_⟩
  rw [harg]
  exact ⟨neg_le_neg (boundaryPhase_le_endpoint x r),neg_nonpos.mpr (Real.arccos_nonneg w)⟩

end
end LinIsing.ISO
