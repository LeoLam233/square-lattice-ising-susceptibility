import IsingCommon.UISDCGeometry
import IsingCommon.UISDCLocalIntegrals
import IsingCommon.ISOTransfer

/-! Sec. 3, the physical root on the entire complement of the unsquared
spectral set. No assumption on which coordinate vanishes is imposed. -/
noncomputable section
namespace LinIsing.UISDC
open Set

def angularNumerator (K : Coupling) (q : ℝ) : ℂ := A K - T K*(Real.cos q : ℂ)
def angularEnergy (K : Coupling) (q : ℝ) : ℂ := angularNumerator K q / S K
def unscaledEquation (K : Coupling) (q : ℝ) (u : ℂ) : Prop :=
  S K * u^2 - 2 * angularNumerator K q * u + S K = 0

/-- A real value of W in [-1,1] would supply the missing two real
coordinates (W,cos q) of the original closed parallelogram. -/
theorem angularEnergy_offSegment {K : Coupling} (hK : K ∉ spectrum) (hS : S K ≠ 0)
    (q : ℝ) : LinIsing.ISO.offSegment (angularEnergy K q) := by
  by_contra! bad
  change ¬ ((angularEnergy K q).im ≠ 0 ∨ 1 < |(angularEnergy K q).re|) at bad
  have him : (angularEnergy K q).im = 0 := by by_contra h; exact bad (Or.inl h)
  have hre : |(angularEnergy K q).re| ≤ 1 := le_of_not_gt (fun h => bad (Or.inr h))
  have hrepr : ((angularEnergy K q).re : ℂ) = angularEnergy K q :=
    Complex.ext (by simp) (by simpa using him.symm)
  apply hK
  refine ⟨(angularEnergy K q).re, abs_le.mp hre, Real.cos q,
    ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩, ?_⟩
  rw [hrepr, angularEnergy, mul_comm (S K), div_mul_cancel₀ _ hS, angularNumerator]
  ring

theorem numerator_ne_zero_on_axis {K : Coupling} (hK : K ∉ spectrum) (hS : S K = 0)
    (q : ℝ) : angularNumerator K q ≠ 0 := by
  intro h
  apply hK
  refine ⟨0, ⟨by norm_num,by norm_num⟩, Real.cos q,
    ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩, ?_⟩
  simpa [hS] using (sub_eq_zero.mp h : A K = T K * (Real.cos q : ℂ))

/-- This formula agrees with the actual root used by C in the complete
coefficient when S≠0, and gives the decaying root 0 exactly when S=0. -/
def physicalRoot (K : Coupling) (q : ℝ) : ℂ :=
  if S K = 0 then 0 else Angular.root (angularEnergy K q)

theorem offSpectrum_root_eq_diskRoot {K : Coupling} (hK : K ∉ spectrum)
    (hS : S K ≠ 0) (q : ℝ) :
    physicalRoot K q = LinIsing.ISO.diskRoot (angularEnergy K q) := by
  have h := LinIsing.ISO.diskRoot_spec (angularEnergy_offSegment hK hS q)
  simpa [physicalRoot, hS] using (Angular.root_of_decaying h.1 h.2)

theorem unscaled_iff {K : Coupling} (hS : S K ≠ 0) (q : ℝ) (u : ℂ) :
    unscaledEquation K q u ↔ Angular.rootEquation (angularEnergy K q) u := by
  unfold unscaledEquation Angular.rootEquation angularEnergy
  constructor <;> intro h
  · field_simp [hS]
    linear_combination h
  · field_simp [hS] at h
    linear_combination h

theorem physicalRoot_spec {K : Coupling} (hK : K ∉ spectrum) (q : ℝ) :
    unscaledEquation K q (physicalRoot K q) ∧ ‖physicalRoot K q‖ < 1 := by
  by_cases hS : S K = 0
  · simp [physicalRoot, unscaledEquation, hS]
  rw [offSpectrum_root_eq_diskRoot hK hS q, unscaled_iff hS]
  exact LinIsing.ISO.diskRoot_spec (angularEnergy_offSegment hK hS q)

theorem physicalRoot_unique {K : Coupling} (hK : K ∉ spectrum) (q : ℝ) {u : ℂ}
    (heq : unscaledEquation K q u) (hdecay : ‖u‖ < 1) : u = physicalRoot K q := by
  by_cases hS : S K = 0
  · have hn := numerator_ne_zero_on_axis hK hS q
    unfold unscaledEquation at heq
    simp [hS, hn] at heq
    simpa [physicalRoot, hS] using heq
  rw [offSpectrum_root_eq_diskRoot hK hS q]
  exact (LinIsing.ISO.diskRoot_unique (angularEnergy_offSegment hK hS q)
    ((unscaled_iff hS q u).mp heq) hdecay).symm

/-- Simplicity of the physical root, including at S=0: a double root
off-axis would obey u²=1, incompatible with strict decay. -/
theorem physicalRoot_simple {K : Coupling} (hK : K ∉ spectrum) (q : ℝ) :
    2 * S K * physicalRoot K q - 2 * angularNumerator K q ≠ 0 := by
  have ⟨he,hn⟩ := physicalRoot_spec hK q
  by_cases hs : S K = 0
  · simpa [hs] using (numerator_ne_zero_on_axis hK hs q)
  intro hz
  unfold unscaledEquation at he
  have hh : S K * (1 - physicalRoot K q ^ 2) = 0 := by
    linear_combination he - physicalRoot K q * hz
  have hold := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hs)
  have hnorm := congrArg norm hold
  rw [norm_one, norm_pow] at hnorm
  nlinarith [norm_nonneg (physicalRoot K q)]

end LinIsing.UISDC
