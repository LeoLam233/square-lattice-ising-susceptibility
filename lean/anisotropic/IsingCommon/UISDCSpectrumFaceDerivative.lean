import IsingCommon.UISDCSpectrumSampledInverse

open Filter
open scoped Topology

namespace LinIsing.UISDC.SpectralDisplacement

/-- Along a regular negative transfer face the t derivative of D is the
derivative of its normalized edge coordinate multiplied by S(t₀). -/
theorem negative_face_derivative {A S T : ℂ → ℂ} {t₀ b e : ℂ}
    (hs : AnalyticAt ℂ S t₀) (hs₀ : S t₀ ≠ 0)
    (hface : A t₀ / S t₀ + T t₀ / S t₀ = b)
    (hedge : HasStrictDerivAt (fun t => A t / S t + T t / S t) e t₀) (he : e ≠ 0) :
    A t₀ - S t₀ * b + T t₀ = 0 ∧
      deriv (fun t => A t - S t * b + T t) t₀ = S t₀ * e ∧
      deriv (fun t => A t - S t * b + T t) t₀ ≠ 0 := by
  have hloc : (fun t => S t * ((A t / S t + T t / S t) - b)) =ᶠ[𝓝 t₀]
      (fun t => A t - S t * b + T t) := by
    filter_upwards [hs.continuousAt.eventually_ne hs₀] with t ht
    field_simp [ht]
    ring
  have hzero := hloc.self_of_nhds
  have hd : HasStrictDerivAt (fun t => S t * ((A t / S t + T t / S t) - b)) (S t₀ * e) t₀ := by
    simpa only [Pi.mul_def, hface, sub_self, mul_zero, zero_add] using
      hs.hasStrictDerivAt.mul (hedge.sub_const b)
  have hder := (hd.congr_of_eventuallyEq hloc).hasDerivAt.deriv
  refine ⟨?_, hder, hder.symm ▸ mul_ne_zero hs₀ he⟩
  simpa [hface] using hzero.symm

end LinIsing.UISDC.SpectralDisplacement
