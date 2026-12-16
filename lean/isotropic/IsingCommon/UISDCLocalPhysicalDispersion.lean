import IsingCommon.UISDCLocalArcoshBranch

/-! Center derivatives of the actual B-dependent anisotropic dispersion,
including the zero multiplying B' at tau_n and the entire physical Hessian. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex
open scoped Topology

def edgeSpectral (φ : ℝ) (B : ℂ→ℂ) (t δ : ℂ) : ℂ :=
  (Real.cos φ:ℂ)+B t*(t-1+Complex.cos δ)
def edgeDispersion (φ : ℝ) (B : ℂ→ℂ) (t δ : ℂ) : ℂ := arcoshLift (edgeSpectral φ B t δ)

theorem complete_particle_spectral (φ : ℝ) (B : ℂ→ℂ) (t : ℂ) (δ : ℝ) :
    ((Real.cos φ:ℂ)+B t*t)+B t*(Angular.kernelSign true-(Real.cos (Real.pi+δ):ℂ))=edgeSpectral φ B t δ := by
  rw [add_comm Real.pi δ,Real.cos_add_pi]
  simp only [Angular.kernelSign,ite_true,ofReal_neg,edgeSpectral,ofReal_cos]
  ring

theorem edge_dispersion_even (φ : ℝ) (B : ℂ→ℂ) (t δ : ℂ) :
    edgeDispersion φ B t (-δ)=edgeDispersion φ B t δ := by simp [edgeDispersion,edgeSpectral,Complex.cos_neg]

theorem positive_energy_inward (φ : ℝ) (B : ℂ→ℂ) {t : ℂ} (hin : 0<(B t*t).im) (hB : (B t).im<0) (δ : ℝ) :
    0<(edgeSpectral φ B t δ).im := by
  have he : edgeSpectral φ B t (δ:ℂ)=(Real.cos φ:ℂ)+B t*t+B t*((Real.cos δ-1:ℝ):ℂ) := by
    unfold edgeSpectral;push_cast;ring
  rw [he]
  have him : (B t*((Real.cos δ-1:ℝ):ℂ)).im=(B t).im*(Real.cos δ-1) := by simp only [Complex.mul_im,ofReal_im,ofReal_re,mul_zero,zero_add]
  rw [add_im,add_im,ofReal_im,zero_add,him]
  exact add_pos_of_pos_of_nonneg hin (mul_nonneg_of_nonpos_of_nonpos hB.le (sub_nonpos.mpr (Real.cos_le_one _)))

theorem spectral_center (φ : ℝ) (B : ℂ→ℂ) (n : ℕ) :
    edgeSpectral φ B (tau n:ℂ) ((Real.pi/(n:ℝ):ℝ):ℂ)=(Real.cos φ:ℂ) := by
  have h : ((tau n:ℂ)-1+Complex.cos ((Real.pi/(n:ℝ):ℝ):ℂ))=0 := by
    unfold tau;push_cast;ring
  rw [edgeSpectral,h,mul_zero,add_zero]

theorem chart_slice_differentiable {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ}
    (hη : η∈parameterSet F) {t : ℂ} (ht : t∈Metric.ball (0:ℂ) F.radius) : DifferentiableAt ℂ (fun z => F.chart z η) t := by
  obtain ⟨_,_,_,_,_,_,_,h,_⟩ := hF
  have hop : IsOpen ((Metric.ball (0:ℂ) F.radius) ×ˢ parameterSet F) := Metric.isOpen_ball.prod (parameterSet_isOpen F)
  have h₁ := h.differentiableAt (hop.mem_nhds (show (t,η)∈_ from ⟨ht,hη⟩))
  exact h₁.comp t (hasFDerivAt_prodMk_left (𝕜:=ℂ) t η).differentiableAt

theorem physical_center_jets {s : ℕ} {F : Family s} (hF : Admissible F) :
    ∀ᶠ n : ℕ in atTop,∀ η∈parameterSet F,
      let B := fun z : ℂ => F.chart z η
      let q : ℂ := ((Real.pi/(n:ℝ):ℝ):ℂ)
      let t : ℂ := tau n
      let g := edgeDispersion (phase F) B
      g t q=(phase F:ℂ)*I ∧ HasDerivAt (fun z => g z q) (-I*B t/(Real.sin (phase F):ℂ)) t ∧
      HasDerivAt (fun z => g t z) (I*B t*Complex.sin q/(Real.sin (phase F):ℂ)) q ∧
      HasDerivAt (deriv (fun z => g t z)) (I*B t*modelH F η n/(Real.sin (phase F):ℂ)) q := by
  have hφ := admissible_phase_bounds hF
  have hr := hF.2.2.2.2.2.1
  have hτ := IsingBulk.Anisotropic.NegativeDominance.tau_complex_tendsto_zero.eventually (Metric.ball_mem_nhds (0:ℂ) hr)
  filter_upwards [hτ] with n htn
  intro η hη
  let B := fun z : ℂ => F.chart z η
  let q : ℂ := ((Real.pi/(n:ℝ):ℝ):ℂ)
  let t : ℂ := tau n
  let φ := phase F
  let S : ℂ := Real.sin φ
  let b : ℂ := Real.cos φ
  let V := fun u : ℂ => edgeSpectral φ B t u
  let W := fun z : ℂ => edgeSpectral φ B z q
  have hV0 : V q=b := spectral_center φ B n
  have hW0 : W t=b := hV0
  have hA := arcoshLift_analytic_at_angle hφ.1 hφ.2
  have hD := arcoshLift_derivatives hφ.1 hφ.2
  have hS : S≠0 := ofReal_ne_zero.mpr (admissible_sine_pos hF).ne'
  have hB := chart_slice_differentiable hF hη htn
  have hc : t-1+cos q=0 := by dsimp [t,q,tau];push_cast;ring
  have hW : HasDerivAt W (B t) t := by
    have h := (hB.hasDerivAt.mul (((hasDerivAt_id t).sub_const 1).add_const (cos q))).const_add b
    apply h.congr_deriv
    change deriv B t*(t-1+cos q)+B t*1=B t
    rw [hc,mul_zero,zero_add,mul_one]
  have hV (z : ℂ) : HasDerivAt V (-(B t)*sin z) z := by
    have h := ((((Complex.hasDerivAt_cos z).const_add (t-1)).const_mul (B t)).const_add b)
    exact h.congr_deriv (by ring)
  have hV' : HasDerivAt (fun z : ℂ => -(B t)*sin z) (-(B t)*cos q) q := (Complex.hasDerivAt_sin q).const_mul _
  have hdW := hD.1.comp_of_eq t hW hW0.symm
  have hdV := hD.1.comp_of_eq q (hV q) hV0.symm
  have hDV := hD.2.comp_of_eq q (hV q) hV0.symm
  have he : deriv (fun z => arcoshLift (V z)) =ᶠ[𝓝 q] (fun z => deriv arcoshLift (V z)*(-(B t)*sin z)) := by
    have ha : AnalyticAt ℂ arcoshLift (V q) := hV0.symm ▸ hA
    filter_upwards [(hV q).continuousAt.tendsto.eventually ha.eventually_analyticAt] with z hz
    exact (hz.differentiableAt.hasDerivAt.comp z (hV z)).deriv
  have hd₂ := ((hDV.mul hV').congr_of_eventuallyEq he)
  have hcval : edgeDispersion φ B t q=(φ:ℂ)*I := by
    change arcoshLift (V q)=_;rw [hV0];exact arcoshLift_at_angle hφ.1 hφ.2
  refine ⟨hcval,hdW.congr_deriv (by ring),hdV.congr_deriv (by ring),?_⟩
  apply hd₂.congr_deriv
  simp only [Function.comp_apply]
  rw [hV0,hD.1.deriv]
  have hH : modelH F η n=cos q-B t*b/S^2*(sin q)^2 := by unfold modelH;dsimp only [q,B,t,b,S,φ];push_cast;rfl
  rw [hH]
  change (-I*b/S^3)*(-(B t)*sin q)*(-(B t)*sin q)+(-I/S)*(-(B t)*cos q)=I*B t*(cos q-B t*b/S^2*(sin q)^2)/S
  field_simp [hS]
  ring

end
end LinIsing.UISDC.Negative
