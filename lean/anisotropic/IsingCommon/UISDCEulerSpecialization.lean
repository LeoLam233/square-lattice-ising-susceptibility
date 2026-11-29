import IsingCommon.UISDCEulerCouplingIdentity
import IsingCommon.UISDCEulerJetAction

/-! Lines 2816–2834. An identity at any interior coupling would supply a
nonzero ordinary differential relation at the germ on the one originally
specified ray. No transverse genericity of that ray is imposed. -/

noncomputable section
namespace LinIsing.UISDC.Euler
open Targets MvPolynomial Set Filter
open scoped Topology

theorem physical_slice_velocity (ratio : ℝ) (t : ℂ) :
    HasDerivAt (slice ratio) ((1/2 : ℂ), (ratio:ℂ)/2) t := by
  simpa [slice] using! ((hasDerivAt_id t).div_const 2).prodMk
    (((hasDerivAt_id t).const_mul (ratio:ℂ)).div_const 2)

theorem physical_slice_euler {g : Coupling → ℂ} (ratio : ℝ) (t : ℂ)
    (hg : DifferentiableAt ℂ g (slice ratio t)) :
    eulerDeriv g (slice ratio t) = temperatureDeriv (g ∘ slice ratio) t := by
  have h := (hg.hasFDerivAt.comp_hasDerivAt t (physical_slice_velocity ratio t)).deriv
  have hv : t • ((1/2 : ℂ), (ratio:ℂ)/2) = slice ratio t := by
    apply Prod.ext <;> simp [slice,smul_eq_mul] <;> ring
  calc
    fderiv ℂ g (slice ratio t) (slice ratio t) =
        fderiv ℂ g (slice ratio t) (t • ((1/2 : ℂ), (ratio:ℂ)/2)) := congrArg _ hv.symm
    _ = _ := by rw [map_smul, smul_eq_mul, temperatureDeriv, h]

theorem physical_slice_euler_iterates {D : Set Coupling} (ho : IsOpen D)
    {f : Coupling → ℂ} (hf : DifferentiableOn ℂ f D) (ratio : ℝ) (j : ℕ)
    {t : ℂ} (ht : slice ratio t ∈ D) :
    (eulerDeriv^[j]) f (slice ratio t) = (temperatureDeriv^[j]) (f ∘ slice ratio) t := by
  induction j generalizing t with
  | zero => rfl
  | succ j ih =>
    have hd := (euler_iterate_holomorphic ho hf j).differentiableAt (ho.mem_nhds ht)
    have he : ((eulerDeriv^[j]) f ∘ slice ratio) =ᶠ[𝓝 t] (temperatureDeriv^[j]) (f ∘ slice ratio) :=
      ((Lines.slice_analytic ratio t).continuousAt.tendsto.eventually (ho.mem_nhds ht)).mono
        fun _ hu => ih hu
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', physical_slice_euler ratio t hd]
    exact congrArg (t*·) he.deriv_eq

theorem radial_transcendence_from_fixed_line {D : Set Coupling} (ho : IsOpen D)
    (hc : IsConnected D) {f : Coupling → ℂ} (hf : DifferentiableOn ℂ f D) (ratio : ℝ)
    {t₀ : ℂ} (ht₀ : slice ratio t₀ ∈ D)
    (htrans : differentialTranscendentalAt (f ∘ slice ratio) t₀) :
    ∀ q ∈ D, radialTranscendentalAt f q := by
  intro q hq r P hP hrel
  have he : ∀ᶠ k in 𝓝 q, eval (radialTuple f (r+1) k) P=0 := hrel
  obtain ⟨Q,hQ,hline⟩ := primitive_identity_on_slice ho hc hf hq hP ratio he
  let g := f ∘ slice ratio
  let U := slice ratio ⁻¹' D
  have hU : IsOpen U := ho.preimage (continuous_iff_continuousAt.mpr
    fun z => (Lines.slice_analytic ratio z).continuousAt)
  have hG : AnalyticOnNhd ℂ g U := (hf.comp
    (show DifferentiableOn ℂ (slice ratio) U from fun z _ =>
      (Lines.slice_analytic ratio z).differentiableAt.differentiableWithinAt)
    (fun _ hz => hz)).analyticOnNhd hU
  apply htrans r (ordinaryPolynomial (r+1) Q) (ordinary_polynomial_ne_zero hQ)
  filter_upwards [hU.mem_nhds ht₀] with t ht
  let v := fun i : Fin (r+1) => iteratedDeriv i.val g t
  have heq : Fin.cases t v = (Fin.cons t v : Fin (r+2) → ℂ) := by
    funext i
    induction i using Fin.cases <;> rfl
  change eval (Fin.cases t v) (ordinaryPolynomial (r+1) Q) = 0
  rw [heq, evaluate_ordinary_polynomial]
  have hm : (stirlingMatrix (r+1) t).mulVec v = radialJets f (r+1) (slice ratio t) := by
    funext j
    exact (temperature_matrix_action (hG t ht) j).trans
      (physical_slice_euler_iterates ho hf ratio j.val ht).symm
  rw [hm]
  exact hline t ht

end LinIsing.UISDC.Euler
