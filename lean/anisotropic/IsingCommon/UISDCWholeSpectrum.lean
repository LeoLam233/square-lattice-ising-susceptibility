import IsingCommon.UISDCZeroApproach
import Mathlib.Topology.Homeomorph.Lemmas

/-! The finite spectral set and its frontier, with all connected
components of its complement labeled by the original translations or signs. -/
noncomputable section
namespace LinIsing.UISDC.WholeSpectrum
open Set Real
open scoped Topology

theorem first_zero_approach (K : Coupling) (h : F₁ K=0) : K∈closure spectrumᶜ := by
  rcases le_or_gt (F₂ K) 0 with hn|hp
  · exact (point_coordinates K) ▸ approach_both_nonpositive _ _ _ _ h.le hn
  · exact (point_coordinates K) ▸ approach_zero_positive _ _ _ _ h hp

theorem exact_frontier (K : Coupling) : K∈frontier spectrum ↔ F₁ K*F₂ K=0 := by
  refine ⟨Frontier.frontier_endpoint,fun h=>?_⟩
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure (Endpoint.endpoint_mem_spectrum K h),?_⟩
  rcases mul_eq_zero.mp h with h1|h2
  · exact first_zero_approach K h1
  · have hs : MapsTo (@Prod.swap ℂ ℂ) spectrumᶜ spectrumᶜ :=
      fun J hJ hs => hJ ((swap_spectral J).mp hs)
    exact hs.closure continuous_swap (first_zero_approach K.swap h2)

def translationHomeo (m k : ℤ) : Coupling ≃ₜ Coupling where
  toFun := translated m k
  invFun := translated (-m) (-k)
  left_inv := translated_undo m k
  right_inv K := by simpa only [neg_neg] using translated_undo (-m) (-k) K
  continuous_toFun := by unfold translated;fun_prop
  continuous_invFun := by unfold translated;fun_prop

private theorem reflection_continuous : ∀ e f,Continuous (reflected e f)
  | false,false => continuous_fst.prodMk continuous_snd
  | false,true => continuous_fst.prodMk continuous_snd.neg
  | true,false => continuous_fst.neg.prodMk continuous_snd
  | true,true => continuous_fst.neg.prodMk continuous_snd.neg

def reflectionHomeo (e f : Bool) : Coupling ≃ₜ Coupling where
  toFun := reflected e f
  invFun := reflected e f
  left_inv := reflected_undo e f
  right_inv := reflected_undo e f
  continuous_toFun := reflection_continuous e f
  continuous_invFun := reflection_continuous e f

theorem component_image (g : Coupling ≃ₜ Coupling) (hS : ∀ J,g J∈spectrum ↔ J∈spectrum)
    (phase : Phase) {K : Coupling} (hk : K∈g '' phaseDomain phase) :
    connectedComponentIn spectrumᶜ K=g '' phaseDomain phase := by
  obtain ⟨J,hJ,rfl⟩ := hk
  have he := phase_component_at phase hJ
  have hn : J∈spectrumᶜ := connectedComponentIn_subset _ _ (he ▸ hJ)
  have him : g '' spectrumᶜ=spectrumᶜ := by
    ext v
    constructor
    · rintro ⟨p,hp,rfl⟩ h
      exact hp ((hS _).mp h)
    · intro hv
      exact ⟨g.symm v,fun hs=>hv (by simpa using (hS _).mpr hs),g.apply_symm_apply _⟩
  rw [he,g.image_connectedComponentIn hn,him]

theorem signed_component (e f : Bool) {K : Coupling} (hK : K∈reflected e f '' domainL) :
    connectedComponentIn spectrumᶜ K=reflected e f '' domainL :=
  component_image (reflectionHomeo e f) (reflected_spectrum e f) .low hK

theorem shifted_component (m k : ℤ) {K : Coupling} (hK : K∈translated m k '' domainH) :
    connectedComponentIn spectrumᶜ K=translated m k '' domainH :=
  component_image (translationHomeo m k) (translated_spectrum m k) .high hK

theorem periodic_cos_sq (u : ℝ) (m : ℤ) : cos (u+(m:ℝ)*π)^2=cos u^2 := by
  have e := congrArg (fun a : ℝ=>a^2) (cos_add_int_mul_pi u m)
  simpa only [mul_pow,←sq_abs ((-1:ℝ)^m),abs_neg_one_zpow,one_pow,one_mul] using e

theorem shifted_factors (K : Coupling) (m k : ℤ) :
    F₁ (translated m k K)=F₁ K ∧ F₂ (translated m k K)=F₂ K := by
  have re (U : ℂ) (a : ℝ) : (U+(a:ℂ)*Complex.I).re=U.re := by simp
  have im (U : ℂ) (a : ℝ) : (U+(a:ℂ)*Complex.I).im=U.im+a := by simp
  simp only [F₁,F₂,z_translated,w_translated,re,im,periodic_cos_sq,and_self]

theorem signed_factors (K : Coupling) (e f : Bool) :
    F₁ (reflected e f K)=F₁ K ∧ F₂ (reflected e f K)=F₂ K := by
  cases e <;> cases f <;> simp [F₁,F₂,reflected,z,w]

theorem high_component_labels (K : Coupling) :
    0<F₁ K ∧ 0<F₂ K ↔ ∃ m k : ℤ,K∈translated m k '' domainH := by
  constructor
  · rintro ⟨h1,h2⟩
    let m := -round ((z K).im/π)
    let k := -round ((w K).im/π)
    exact ⟨-m,-k,normalizedHigh K,normalized_high h1 h2,translated_undo m k K⟩
  · rintro ⟨m,k,J,hJ,rfl⟩
    rw [(shifted_factors J m k).1,(shifted_factors J m k).2]
    exact endpoint_factors_pos_of_high hJ

theorem low_component_labels (K : Coupling) :
    F₁ K<0 ∧ F₂ K<0 ↔ ∃ e f : Bool,K∈reflected e f '' domainL := by
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨_,_,normalizedLow K,normalized_low h1 h2,reflected_undo _ _ K⟩
  · rintro ⟨e,f,J,hJ,rfl⟩
    rw [(signed_factors J e f).1,(signed_factors J e f).2]
    exact endpoint_factors_neg_of_low hJ

/-- Every equality and every component in the whole-spectral-set corollary. -/
theorem manuscript_whole_spectrum :
    spectrum={K | F₁ K*F₂ K≤0} ∧ frontier spectrum={K | F₁ K*F₂ K=0} ∧
    (∀ K,0<F₁ K ∧ 0<F₂ K ↔ ∃ m k : ℤ,K∈translated m k '' domainH) ∧
    (∀ K,F₁ K<0 ∧ F₂ K<0 ↔ ∃ e f : Bool,K∈reflected e f '' domainL) ∧
    (∀ (m k : ℤ),∀ K∈translated m k '' domainH,connectedComponentIn spectrumᶜ K=translated m k '' domainH) ∧
    (∀ (e f : Bool),∀ K∈reflected e f '' domainL,connectedComponentIn spectrumᶜ K=reflected e f '' domainL) :=
  ⟨Set.ext spectrum_iff_nonpositive,Set.ext exact_frontier,high_component_labels,low_component_labels,
    fun m k _ h=>shifted_component m k h,fun e f _ h=>signed_component e f h⟩

end LinIsing.UISDC.WholeSpectrum
