import IsingCommon.UISDCEdgeFrontier

/-! The rectangular angular fibers are written in z,w, before division
by two gives the original physical couplings. -/
noncomputable section
namespace LinIsing.UISDC.RegularFace.Fiber
open Set Filter Real
open scoped Topology
attribute [local fun_prop] DomainTopology.real_tanh_continuous

def highDomain : Set Coupling := {K | |K.1.im|<π/2 ∧ |K.2.im|<π/2 ∧
  cosh K.1.re*tanh |K.2.re|<cos K.1.im ∧ cosh K.2.re*tanh |K.1.re|<cos K.2.im}
def lowDomain : Set Coupling := {K | 0<K.1.re ∧ 0<K.2.re ∧
  |cos K.1.im|<cosh K.1.re*tanh K.2.re ∧ |cos K.2.im|<cosh K.2.re*tanh K.1.re}

def F1 (K : Coupling) := WholeSpectrum.factor K.1.re K.2.re K.1.im
def F2 (K : Coupling) := WholeSpectrum.factor K.2.re K.1.re K.2.im

def regular (K : Coupling) := K.1.re≠0 ∧ K.2.re≠0 ∧
  ((F1 K=0 ∧ F2 K≠0) ∨ (F2 K=0 ∧ F1 K≠0))

@[simp] theorem halve_z (U : Coupling) : z (halveMap U)=U.1 := by unfold z halveMap;ring
@[simp] theorem halve_w (U : Coupling) : w (halveMap U)=U.2 := by unfold w halveMap;ring

theorem raw_high_eq : highDomain=halveMap ⁻¹' domainH := by
  ext U
  simp only [highDomain,domainH,mem_ofPred_eq,mem_preimage,halve_z,halve_w]

theorem raw_low_eq : lowDomain=halveMap ⁻¹' domainL := by
  ext U
  simp only [lowDomain,domainL,mem_ofPred_eq,mem_preimage,halve_z,halve_w]

theorem highDomain_isOpen : IsOpen highDomain := by
  rw [raw_high_eq]
  exact DomainTopology.high_open.preimage (show Continuous halveMap from doubleHomeo.symm.continuous)

theorem lowDomain_isOpen : IsOpen lowDomain := by
  rw [raw_low_eq]
  exact DomainTopology.low_open.preimage (show Continuous halveMap from doubleHomeo.symm.continuous)

theorem raw_profile_comparison {x u : ℝ} (hx : 0≤x) (hu : 0≤u) :
    (cosh x*tanh u<1 ↔ sinh x*sinh u<1) ∧ (1<cosh x*tanh u ↔ 1<sinh x*sinh u) := by
  have hr : 0≤cosh x*tanh u := by simpa [WholeSpectrum.threshold,abs_of_nonneg hu] using WholeSpectrum.threshold_nonneg x u
  have hp := mul_nonneg (sinh_nonneg_iff.mpr hx) (sinh_nonneg_iff.mpr hu)
  have hd : 0<cosh u^2 := sq_pos_of_pos (cosh_pos _)
  have hf := real_profile_identity x u
  constructor
  · calc
      _ ↔ (cosh x*tanh u)^2-1<0 := by rw [sub_neg];simpa using (sq_lt_sq₀ hr zero_le_one).symm
      _ ↔ _ := by rw [hf,div_lt_iff₀ hd,zero_mul,sub_neg];simpa using sq_lt_sq₀ hp zero_le_one
  · calc
      _ ↔ 0<(cosh x*tanh u)^2-1 := by rw [sub_pos];simpa using (sq_lt_sq₀ zero_le_one hr).symm
      _ ↔ _ := by rw [hf,lt_div_iff₀ hd,zero_mul,sub_pos];simpa using sq_lt_sq₀ zero_le_one hp

theorem raw_profile_high {x u : ℝ} (hx : 0≤x) (hu : 0≤u) :
    cosh x*tanh u<1 ↔ sinh x*sinh u<1 := (raw_profile_comparison hx hu).1

theorem raw_profile_low {x u : ℝ} (hx : 0≤x) (hu : 0≤u) :
    1<cosh x*tanh u ↔ 1<sinh x*sinh u := (raw_profile_comparison hx hu).2

theorem closure_le {D : Set Coupling} {f g : Coupling → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ K∈D,f K<g K) {K : Coupling} (hK : K∈closure D) : f K≤g K :=
  closure_minimal (fun x hx=> (h x hx).le) (isClosed_le hf hg) hK

theorem closure_high_bounds {K : Coupling} (h : K∈closure highDomain) :
    |K.1.im|≤π/2 ∧ |K.2.im|≤π/2 ∧
    cosh K.1.re*tanh |K.2.re|≤cos K.1.im ∧ cosh K.2.re*tanh |K.1.re|≤cos K.2.im := by
  exact ⟨closure_le (by fun_prop) (by fun_prop) (fun _ h=>h.1) h,
    closure_le (by fun_prop) (by fun_prop) (fun _ h=>h.2.1) h,
    closure_le (by fun_prop) (by fun_prop) (fun _ h=>h.2.2.1) h,
    closure_le (by fun_prop) (by fun_prop) (fun _ h=>h.2.2.2) h⟩

theorem closure_low_bounds {K : Coupling} (h : K∈closure lowDomain) :
    0≤K.1.re ∧ 0≤K.2.re ∧
    |cos K.1.im|≤cosh K.1.re*tanh K.2.re ∧ |cos K.2.im|≤cosh K.2.re*tanh K.1.re := by
  exact ⟨closure_le (by fun_prop) (by fun_prop) (fun _ h=>h.1) h,
    closure_le (by fun_prop) (by fun_prop) (fun _ h=>h.2.1) h,
    closure_le (by fun_prop) (by fun_prop) (fun _ h=>h.2.2.1) h,
    closure_le (by fun_prop) (by fun_prop) (fun _ h=>h.2.2.2) h⟩
end LinIsing.UISDC.RegularFace.Fiber
