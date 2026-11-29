import IsingCommon.UISDCInwardComponent
import IsingCommon.UISDCMainTargets
import IsingCommon.UISDCFiberClosure
import IsingCommon.UISDCLineBoundary
import IsingCommon.UISDCRealRectangleIdentity
import IsingCommon.UISDCBoundaryTargets

/-! Constrained physical periods on a regular noncollinear face.
The energy germ, independent angular measure and compatible branches are fixed throughout. -/

/- UISDCComponentObstructions -/

/-! On the inward physical side an extension from an accumulating
component gives agreement on all the domain points in a smaller open
neighborhood. A dense set of obstructed points therefore excludes every
componentwise extension. -/
noncomputable section
namespace LinIsing.UISDC.Components
open Set Filter Targets
open scoped Topology
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

omit [NormedSpace ℂ X] in
theorem closure_of_open_cut {D V : Set X} {p : X} (hp : p∈closure D) (hV : IsOpen V) (hv : p∈V) :
    p∈closure (D∩V) := by
  apply mem_closure_iff_nhds.mpr
  intro U hU
  obtain ⟨z,hz,hzD⟩ := mem_closure_iff_nhds.mp hp (U∩V) (inter_mem hU (hV.mem_nhds hv))
  exact ⟨z,hz.1,hzD,hz.2⟩

theorem extension_full_side {D : Set X} {f : X→ℂ} {p : X} (hc : sameInteriorComponent D)
    (hp : p∈frontier D) (he : Extends D f p) :
    ∃ V : Set X,IsOpen V ∧ p∈V ∧ ∃ g : X→ℂ,DifferentiableOn ℂ g V ∧ EqOn g f (D∩V) := by
  obtain ⟨U,hU,hpU,g,hg,v,hv,hcl,heq⟩ := he
  obtain ⟨V,hV,hpV,hVU,_,hall⟩ := hc p hp U (hU.mem_nhds hpU)
  exact ⟨V,hV,hpV,g,hg.mono hVU,heq.mono (hall v hv hcl)⟩

theorem component_extension_of_full_side {D V : Set X} {f g : X→ℂ} {p : X}
    (hc : sameInteriorComponent D) (hp : p∈frontier D) (hV : IsOpen V) (hpV : p∈V)
    (hg : DifferentiableOn ℂ g V) (he : EqOn g f (D∩V)) : Extends D f p := by
  obtain ⟨T,hT,hpT,_,⟨v,hv,hinside⟩,_⟩ := hc p hp V (hV.mem_nhds hpV)
  exact ⟨V,hV,hpV,g,hg,v,hv,closure_mono hinside (closure_of_open_cut (frontier_subset_closure hp) hT hpT),
    he.mono (connectedComponentIn_subset _ _)⟩

theorem dense_obstructions {D S : Set X} {f : X→ℂ} (hc : sameInteriorComponent D)
    (hS : S⊆frontier D) (hd : frontier D⊆closure S) (hblocked : ∀ q∈S,¬Extends D f q) :
    naturalBoundary D f := by
  intro p hp he
  obtain ⟨V,hV,hpV,g,hg,hmatch⟩ := extension_full_side hc hp he
  obtain ⟨q,hqV,hq⟩ := mem_closure_iff.mp (hd hp) V hV hpV
  exact hblocked q hq (component_extension_of_full_side hc (hS hq) hV hqV hg hmatch)

end LinIsing.UISDC.Components

end

/- UISDCPhysicalComponents -/

/-! The physical deformations entering the joint and every fixed
positive-ratio component collar, at corners and smooth points alike. -/
noncomputable section
namespace LinIsing.UISDC.Components
open Set Filter Targets RegularFace
open scoped Topology

theorem joint_high_inward {K : Coupling} (hK : K∈closure domainH) {t : ℝ} (ht : t∈Ioo 0 1) :
    (1-t) • K∈domainH := by
  let d := doubleHomeo
  have hm : MapsTo d domainH Fiber.highDomain := by
    intro x hx
    rw [Fiber.raw_high_eq]
    change d.symm (d x)∈domainH
    simpa using hx
  obtain ⟨hy,hv,h₁,h₂⟩ := Fiber.closure_high_bounds (hm.closure d.continuous hK)
  have h := Fiber.scale_mem_high_of_nonstrict hy hv h₁ h₂ (by linarith only [ht.2] : 0≤1-t) (by linarith only [ht.1] : 1-t<1)
  rw [Fiber.raw_high_eq] at h
  change halveMap ((1-t) • doubleMap K) ∈ domainH at h
  have e : halveMap ((1-t) • doubleMap K)=(1-t) • K := by
    ext1 <;> simp [halveMap,doubleMap,z,w] <;> ring
  rwa [e] at h

theorem joint_low_inward {K : Coupling} (hK : K∈closure domainL) {t : ℝ} (ht : 0<t) :
    K+((t:ℂ),(t:ℂ))∈domainL := by
  let d := doubleHomeo
  have hm : MapsTo d domainL Fiber.lowDomain := by
    intro x hx
    rw [Fiber.raw_low_eq]
    change d.symm (d x)∈domainL
    simpa using hx
  obtain ⟨hx,hu,h₁,h₂⟩ := Fiber.closure_low_bounds (hm.closure d.continuous hK)
  have h := Fiber.raise_mem_low_of_nonstrict hx hu h₁ h₂ (by linarith : 0<2*t)
  rw [Fiber.raw_low_eq] at h
  change halveMap (doubleMap K+(((2*t:ℝ):ℂ),((2*t:ℝ):ℂ)))∈domainL at h
  have e : halveMap (doubleMap K+(((2*t:ℝ):ℂ),((2*t:ℝ):ℂ)))=K+((t:ℂ),(t:ℂ)) := by
    ext1 <;> simp [halveMap,doubleMap,z,w] <;> ring
  rwa [e] at h

theorem joint_components (phase : Phase) : sameInteriorComponent (phaseDomain phase) := by
  cases phase with
  | high =>
    apply inward_component DomainTopology.high_open (fun x : ℝ×Coupling=>(1-x.1)•x.2) (by fun_prop) (by simp)
    exact fun _ ht _ h=>joint_high_inward h ht
  | low =>
    apply inward_component DomainTopology.low_open (fun x : ℝ×Coupling=>x.2+((x.1:ℂ),(x.1:ℂ))) (by fun_prop) (by simp)
    exact fun _ ht _ h=>joint_low_inward h ht.1

theorem slice_components {r : ℝ} (hr : 0<r) (phase : Phase) : sameInteriorComponent (sliceRegion phase r) := by
  have hcont : Continuous (slice r) := by unfold slice;fun_prop
  cases phase with
  | high =>
    apply inward_component (Lines.high_region_open hr) (fun x : ℝ × ℂ=>(1-x.1)•x.2) (by fun_prop) (by simp)
    intro t ht x hx
    have hc : MapsTo (slice r) (sliceRegion .high r) domainH := by
      rw [←Profiles.exact_pullbacks hr]
      exact fun _ h=>h
    have hh := joint_high_inward (hc.closure hcont hx) ht
    rw [←Profiles.exact_pullbacks hr]
    change slice r ((1-t)•x)∈domainH
    rwa [(Lines.slice_real_linear r).map_smul]
  | low =>
    have ho : IsOpen (sliceRegion .low r) := by
      rw [←Profiles.exact_pullbacks hr]
      exact DomainTopology.low_open.preimage hcont
    apply inward_component ho (fun x : ℝ × ℂ=>x.2+(x.1:ℂ)) (by fun_prop) (by simp)
    intro t ht x hx
    have hle : Lines.lowProfile r x.im≤x.re :=
      closure_minimal (t:={u : ℂ | Lines.lowProfile r u.im≤u.re})
        (fun (u : ℂ) (hu : u∈sliceRegion .low r)=>(show Lines.lowProfile r u.im<u.re from hu).le)
        (isClosed_le ((Lines.profiles_continuous hr).2.comp Complex.continuous_im) Complex.continuous_re) hx
    change Lines.lowProfile r (x+(t:ℂ)).im<(x+(t:ℂ)).re
    simp only [Complex.add_im,Complex.ofReal_im,add_zero,Complex.add_re,Complex.ofReal_re]
    linarith only [ht.1,hle]

theorem joint_dense_obstructions (phase : Phase) {S : Set Coupling} {f : Coupling→ℂ}
    (hS : S⊆frontier (phaseDomain phase)) (hd : frontier (phaseDomain phase)⊆closure S)
    (he : ∀ p∈S,¬Extends (phaseDomain phase) f p) : naturalBoundary (phaseDomain phase) f :=
  dense_obstructions (joint_components phase) hS hd he

theorem slice_dense_obstructions {r : ℝ} (hr : 0<r) (phase : Phase) {S : Set ℂ} {f : ℂ→ℂ}
    (hS : S⊆frontier (sliceRegion phase r)) (hd : frontier (sliceRegion phase r)⊆closure S)
    (he : ∀ p∈S,¬Extends (sliceRegion phase r) f p) : naturalBoundary (sliceRegion phase r) f :=
  dense_obstructions (slice_components hr phase) hS hd he

end LinIsing.UISDC.Components

end

/- UISDCUnramifiedExit -/

/-! A germ continued on an unramified Riemann domain cannot first leave
the physical component at a natural boundary. The agreement on each chart
is proved on the actual component of the intersection accumulating at the
first boundary point, including corners. -/
noncomputable section
namespace LinIsing.UISDC.Components
open Set Filter Targets
open scoped Topology unitInterval

def agreement (D : Set Coupling) (f g : Coupling→ℂ) :=
  {z | z∈D ∧ g=ᶠ[𝓝 z]f}

theorem local_agreement_closure {D U : Set Coupling} {f g : Coupling→ℂ}
    (hD : IsOpen D) (hU : IsOpen U) (hf : DifferentiableOn ℂ f D)
    (hg : DifferentiableOn ℂ g U) (hc : sameInteriorComponent D)
    (hn : naturalBoundary D f) {p : Coupling} (hpU : p∈U)
    (hcl : p∈closure (agreement D f g)) : p∈agreement D f g := by
  have hcd : p∈closure D:=closure_mono (show agreement D f g⊆D from fun _ h=>h.1) hcl
  have same {v : Coupling} (hv : v∈D∩U) {q : Coupling}
      (hq : q∈connectedComponentIn (D∩U) v) (he : q∈agreement D f g) :
      EqOn g f (connectedComponentIn (D∩U) v) :=
    RealLattice.bidisk_propagation (hD.inter hU).connectedComponentIn
      isPreconnected_connectedComponentIn (hg.mono ((connectedComponentIn_subset _ _).trans inter_subset_right))
      (hf.mono ((connectedComponentIn_subset _ _).trans inter_subset_left)) hq he.2
  by_cases hp : p∈D
  · have hp' : p∈D∩U:=⟨hp,hpU⟩
    have pT := mem_connectedComponentIn hp'
    have ho : IsOpen (connectedComponentIn (D∩U) p):=(hD.inter hU).connectedComponentIn
    obtain ⟨q,hq,he⟩:=mem_closure_iff.mp hcl _ ho pT
    exact ⟨hp,Filter.eventually_of_mem (ho.mem_nhds pT) (fun z hz=>same hp' hq he hz)⟩
  · have hbd : p∈frontier D:=⟨hcd,by simpa [hD.interior_eq] using hp⟩
    obtain ⟨W,hW,hpW,_,⟨v,hv,hs⟩,_⟩:=hc p hbd U (hU.mem_nhds hpU)
    obtain ⟨q,hqW,he⟩:=mem_closure_iff.mp hcl W hW hpW
    have hq:=hs ⟨he.1,hqW⟩
    exact False.elim (hn p hbd ⟨U,hU,hpU,g,hg,v,hv,
      closure_mono hs (closure_of_open_cut hcd hW hpW),same hv hq he⟩)

theorem chart_agreement {X : Type} [TopologicalSpace X] {D : Set Coupling}
    {π : X→Coupling} {F : X→ℂ} {f : Coupling→ℂ}
    (e : OpenPartialHomeomorph X Coupling) (he : EqOn e π e.source) {x : X} (hx : x∈e.source) :
    (π x∈D ∧ F=ᶠ[𝓝 x](f∘π)) ↔ e x∈agreement D f (F∘e.symm) := by
  constructor
  · intro h
    refine ⟨(he hx).symm ▸ h.1,?_⟩
    have ts : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
      simpa only [e.left_inv hx] using (e.continuousAt_symm (e.map_source hx)).tendsto
    filter_upwards [ts.eventually h.2,e.open_target.mem_nhds (e.map_source hx)] with y hy hyT
    change F (e.symm y)=f y
    rw [hy,Function.comp_apply,←he (e.map_target hyT),e.right_inv hyT]
  · intro h
    refine ⟨(he hx) ▸ h.1,?_⟩
    filter_upwards [(e.continuousAt hx).tendsto.eventually h.2,e.open_source.mem_nhds hx] with y hy hyS
    change F y=f (π y)
    change F (e.symm (e y))=f (e y) at hy
    rwa [e.left_inv hyS,he hyS] at hy

theorem no_unramified_first_exit {D : Set Coupling} {f : Coupling→ℂ}
    (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hc : sameInteriorComponent D)
    (hn : naturalBoundary D f) : noUnramifiedExit D f := by
  intro X _ _ π F hcharts γ hγ hstart hag t
  let M : Set X:={x | π x∈D ∧ F=ᶠ[𝓝 x](f∘π)}
  have hπ : Continuous π := by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨e,hx,he,_⟩:=hcharts x
    have eg : π=ᶠ[𝓝 x]e:=Filter.eventually_of_mem (e.open_source.mem_nhds hx) (fun _ h=>(he h).symm)
    exact (e.continuousAt hx).congr eg.symm
  have ho : IsOpen M := (hD.preimage hπ).inter isOpen_setOfPred_eventually_nhds
  have closed : closure M⊆M := by
    intro x hx
    obtain ⟨e,hxS,he,hg⟩:=hcharts x
    apply (chart_agreement e he hxS).mpr
    apply local_agreement_closure hD e.open_target hf hg hc hn (e.map_source hxS)
    apply mem_closure_iff_nhds.mpr
    intro V hV
    have near:=inter_mem (e.open_source.mem_nhds hxS) ((e.continuousAt hxS).preimage_mem_nhds hV)
    obtain ⟨y,hy,hm⟩:=mem_closure_iff_nhds.mp hx _ near
    exact ⟨e y,hy.2,(chart_agreement e he hy.1).mp hm⟩
  have entire : range γ⊆M:=(isPreconnected_range hγ).subset_of_closure_inter_subset ho
    ⟨γ 0,⟨0,rfl⟩,hstart,hag⟩ (fun _ h=>closed h.1)
  exact (entire ⟨t,rfl⟩).1

end LinIsing.UISDC.Components

end

