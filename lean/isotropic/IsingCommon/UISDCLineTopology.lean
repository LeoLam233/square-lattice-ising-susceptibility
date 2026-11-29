import IsingCommon.UISDCLineGeometry

/-! Dilation for the prescribed high-temperature line; the graph of the
low-temperature profile is straightened by a concrete homeomorphism. -/
noncomputable section
namespace LinIsing.UISDC.Lines
open Set Filter Targets
open scoped Topology

theorem slice_real_linear (r : ℝ) : IsLinearMap ℝ (slice r) := by
  constructor
  · intro x y
    apply Prod.ext <;> simp [slice,add_div,mul_add]
  · intro a x
    apply Prod.ext <;> simp [slice,←smul_div_assoc]
    ring

theorem high_slice_star {r : ℝ} (hr : 0<r) : StarConvex ℝ (0:ℂ) (sliceRegion .high r) := by
  rw [←Profiles.exact_pullbacks hr]
  apply StarConvex.is_linear_preimage _ (slice_real_linear r)
  rw [show slice r 0=(0:Coupling) by ext <;> simp [slice]]
  exact DomainTopology.high_star

def profileSlide (r : ℝ) (hr : 0<r) : ℂ ≃ₜ ℂ where
  toFun t := t-(lowProfile r t.im : ℝ)
  invFun u := u+(lowProfile r u.im : ℝ)
  left_inv t := by simp
  right_inv t := by simp
  continuous_toFun := continuous_id.sub (Complex.continuous_ofReal.comp ((profiles_continuous hr).2.comp Complex.continuous_im))
  continuous_invFun := continuous_id.add (Complex.continuous_ofReal.comp ((profiles_continuous hr).2.comp Complex.continuous_im))

theorem slide_mem {r : ℝ} (hr : 0<r) (t : ℂ) :
    t∈sliceRegion .low r ↔ 0<((profileSlide r hr) t).re := by
  change lowProfile r t.im<t.re ↔ 0<(t-(lowProfile r t.im:ℝ)).re
  simp

theorem slide_image {r : ℝ} (hr : 0<r) :
    profileSlide r hr '' sliceRegion .low r={t : ℂ | 0<t.re} := by
  ext u
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact (slide_mem hr t).mp ht
  · intro hu
    exact ⟨(profileSlide r hr).symm u,(slide_mem hr _).mpr (by simpa using hu),
      (profileSlide r hr).apply_symm_apply _⟩

def low_half_plane {r : ℝ} (hr : 0<r) :
    ↥(sliceRegion .low r) ≃ₜ ↥{t : ℂ | 0<t.re} :=
  ((profileSlide r hr).image _).trans (Homeomorph.setCongr (slide_image hr))

theorem slice_topology {r : ℝ} (hr : 0<r) (phase : Phase) :
    IsConnected (sliceRegion phase r) ∧ IsSimplyConnected (sliceRegion phase r) := by
  have hc : ContractibleSpace ↥(sliceRegion phase r) := by
    cases phase with
    | high =>
      apply (high_slice_star hr).contractibleSpace
      refine ⟨0,?_⟩
      rw [←Profiles.exact_pullbacks hr]
      change slice r 0∈domainH
      rw [show slice r 0=(0:Coupling) by ext <;> simp [slice]]
      exact DomainTopology.zero_high
    | low =>
      apply (low_half_plane hr).contractibleSpace_iff.mpr
      exact (convex_halfSpace_re_gt 0).contractibleSpace ⟨1,by simp⟩
  let := hc
  exact ⟨isConnected_iff_connectedSpace.mpr inferInstance,inferInstanceAs (SimplyConnectedSpace _)⟩

theorem locally_finite_contact_heights {r : ℝ} (hr : 0<r) (hneq : r≠1) (b : ℝ) :
    ∃ U∈𝓝 b,(U∩{v : ℝ | contact r v=0}).Finite := by
  obtain ⟨U,hU,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (locally_isolated_contacts hr hneq b)
  refine ⟨U,hU,(finite_singleton b).subset ?_⟩
  intro x hx
  by_contra hn
  exact hsub ⟨hx.1,hn⟩ hx.2

end LinIsing.UISDC.Lines
