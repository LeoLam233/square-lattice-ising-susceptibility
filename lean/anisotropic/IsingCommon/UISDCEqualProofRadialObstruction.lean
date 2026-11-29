import IsingCommon.UISDCEqualProofSharpManuscript
import IsingCommon.UISDCEqualProofPhysicalSeed
import IsingCommon.UISDCEqualProofPhysicalCollars

/-! UISDC 1834–1855, 1969–1993, 2026–2065, 2701–2738.
The original nonzero outward coefficient obstructs an actual C^k
extension. The physical germ, all coordinate changes and the side
component are retained. -/
namespace LinIsing.UISDC.Radial.Chart
noncomputable section
open Set Filter Complex Metric Asymptotics ISO EqualRatio Targets Arithmetic
open IsingManuscript.UISDC
open scoped Topology ContDiff
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem scaled_error_weight {ν : ℝ} (hν : 0<ν) :
    Tendsto (fun t : ℝ => radialWeight ν t*t^ν) (𝓝[>] 0) (𝓝 0) := by
  have hp:=positive_power_tends_zero hν
  by_cases he : ν=1
  · have h:=hp.add (tendsto_log_mul_rpow_nhdsGT_zero hν).abs
    simp only [abs_zero,add_zero] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (le_of_lt ht) ν)]
    simp only [radialWeight,ite_eq_left he]
    ring
  · simpa only [radialWeight,ite_eq_right he,one_mul] using hp

theorem radial_scaled_limit {F : ℝ→ℂ} {A : ℂ} {ν : ℝ} (hν : 0<ν)
    (H : radialRemainder (fun t => F t-A/(t^ν:ℝ)) (radialWeight ν)) :
    Tendsto (fun t : ℝ => (t^ν:ℝ)*F t) (𝓝[>] 0) (𝓝 A) := by
  let G:=fun t : ℝ => (t^ν)⁻¹
  have hb:=normalized_radial_bound H G
  have hlim : Tendsto (fun t => radialWeight ν t/G t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [G,div_inv_eq_mul] using scaled_error_weight hν
  have h:=(hb.trans_tendsto hlim).add_const A
  simp only [zero_add] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht
  dsimp only [G]
  rw [ofReal_inv,div_inv_eq_mul,sub_mul,div_mul_cancel₀ _ (ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ht ν).ne')]
  ring

theorem right_germ_top_bounded {k : ℕ} {f F : ℝ→ℂ} (hF : ContDiffAt ℝ k F 0) (he : f=ᶠ[𝓝[>] 0] F) :
    radialRemainder (iteratedDeriv k f) (fun _ => 1) := by
  have h:=hF.continuousAt_iteratedFDeriv (k:=k) le_rfl
  have hQ : ContinuousAt (iteratedDeriv k F) 0:=by
    rw [iteratedDeriv_eq_equiv_comp]
    exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℂ).symm.continuous.continuousAt.comp h
  have B:=(hQ.tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)).isBigO_one ℝ
  obtain ⟨u,hu,hm⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp he
  apply B.congr' _ EventuallyEq.rfl
  filter_upwards [Ioo_mem_nhdsGT hu] with t ht
  have hloc : f=ᶠ[𝓝 t] F:=Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) (fun _ hx => hm hx)
  exact (hloc.iteratedDeriv_eq k).symm

theorem nonzero_top_excludes_Ck {k : ℕ} {f : ℝ→ℂ} {A : ℂ} (hA : A≠0) {ν : ℝ} (hν : 0<ν)
    (H : radialRemainder (fun t => iteratedDeriv k f t-A/(t^ν:ℝ)) (radialWeight ν)) :
    ¬∃ F : ℝ→ℂ,ContDiffAt ℝ k F 0 ∧ f=ᶠ[𝓝[>] 0] F := by
  rintro ⟨F,hF,he⟩
  have hb:=right_germ_top_bounded hF he
  have hc:=(normalized_radial_bound hb (fun t => (t^ν)⁻¹)).trans_tendsto
    (show Tendsto (fun t : ℝ => 1/(t^ν)⁻¹) (𝓝[>] 0) (𝓝 0) by simpa using positive_power_tends_zero hν)
  have hc' : Tendsto (fun t : ℝ => (t^ν:ℝ)*iteratedDeriv k f t) (𝓝[>] 0) (𝓝 0):=by
    simpa only [ofReal_inv,div_inv_eq_mul,mul_comm] using hc
  exact hA (tendsto_nhds_unique (radial_scaled_limit hν H) hc')

theorem critical_exponent_positive {n : ℕ} (hn : 0<n) :
    0<(radialDerivativeOrder n:ℝ)+1-Negative.alpha n := by
  rcases Nat.even_or_odd n with h|h
  · rw [even_radial_exponent hn h];norm_num
  · rw [(odd_critical_order h).1];linarith

theorem manuscript_prime_no_real_extension {D : PrimeFamily} (hD : Admissible D) :
    ¬∃ F : ℝ→ℂ,ContDiffAt ℝ (radialDerivativeOrder (particle D)) F 0 ∧ g D=ᶠ[𝓝[>] 0] F :=
  nonzero_top_excludes_Ck (selected_amplitudes_ne_zero hD).2
    (critical_exponent_positive (by have h:=selected_particle_ge hD;omega)) (actual_full_radial_top hD).2

end
end LinIsing.UISDC.Radial.Chart
