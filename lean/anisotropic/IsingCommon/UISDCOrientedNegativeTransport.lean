import IsingCommon.UISDCReflectedNegativeDomain
import IsingCommon.UISDCOrientedPhysicalIndicators

/-! The conjugate orientation of the coordinate transport in §9.4 on the full
inverse image of the physical side. The input germ includes its analytic unit
and its analytic remainder. -/
noncomputable section
namespace LinIsing.UISDC.Orientation
open Set Filter Complex Negative Negative.Transport
open scoped Topology ComplexConjugate
set_option backward.isDefEq.respectTransparency false

theorem lower_coordinate_transport : lowerTransportTarget := by
  intro d F hF η hη z₀ B C pref reg hB hC hp hp₀ hr hB₀ hsum hd
  let b : ℂ := Real.cos (phase F)
  let ψ := fun z => (C z + B z - b) / B z
  change (∀ᶠ z in 𝓝 z₀, B z = F.chart (ψ z) η) → _
  intro hchart
  let F' := reflectedNegative F
  let B' := conj ∘ B ∘ conj
  let C' := conj ∘ C ∘ conj
  let pref' := conj ∘ pref ∘ conj
  let reg' := conj ∘ reg ∘ conj
  let ψ' := fun z => (C' z + B' z - b) / B' z
  have coord (z : ℂ) : ψ' z = conj (ψ (conj z)) := by
    simp only [ψ', ψ, B', C', b, Function.comp_apply, map_div₀, map_sub, map_add, conj_ofReal]
  have hF' : Admissible F' := reflected_admissible F hF
  have hm : star η ∈ parameterSet F' :=
    (reflected_parameter F _).mpr (by simpa only [star_star] using hη)
  have hp₀' : pref' (conj z₀) ≠ 0 := by simpa [pref'] using hp₀
  have hB₀' : B' (conj z₀) = F'.chart 0 (star η) := by simp [B', F', reflectedNegative, hB₀]
  have hsum' : C' (conj z₀) + B' (conj z₀) = (Real.cos (phase F') : ℂ) := by
    change conj (C (conj (conj z₀))) + conj (B (conj (conj z₀))) = (Real.cos (phase F) : ℂ)
    simp only [conj_conj, ← map_add, hsum, conj_ofReal]
  have hsumf : (fun z => C' z + B' z) = conj ∘ (fun z => C z+B z) ∘ conj := by
    funext z
    simp [C', B']
  have hder : deriv (fun z => C' z + B' z) (conj z₀) = conj (deriv (fun z => C z+B z) z₀) := by
    rw [hsumf, deriv_conj_conj]
    simp
  have hd' : deriv (fun z => C' z + B' z) (conj z₀) ≠ 0 := by
    rw [hder]
    exact (map_ne_zero_iff _ (RingHom.injective _)).mpr hd
  have hchart' : ∀ᶠ z in 𝓝 (conj z₀), B' z = F'.chart (ψ' z) (star η) := by
    have hc : Tendsto conj (𝓝 (conj z₀)) (𝓝 z₀) := by
      simpa only [conj_conj] using continuous_conj.tendsto (conj z₀)
    filter_upwards [hc.eventually hchart] with z hz
    change conj (B (conj z)) = conj (F.chart (conj (ψ' z)) (star (star η)))
    simp only [coord, conj_conj, star_star, hz]
  obtain ⟨r, hr₀, H⟩ := physical_curve_obstruction hF' hm
    (reflected_scalar hB) (reflected_scalar hC) (reflected_scalar hp) hp₀' (reflected_scalar hr)
    hB₀' hsum' hd' hchart'
  let D := ψ ⁻¹' lowerNegativeDomain F η r
  let E := ψ' ⁻¹' inwardDomain F' (star η) r
  let f := Quantitative.transportedPhysical (full F η) pref ψ reg
  let g := Quantitative.transportedPhysical (full F' (star η)) pref' ψ' reg'
  let c := indicatorConstant * ‖deriv (fun z => C z+B z) z₀ / B z₀‖
  change physicalJetGrowth g E (conj z₀)
    (indicatorConstant * ‖deriv (fun z => C' z+B' z) (conj z₀) / B' (conj z₀)‖) at H
  have hBp : B' (conj z₀) = conj (B z₀) := by simp [B']
  rw [hder, hBp, ← map_div₀, norm_conj] at H
  obtain ⟨_, _, _, _, _, _, _, _, _, β, hβ, hmargin⟩ := hF
  have hpos : 0 < (B z₀).im := by rw [hB₀]; exact hβ.trans_le (hmargin _ hη)
  have hBn : B z₀ ≠ 0 := by rintro h; rw [h, zero_im] at hpos; exact hpos.false
  have hc : 0 < c := mul_pos (show 0 < indicatorConstant by unfold indicatorConstant; positivity)
    (norm_pos_iff.mpr (div_ne_zero hd hBn))
  obtain ⟨hψ, _, _⟩ := nonramified_coordinate hB hC hBn hsum
  have hDE (z : ℂ) : z ∈ D ↔ conj z ∈ E := by
    change ψ z ∈ lowerNegativeDomain F η r ↔ ψ' (conj z) ∈ inwardDomain F' (star η) r
    rw [coord, conj_conj]
    exact lower_inward_reflect F η r (ψ z)
  have hopen : ∀ᶠ z in 𝓝 z₀, z ∈ D → D ∈ 𝓝 z := by
    filter_upwards [hψ.eventually_analyticAt, hB.eventually_analyticAt, hchart.eventually_nhds]
      with z hz hBz heq hzD
    have hcont : ContinuousAt (fun w => (B w * ψ w).im) z :=
      continuous_im.continuousAt.comp (hBz.continuousAt.mul hz.continuousAt)
    have hi : (B z * ψ z).im < 0 := heq.self_of_nhds.symm ▸ hzD.2
    have hn := hz.continuousAt.eventually (Metric.isOpen_ball.mem_nhds
      (show ψ z ∈ Metric.ball (0 : ℂ) r from mem_ball_zero_iff.mpr hzD.1))
    filter_upwards [hn, hcont.eventually (Iio_mem_nhds hi), heq] with w hw hwi hwB
    exact ⟨mem_ball_zero_iff.mp hw, hwB ▸ hwi⟩
  have heq : f =ᶠ[𝓝[D] z₀] (conj ∘ g ∘ conj) := by
    have near : ∀ᶠ z in 𝓝 z₀, 0 < (B z).im :=
      (continuous_im.continuousAt.comp hB.continuousAt).eventually (Ioi_mem_nhds hpos)
    filter_upwards [hchart.filter_mono nhdsWithin_le_nhds, near.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin (s := D)] with z hz hb hzD
    have raw := raw_full_reflect F η (t := ψ z) (hz ▸ hb) hzD.2
    change pref z * full F η (ψ z) + reg z =
      conj (pref' (conj z) * full F' (star η) (ψ' (conj z)) + reg' (conj z))
    simp only [coord, pref', reg', Function.comp_apply, conj_conj, map_add, map_mul]
    rw [raw]
  have result := reflected_physical_growth hc rfl hDE hopen heq H
  exact ⟨r, hr₀, result.1, result.2.1⟩

end LinIsing.UISDC.Orientation
