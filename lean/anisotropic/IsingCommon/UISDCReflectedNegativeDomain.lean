import IsingCommon.UISDCReflectedNegativeJets
import IsingCommon.UISDCSelectedCurves

/-! Reflection on the whole physical side in the original normalized transverse
coordinate. The coefficient identities use the actual angular integrals and
the conjugate logarithm sheet on the reflected parameter polydisk. -/
noncomputable section
namespace LinIsing.UISDC.Orientation
open Set Filter Complex Negative
open scoped Topology ComplexConjugate

theorem lower_inward_reflect {d : ℕ} (F : Family d) (η : Fin d → ℂ) (r : ℝ) (t : ℂ) :
    t ∈ lowerNegativeDomain F η r ↔ conj t ∈ inwardDomain (reflectedNegative F) (star η) r := by
  change (‖t‖ < r ∧ (F.chart t η * t).im < 0) ↔
    (‖conj t‖ < r ∧ 0 < (conj (F.chart (conj (conj t)) (star (star η))) * conj t).im)
  simp only [conj_conj, star_star, ← map_mul, conj_im, neg_pos, norm_conj]

theorem lower_negative_domain_open {d : ℕ} {F : Family d} (hF : lowerNegativeAdmissible F)
    {η : Fin d → ℂ} (hη : η ∈ parameterSet F) {r : ℝ} (hR : r ≤ F.radius) :
    IsOpen (lowerNegativeDomain F η r) := by
  have hc : ContinuousOn (fun t : ℂ => (F.chart t η * t).im) (Metric.ball 0 r) := by
    intro t ht
    have ht' := lower_chart_at F hF hη (Metric.ball_subset_ball hR ht)
    exact (continuous_im.continuousAt.comp (ht'.continuousAt.mul continuousAt_id)).continuousWithinAt
  have hopen := hc.isOpen_inter_preimage Metric.isOpen_ball (isOpen_Iio (a := (0 : ℝ)))
  convert hopen using 1
  ext t
  simp [lowerNegativeDomain, Metric.mem_ball, dist_zero_right]

/-- For a compact family a single radius works for the entire opposite physical
side, its absolute odd-particle sums, inward rays, normalized jets and the
componentwise obstruction at zero. -/
theorem lower_negative_domain {d : ℕ} (F : Family d) (hF : lowerNegativeAdmissible F)
    {K : Set (Fin d → ℂ)} (hK : IsCompact K) (hsub : K ⊆ parameterSet F) :
    ∃ r : ℝ, 0 < r ∧ r ≤ F.radius ∧ ∀ η ∈ K,
      DifferentiableOn ℂ (full F η) (lowerNegativeDomain F η r) ∧
      (∀ t ∈ lowerNegativeDomain F η r, Summable (fun m : ℕ =>
        ‖Angular.negativeCoefficient (2*m+1) (phase F) (fun z => F.chart z η)
          (fun z => chosenLog F.logSheet (F.chart z η)) t‖)) ∧
      (∀ᶠ ε : ℝ in 𝓝[>] 0, -(ε:ℂ) ∈ lowerNegativeDomain F η r) ∧
      (∀ j, Tendsto (jetAtRadius F η j) (𝓝[>] (0:ℝ)) (𝓝 (boundaryJet F η j))) ∧
      ¬ExtendsOnComponent (full F η) (lowerNegativeDomain F η r) 0 := by
  let F' := reflectedNegative F
  let K' := star '' K
  have hF' : Admissible F' := reflected_admissible F hF
  have hK' : IsCompact K' := hK.image continuous_star
  have hsub' : K' ⊆ parameterSet F' := by
    rintro _ ⟨η, hη, rfl⟩
    exact (reflected_parameter F _).mpr (by simpa only [star_star] using hsub hη)
  obtain ⟨R, hR, hRF, hcanonical⟩ := physical_inward_holomorphy hF' hK' hsub'
  obtain ⟨β, hβ, δ, hδ, hmargin⟩ := compact_chart_imaginary_margin hF' hK' hsub'
  let r := min R δ
  have hr : 0 < r := lt_min hR hδ
  have hr₀ : r ≤ F.radius := (min_le_left R δ).trans hRF
  refine ⟨r, hr, hr₀, ?_⟩
  intro η hη
  have hη' : star η ∈ K' := ⟨η, hη, rfl⟩
  let D := lowerNegativeDomain F η r
  let D' := inwardDomain F' (star η) r
  have hpre : conj ⁻¹' D = D' := by
    ext t
    simpa only [D, D', F', mem_preimage, conj_conj] using lower_inward_reflect F η r (conj t)
  have hopen : IsOpen D' := hpre ▸ (lower_negative_domain_open hF (hsub hη) hr₀).preimage continuous_conj
  have hlarge : D' ⊆ inwardDomain F' (star η) R :=
    fun _ ht => ⟨ht.1.trans_le (min_le_left R δ), ht.2⟩
  have hpositive (t : ℂ) (ht : t ∈ D) : 0 < (F.chart t η).im := by
    have ht' : conj t ∈ Metric.ball 0 δ := by
      rw [Metric.mem_ball, dist_zero_right, norm_conj]
      exact ht.1.trans_le (min_le_right R δ)
    have hm := hmargin (star η) hη' (conj t) ht'
    change (conj (F.chart (conj (conj t)) (star (star η)))).im ≤ -β at hm
    simp only [conj_conj, star_star, conj_im, neg_le_neg_iff] at hm
    exact lt_of_lt_of_le hβ hm
  have hfull : EqOn (full F η) (conj ∘ full F' (star η) ∘ conj) D :=
    fun t ht => raw_full_reflect F η (hpositive t ht) ht.2
  obtain ⟨hd, hs, hray, _⟩ := hcanonical (star η) hη'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply DifferentiableOn.congr _ hfull
    intro t ht
    have ht' := (lower_inward_reflect F η r t).mp ht
    exact (differentiableAt_conj_conj_iff.mpr
      ((hd.mono hlarge).differentiableAt (hopen.mem_nhds ht'))).differentiableWithinAt
  · intro t ht
    have ht' := (lower_inward_reflect F η r t).mp ht
    apply (hs (conj t) (hlarge ht')).congr
    intro m
    rw [raw_coefficient_reflect F η (2*m+1) (hpositive t ht) ht.2, norm_conj]
  · filter_upwards [hray, self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with ε hε hpos hsmall
    apply (lower_inward_reflect F η r _).mpr
    rw [map_neg, conj_ofReal]
    refine ⟨?_, hε.2⟩
    have hpos' : 0 < ε := hpos
    have hsmall' : ε < r := hsmall
    simpa only [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos'] using hsmall'
  · intro j
    obtain ⟨hl, he⟩ := lower_actual_jets F hF (hsub hη) j
    rwa [he]
  · intro hext
    have transported := PhysicalBoundary.reflected_extension (D := D) (f := full F η) (t := 0) hext
    rw [hpre, map_zero] at transported
    apply physical_no_component_extension hF' (hsub' hη') hr
    apply PhysicalBoundary.extends_of_eqOn _ transported
    intro z hz
    have hc : conj z ∈ D := by
      change z ∈ conj ⁻¹' D
      rwa [hpre]
    change conj (full F η (conj z)) = full F' (star η) z
    rw [hfull hc]
    simp only [Function.comp_apply, conj_conj]

end LinIsing.UISDC.Orientation
