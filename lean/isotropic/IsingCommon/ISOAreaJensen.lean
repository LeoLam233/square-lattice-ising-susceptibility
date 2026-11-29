import IsingCommon.ISOAngularRows

/-! The normalized-area, rowwise Jensen inequality of ISO 176–181.
The Euclidean row contains its diagonal one and is area integrable even
when another entry has a pole inside the translating disk. -/
namespace LinIsing.ISO

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology BigOperators

theorem disk_area_pos {r : ℝ} (hr : 0 < r) : 0 < (volume : Measure ℂ).real (ball 0 r) :=
  ENNReal.toReal_pos (measure_ball_pos _ _ hr).ne' measure_ball_lt_top.ne

theorem disk_row_jensen {f : ℂ → ℝ} {r : ℝ} (hr : 0 < r) (hm : Measurable f)
    (hi : IntegrableOn f (ball 0 r) volume) (h1 : ∀ z, 1 ≤ f z) :
    let V := (volume : Measure ℂ).real (ball 0 r)
    IntegrableOn (fun z => Real.log (f z)) (ball 0 r) volume ∧
    (∫ z in ball 0 r, Real.log (f z)) ≤ V * Real.log ((∫ z in ball 0 r, f z)/V) := by
  let B := ball (0 : ℂ) r
  let V := (volume : Measure ℂ).real B
  let A := ∫ z in B, f z
  let m := A/V
  have hV : 0<V := disk_area_pos hr
  have hc (c : ℝ) : IntegrableOn (fun _ : ℂ => c) B volume := integrableOn_const measure_ball_lt_top.ne
  have hA : V ≤ A := by
    have h := setIntegral_mono_on (hc 1) hi measurableSet_ball (fun z _ => h1 z)
    simpa [V,A,B] using h
  have hmpos : 0<m := div_pos (hV.trans_le hA) hV
  have hlog : IntegrableOn (fun z => Real.log (f z)) B volume := by
    apply hi.mono' hm.log.aestronglyMeasurable
    exact Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg (h1 z))]
      exact (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le (h1 z))).trans (by linarith)
  have hle (z : ℂ) : Real.log (f z) ≤ Real.log m + f z/m - 1 := by
    have hfpos := zero_lt_one.trans_le (h1 z)
    have h := Real.log_le_sub_one_of_pos (div_pos hfpos hmpos)
    rw [Real.log_div hfpos.ne' hmpos.ne'] at h
    linarith
  have hboth := ((hc (Real.log m)).add (hi.div_const m)).sub (hc 1)
  have hh := setIntegral_mono_on hlog hboth measurableSet_ball (fun z _ => hle z)
  change (∫ z in B, Real.log (f z)) ≤ ∫ z in B, Real.log m + f z/m - 1 at hh
  have hs : IntegrableOn (fun z => Real.log m + f z/m) B volume := (hc _).add (hi.div_const m)
  rw [integral_sub hs (hc 1),integral_add (hc _) (hi.div_const _),
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,mul_one,integral_div] at hh
  have he : A/m=V := by dsimp [m]; field_simp [(hV.trans_le hA).ne',hV.ne']
  change (∫ z in B, Real.log (f z)) ≤ V*Real.log m + A/m - V at hh
  rw [he,add_sub_cancel_right] at hh
  exact ⟨hlog,hh⟩

theorem angular_row_log_mean (M : ℝ) {r : ℝ} (hr : 0<r) (hπ : r<Real.pi/8) :
    ∃ C : ℝ, 0<C ∧ ∀ (n : ℕ) (q : Fin n → ℂ), (∀ j, ‖q j‖≤M) → ∀ i,
      IntegrableOn (fun t => Real.log (angularRowNorm q i t)) (ball 0 r) volume ∧
      (∫ t in ball (0 : ℂ) r, Real.log (angularRowNorm q i t)) ≤
        (volume : Measure ℂ).real (ball 0 r)*Real.log (C*n) := by
  let V := (volume : Measure ℂ).real (ball 0 r)
  have hV : 0<V := disk_area_pos hr
  obtain ⟨D,hD,hR⟩ := angularRowNorm_area M hr hπ
  refine ⟨D/V,div_pos hD hV,?_⟩
  intro n q hq i
  obtain ⟨hi,hint⟩ := hR n q hq i
  obtain ⟨hlog,hJ⟩ := disk_row_jensen hr (angularRowNorm_measurable q i) hi (angularRowNorm_ge_one q i)
  refine ⟨hlog,hJ.trans (mul_le_mul_of_nonneg_left (Real.log_le_log ?_ ?_) hV.le)⟩
  · apply div_pos _ hV
    have h1 : IntegrableOn (fun _ : ℂ => (1:ℝ)) (ball 0 r) volume := integrableOn_const measure_ball_lt_top.ne
    have h := setIntegral_mono_on h1 hi measurableSet_ball (fun t _ => angularRowNorm_ge_one q i t)
    exact hV.trans_le (by simpa [V] using h)
  · exact (div_le_div_of_nonneg_right hint hV.le).trans_eq (by ring)

end
end LinIsing.ISO
