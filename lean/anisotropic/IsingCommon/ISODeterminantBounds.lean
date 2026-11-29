import IsingCommon.ISOAngularRows
import IsingCommon.ISOTranslate
import IsingCommon.ManuscriptHadamard

/-! Both row-Hadamard bounds applied directly to the physical determinant
identity, a.e. on the very same translated disk (ISO 157–177). -/
namespace LinIsing.ISO

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology BigOperators

theorem ae_translated_angular_gap {n : ℕ} (q : Fin n → ℂ) :
    ∀ᵐ t ∂(volume : Measure ℂ), ∀ i j, 1-anglePoint (q i+t)*anglePoint (q j+t) ≠ 0 := by
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro j
  have ht := (countable_range (angularPole (q i+q j))).ae_notMem (volume : Measure ℂ)
  filter_upwards [ht] with t h tzero
  rw [translated_gap,angularGap_zero_iff] at tzero
  exact h (by obtain ⟨k,hk⟩ := tzero; exact ⟨k,hk.symm⟩)

theorem root_det_bound {n : ℕ} (v : Fin n → ℂ) {M g : ℝ} (hM : 0 ≤ M) (hg : 0<g)
    (hv : ∀ i, ‖v i‖ ≤ M) (hgap : ∀ i j, g ≤ ‖1-v i*v j‖) :
    ‖(cauchyRow v).det‖ ≤ ((1+2*M/g)*Real.sqrt n)^n := by
  let K := 1+2*M/g
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hentry (i j : Fin n) : ‖cauchyRow v i j‖ ≤ K := by
    unfold cauchyRow pairH
    calc
      _ ≤ ‖(1:ℂ)‖+‖(v i-v j)/(1-v i*v j)‖ := norm_add_le _ _
      _ = 1+‖v i-v j‖/‖1-v i*v j‖ := by rw [norm_one,norm_div]
      _ ≤ _ := by
        apply add_le_add_right
        apply div_le_div₀ (by positivity) _ hg (hgap i j)
        exact (norm_sub_le _ _).trans (by linarith [hv i,hv j])
  exact (LinIsing.ManuscriptHadamard.row_bound_by_entry (cauchyRow v) (fun _ => K) (fun _ => hK) hentry).trans_eq
    (by simp [K,mul_pow,mul_comm])

theorem physical_det_row_bound {n : ℕ} (E : ℂ) (q v : Fin n → ℂ) (t : ℂ)
    {M g : ℝ} (hM : 0 ≤ M) (hg : 0<g)
    (hv : ∀ i, ‖v i‖ ≤ M) (hgap : ∀ i j, g ≤ ‖1-v i*v j‖)
    (hdisp : ∀ i, solvesDispersion (E-Complex.cos (q i+t)) (v i))
    (hz : ∀ i j, 1-anglePoint (q i+t)*anglePoint (q j+t) ≠ 0) :
    ‖actualPairs v (fun i => q i+t)‖^2 ≤ ((1+2*M/g)*Real.sqrt n)^n * ∏ i, angularRowNorm q i t := by
  have hid := physical_determinant_identity E (fun i => q i+t) v hdisp
    (fun i j => norm_pos_iff.mp (hg.trans_le (hgap i j))) hz
  have ha := LinIsing.ManuscriptHadamard.row_hadamard (cauchyRow (fun i => anglePoint (q i+t)))
  have hb := root_det_bound v hM hg hv hgap
  rw [←norm_pow,hid,norm_mul,mul_comm]
  exact mul_le_mul hb ha (norm_nonneg _) (by positivity)

theorem log_row_product {n : ℕ} (v : ℂ) (B : ℝ) (R : Fin n → ℝ)
    (hB : 1 ≤ B) (hR : ∀ i, 1 ≤ R i) (hv : ‖v‖^2 ≤ B^n*∏ i,R i) :
    2*Real.log (max 1 ‖v‖) ≤ n*Real.log B+∑ i,Real.log (R i) := by
  have hBp := zero_lt_one.trans_le hB
  have hRp (i) := zero_lt_one.trans_le (hR i)
  have hprod : 1 ≤ ∏ i, R i := Finset.one_le_prod₀ fun i _ => hR i
  have hright : 1 ≤ B^n*∏ i,R i := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) hprod
  have hleft : (max 1 ‖v‖)^2 ≤ B^n*∏ i,R i := by
    by_cases h : ‖v‖ ≤ 1
    · simpa [max_eq_left h] using hright
    · simpa [max_eq_right (le_of_not_ge h)] using hv
  have h := Real.log_le_log (by positivity) hleft
  rw [Real.log_pow,Real.log_mul (pow_pos hBp _).ne' (Finset.prod_pos (fun i _ => hRp i)).ne',
    Real.log_pow,Real.log_prod (fun i _ => (hRp i).ne')] at h
  simpa using h

end
end LinIsing.ISO
