import IsingCommon.ISOPoleArea
import IsingCommon.ISOCauchy

/-! ISO 164–174. The Lebesgue area means below are those of the actual
angular determinant entries, including a translated simple pole. -/
namespace LinIsing.ISO

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology BigOperators

private theorem integrableOn_of_nonneg_dom {r : ℝ} {f g : ℂ → ℝ} (hf : Measurable f)
    (hpos : ∀ t, 0 ≤ f t) (hg : IntegrableOn g (ball 0 r) volume)
    (hle : ∀ t ∈ ball 0 r, f t ≤ g t) : IntegrableOn f (ball 0 r) volume := by
  apply hg.mono' hf.aestronglyMeasurable
  rw [ae_restrict_iff' measurableSet_ball]
  exact Eventually.of_forall fun t ht => by simpa [Real.norm_eq_abs,abs_of_nonneg (hpos t)] using hle t ht

theorem angularGap_inverse_area (M : ℝ) {r : ℝ} (hr : 0 < r) (hπ : r < Real.pi/8) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℂ, ‖a‖ ≤ M →
      IntegrableOn (fun t => ‖(angularGap a t)⁻¹‖) (ball 0 r) volume ∧
      (∫ t in ball (0 : ℂ) r, ‖(angularGap a t)⁻¹‖) ≤ C := by
  obtain ⟨B,hB,near⟩ := near_angular_pole_bound hπ
  obtain ⟨D,hD,away⟩ := away_angular_pole_bound M hr
  let V := (volume : Measure ℂ).real (ball 0 r)
  refine ⟨max (B*(6*Real.pi*r)) (V*D), (by positivity : 0 < B*(6*Real.pi*r)).trans_le (le_max_left _ _),?_⟩
  intro a ha
  have hm : Measurable (fun t => ‖(angularGap a t)⁻¹‖) := by unfold angularGap; fun_prop
  by_cases hp : ∃ k : ℤ, ‖angularPole a k‖ < 2*r
  · obtain ⟨k,hk⟩ := hp
    let w := angularPole a k
    have hgap : angularGap a w=0 := (angularGap_zero_iff _ _).mpr ⟨k,rfl⟩
    obtain ⟨hi,hv⟩ := pole_in_double_disk_area hr hk
    have hg := hi.const_mul B
    have hle (t : ℂ) (ht : t ∈ ball 0 r) : ‖(angularGap a t)⁻¹‖ ≤ B*‖t-w‖⁻¹ :=
      near hgap hk (by simpa using ht)
    have hf := integrableOn_of_nonneg_dom hm (fun _ => norm_nonneg _) hg hle
    refine ⟨hf, (setIntegral_mono_on hf hg measurableSet_ball hle).trans ?_⟩
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hv hB.le).trans (le_max_left _ _)
  · push Not at hp
    have hg : IntegrableOn (fun _ : ℂ => D) (ball 0 r) volume := integrableOn_const (measure_ball_lt_top.ne)
    have hle (t : ℂ) (ht : t ∈ ball 0 r) : ‖(angularGap a t)⁻¹‖ ≤ D :=
      away ha hp (by simpa using (ball_subset_closedBall ht))
    have hf := integrableOn_of_nonneg_dom hm (fun _ => norm_nonneg _) hg hle
    refine ⟨hf, (setIntegral_mono_on hf hg measurableSet_ball hle).trans ?_⟩
    rw [setIntegral_const,smul_eq_mul]
    exact le_max_right _ _

def angularEntry (a b t : ℂ) : ℂ := 1+pairH (anglePoint (a+t)) (anglePoint (b+t))

theorem translated_gap (a b t : ℂ) :
    1-anglePoint (a+t)*anglePoint (b+t)=angularGap (a+b) t := by
  unfold anglePoint angularGap
  rw [← Complex.exp_add]
  ring_nf

private theorem translated_angle_bound {M r : ℝ} {a t : ℂ} (ha : ‖a‖ ≤ M) (ht : ‖t‖ ≤ r) :
    ‖anglePoint (a+t)‖ ≤ Real.exp (M+r) := by
  unfold anglePoint
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ ‖(a+t)*Complex.I‖ := Complex.re_le_norm _
    _ = ‖a+t‖ := by simp
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add ha ht)

theorem angularEntry_area (M : ℝ) {r : ℝ} (hr : 0 < r) (hπ : r < Real.pi/8) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℂ, ‖a‖ ≤ M → ‖b‖ ≤ M →
      IntegrableOn (fun t => ‖angularEntry a b t‖) (ball 0 r) volume ∧
      (∫ t in ball (0 : ℂ) r, ‖angularEntry a b t‖) ≤ C := by
  obtain ⟨D,hD,harea⟩ := angularGap_inverse_area (M+M) hr hπ
  let V := (volume : Measure ℂ).real (ball 0 r)
  let B := 2*Real.exp (M+r)
  have hB : 0 < B := by dsimp [B]; positivity
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨V+B*D,by positivity,?_⟩
  intro a b ha hb
  obtain ⟨hi,hv⟩ := harea (a+b) ((norm_add_le a b).trans (add_le_add ha hb))
  have h1 : IntegrableOn (fun _ : ℂ => (1 : ℝ)) (ball 0 r) volume := integrableOn_const measure_ball_lt_top.ne
  have hg := h1.add (hi.const_mul B)
  have hm : Measurable (fun t => ‖angularEntry a b t‖) := by unfold angularEntry pairH anglePoint; fun_prop
  have hle (t : ℂ) (ht : t ∈ ball 0 r) : ‖angularEntry a b t‖ ≤ 1+B*‖(angularGap (a+b) t)⁻¹‖ := by
    have ht' : ‖t‖ ≤ r := by simpa using (ball_subset_closedBall ht)
    unfold angularEntry pairH
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖(anglePoint (a+t)-anglePoint (b+t))/(1-anglePoint (a+t)*anglePoint (b+t))‖ := norm_add_le _ _
      _ = 1+‖anglePoint (a+t)-anglePoint (b+t)‖*‖(angularGap (a+b) t)⁻¹‖ := by rw [div_eq_mul_inv,norm_mul,translated_gap,norm_one]
      _ ≤ _ := by
        apply add_le_add_right
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact (norm_sub_le _ _).trans (by dsimp [B]; linarith [translated_angle_bound ha ht',translated_angle_bound hb ht'])
  have hf := integrableOn_of_nonneg_dom hm (fun _ => norm_nonneg _) hg hle
  refine ⟨hf,(setIntegral_mono_on hf hg measurableSet_ball hle).trans ?_⟩
  change (∫ t in ball (0 : ℂ) r, 1+B*‖(angularGap (a+b) t)⁻¹‖) ≤ V+B*D
  rw [integral_add h1 (hi.const_mul B),setIntegral_const,smul_eq_mul,mul_one,integral_const_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hv hB.le) _

def angularRowNorm {n : ℕ} (q : Fin n → ℂ) (i : Fin n) (t : ℂ) : ℝ :=
  Real.sqrt (∑ j, ‖angularEntry (q i) (q j) t‖^2)

theorem angularRowNorm_measurable {n : ℕ} (q : Fin n → ℂ) (i : Fin n) : Measurable (angularRowNorm q i) := by
  unfold angularRowNorm angularEntry pairH anglePoint
  fun_prop

theorem angularRowNorm_ge_one {n : ℕ} (q : Fin n → ℂ) (i : Fin n) (t : ℂ) : 1 ≤ angularRowNorm q i t := by
  apply Real.le_sqrt_of_sq_le
  have h := Finset.single_le_sum (s:=Finset.univ) (f:=fun j => ‖angularEntry (q i) (q j) t‖^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  simpa [angularEntry,pairH] using h

theorem angularRowNorm_area (M : ℝ) {r : ℝ} (hr : 0 < r) (hπ : r < Real.pi/8) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (q : Fin n → ℂ), (∀ j, ‖q j‖ ≤ M) → ∀ i,
      IntegrableOn (angularRowNorm q i) (ball 0 r) volume ∧
      (∫ t in ball (0 : ℂ) r, angularRowNorm q i t) ≤ C*n := by
  obtain ⟨C,hC,hentry⟩ := angularEntry_area M hr hπ
  refine ⟨C,hC,?_⟩
  intro n q hq i
  let f := fun (j : Fin n) (t : ℂ) => ‖angularEntry (q i) (q j) t‖
  have hi (j : Fin n) : IntegrableOn (f j) (ball 0 r) volume := (hentry _ _ (hq i) (hq j)).1
  have hg : IntegrableOn (fun t => ∑ j, f j t) (ball 0 r) volume := integrable_finsetSum _ (fun j _ => hi j)
  have hle (t : ℂ) : angularRowNorm q i t ≤ ∑ j, f j t := by
    unfold angularRowNorm
    exact (Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _))).trans_eq (Real.sqrt_sq (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  have hf := integrableOn_of_nonneg_dom (angularRowNorm_measurable q i) (fun _ => Real.sqrt_nonneg _) hg (fun t _ => hle t)
  refine ⟨hf,(setIntegral_mono_on hf hg measurableSet_ball (fun t _ => hle t)).trans ?_⟩
  rw [integral_finsetSum _ (fun j _ => hi j)]
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => (hentry _ _ (hq i) (hq j)).2)).trans_eq (by simp [mul_comm])

end
end LinIsing.ISO
