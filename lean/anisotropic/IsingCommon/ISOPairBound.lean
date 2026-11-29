import IsingCommon.ISOContracts
import IsingCommon.ISODeterminantBounds
import IsingCommon.ISODiskSubmean
import IsingCommon.ISOAreaJensen

/-! The complete common-contour lemma, ISO 140–183. All estimates concern
the actual canceled product and the two Cauchy determinants obtained from
the paper's cleared two-family identity. -/
namespace LinIsing.ISO

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology BigOperators

private theorem integrate_physical_row_bounds {n : ℕ} {r B C : ℝ} (q : Fin n → ℂ) (f : ℂ → ℂ)
    (hr : 0<r) (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) (h0 : f 0≠0)
    (hpoint : ∀ᵐ t ∂(volume : Measure ℂ).restrict (ball 0 r),
      2*logEnvelope f t ≤ n*Real.log B+∑ i,Real.log (angularRowNorm q i t))
    (hrows : ∀ i, IntegrableOn (fun t => Real.log (angularRowNorm q i t)) (ball 0 r) volume ∧
      (∫ t in ball (0:ℂ) r, Real.log (angularRowNorm q i t)) ≤
        (volume : Measure ℂ).real (ball 0 r) * Real.log (C*n)) :
    2*Real.log ‖f 0‖ ≤ n*Real.log B+n*Real.log (C*n) := by
  let V := (volume : Measure ℂ).real (ball 0 r)
  have hV : 0<V := disk_area_pos hr
  have hsub := analytic_disk_submean hf h0
  have henv : IntegrableOn (logEnvelope f) (ball 0 r) volume :=
    ((logEnvelope_continuousOn hf.continuousOn).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hconst : IntegrableOn (fun _ : ℂ => (n:ℝ)*Real.log B) (ball 0 r) volume := integrableOn_const measure_ball_lt_top.ne
  have hsum : IntegrableOn (fun t => ∑ i,Real.log (angularRowNorm q i t)) (ball 0 r) volume :=
    integrable_finsetSum _ (fun i _ => (hrows i).1)
  have hh := integral_mono_ae (henv.const_mul 2) (hconst.add hsum) hpoint
  change (∫ t in ball (0:ℂ) r, 2*logEnvelope f t) ≤
    ∫ t in ball (0:ℂ) r, (n:ℝ)*Real.log B+∑ i,Real.log (angularRowNorm q i t) at hh
  rw [integral_const_mul,integral_add hconst hsum,setIntegral_const,smul_eq_mul,
      integral_finsetSum _ (fun i _ => (hrows i).1)] at hh
  have hsum' : (∑ i, ∫ t in ball (0:ℂ) r, Real.log (angularRowNorm q i t)) ≤ n*(V*Real.log (C*n)) :=
    (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (hrows i).2)).trans_eq (by simp [V])
  apply le_of_mul_le_mul_left _ hV
  calc
    V*(2*Real.log ‖f 0‖) = 2*(V*Real.log ‖f 0‖) := by ring
    _ ≤ 2*∫ t in ball (0:ℂ) r, logEnvelope f t := mul_le_mul_of_nonneg_left hsub (by norm_num)
    _ ≤ V*(n*Real.log B)+∑ i, ∫ t in ball (0:ℂ) r, Real.log (angularRowNorm q i t) := hh
    _ ≤ V*(n*Real.log B)+n*(V*Real.log (C*n)) := add_le_add_right hsum' _
    _ = _ := by ring

private theorem pair_exponent {n : ℕ} {L K C : ℝ} (hn : 0 < (n:ℝ)) (hL : 0<L)
    (hK : 0<K) (hC : 0<C)
    (h : 2*Real.log L ≤ n*Real.log (K*Real.sqrt n)+n*Real.log (C*n)) :
    L ≤ (Real.sqrt (K*C)*(n:ℝ)^(3/4:ℝ))^n := by
  have hs : 0 < Real.sqrt (K*C) := Real.sqrt_pos.mpr (mul_pos hK hC)
  have he : 2*Real.log ((Real.sqrt (K*C)*(n:ℝ)^(3/4:ℝ))^n) =
      n*Real.log (K*Real.sqrt n)+n*Real.log (C*n) := by
    rw [Real.log_pow,Real.log_mul hs.ne' (Real.rpow_pos_of_pos hn _).ne',Real.log_rpow hn,
      Real.log_sqrt (mul_nonneg hK.le hC.le),Real.log_mul hK.ne' hC.ne',
      Real.log_mul hK.ne' (Real.sqrt_pos.mpr hn).ne',Real.log_sqrt hn.le,Real.log_mul hC.ne' hn.ne']
    ring
  apply (Real.log_le_log_iff hL (pow_pos (mul_pos hs (Real.rpow_pos_of_pos hn _)) _)).mp
  linarith

theorem physical_pair_bound : PairBoundContract := by
  intro P inst K U E u hK hU hKU hcont hphysical d hd hgap
  obtain ⟨r,M,hr,hπ,hM,hT⟩ := compact_common_translation u hK hU hKU hcont hd hgap
  let g := d/2
  let K₀ := 1+2*M/g
  have hg : 0<g := half_pos hd
  have hK₀ : 1 ≤ K₀ := by dsimp [K₀]; linarith [div_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) hM.le) hg.le]
  have hKpos := zero_lt_one.trans_le hK₀
  obtain ⟨C,hC,hRJ⟩ := angular_row_log_mean M hr hπ
  refine ⟨Real.sqrt (K₀*C),Real.sqrt_pos.mpr (mul_pos hKpos hC),?_⟩
  intro n p q hq
  by_cases hn0 : n=0
  · subst n
    simp [actualPairs,pairProduct]
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
  let f := fun t : ℂ => actualPairs (fun i => u p (q i+t)) (fun i => q i+t)
  have htube (t : ℂ) (ht : ‖t‖<2*r) (i j : Fin n) := hT p (q i) (q j) (hq i) (hq j) t ht
  have hf : AnalyticOnNhd ℂ f (closedBall 0 r) := by
    intro t ht
    have htn : ‖t‖<2*r := by
      have h' : ‖t‖≤r := by simpa using ht
      linarith
    exact translated_pairs_analytic q (fun i => (hphysical p _ (htube t htn i i).1).1)
      (fun i j => norm_pos_iff.mp (hg.trans (htube t htn i j).2.2.2))
  have hzero : f 0=actualPairs (fun i => u p (q i)) q := by simp [f]
  by_cases h0 : f 0=0
  · rw [←hzero,h0,norm_zero]
    positivity
  have hqM (i : Fin n) : ‖q i‖ ≤ M := (htube 0 (by simpa using (show 0<2*r by positivity)) i i).2.1
  have hj := hRJ n q hqM
  have hpoint : ∀ᵐ t ∂(volume : Measure ℂ).restrict (ball 0 r),
      2*logEnvelope f t ≤ n*Real.log (K₀*Real.sqrt n)+∑ i,Real.log (angularRowNorm q i t) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_ball : MeasurableSet (ball (0:ℂ) r)),
      ae_restrict_of_ae (s:=ball (0:ℂ) r) (ae_translated_angular_gap q)] with t ht hz
    have htn : ‖t‖<2*r := by
      have h' : ‖t‖<r := by simpa using ht
      linarith
    have hD := physical_det_row_bound (E p) q (fun i => u p (q i+t)) t hM.le hg
      (fun i => (htube t htn i i).2.2.1) (fun i j => (htube t htn i j).2.2.2.le)
      (fun i => (hphysical p _ (htube t htn i i).1).2) hz
    have hB : 1 ≤ K₀*Real.sqrt (n:ℝ) :=
      one_le_mul_of_one_le_of_one_le hK₀ (Real.one_le_sqrt.mpr (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0))
    exact log_row_product (f t) (K₀*Real.sqrt n) (fun i => angularRowNorm q i t) hB
      (fun i => angularRowNorm_ge_one q i t) hD
  have hfinal := pair_exponent hn (norm_pos_iff.mpr h0) hKpos hC
    (integrate_physical_row_bounds q f hr hf h0 hpoint hj)
  rwa [hzero] at hfinal

end
end LinIsing.ISO
