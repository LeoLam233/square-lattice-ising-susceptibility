import IsingCommon.UISDCLocalSaddle

/-! Lines 2568–2604 on the actual prescribed particles n=p(2k+1).
The same J(k), rounded from the unique saddle in the manuscript window,
is used in the root estimate, logarithmic scale and membership in the retained window. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Filter Set BoundaryJets.NegativeEdge
open scoped Topology

/-- The selected particle variable goes through *every* positive odd multiple of its denominator. -/
theorem resonantParticle_tendsto {p : ℕ} (hp : 0<p) : Tendsto (resonantParticle p) atTop atTop := by
  apply tendsto_atTop_mono (f:=id) _ tendsto_id
  intro k
  change k ≤ p*(2*k+1)
  have hle : 1*(2*k+1)≤p*(2*k+1) := Nat.mul_le_mul_right (2*k+1) hp
  rw [Nat.one_mul] at hle
  exact (by omega : k≤2*k+1).trans hle

private theorem selected_log_scale (c : ℝ) :
    Tendsto (fun n : ℕ => Real.log (nearestSaddleOrder c n)/Real.log n) atTop (𝓝 2) := by
  let J := nearestSaddleOrder c
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL := Real.tendsto_log_atTop.comp hn
  have hli : Tendsto (fun n : ℕ => (Real.log n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hL
  have hll : Tendsto (fun n : ℕ => Real.log (Real.log n)/Real.log n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL
  have hU := nearestSaddleOrder_logarithmic_scale c
  have hlog := (Real.continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp hU
  have htotal : Tendsto (fun n : ℕ => Real.log ((J n:ℝ)/((n:ℝ)^2*Real.log n))*(Real.log n)⁻¹+
      (2+Real.log (Real.log n)/Real.log n)) atTop (𝓝 2) := by
    simpa only [Real.log_one,zero_mul,add_zero,zero_add,Function.comp_apply] using
      (hlog.mul hli).add (hll.const_add 2)
  apply htotal.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ), (nearestSaddleOrder_tendsto c).eventually_ge_atTop 1] with n hn2 hJ
  have hn0 : (0:ℝ)<n := by positivity
  have hJ0 : (0:ℝ)<J n := by exact_mod_cast hJ
  have hl : 0<Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast hn2)
  rw [Real.log_div hJ0.ne' (mul_pos (sq_pos_of_pos hn0) hl).ne', Real.log_mul (sq_pos_of_pos hn0).ne' hl.ne', Real.log_pow]
  change _ = Real.log (J n:ℝ)/_
  push_cast
  field_simp
  ring

/-- With this same nearest integer, (j/log j)/n² → 1/2; in particular it
is a strict interior point of the actual retained middle regime. -/
theorem saddle_middle_ratio (c : ℝ) :
    Tendsto (fun n : ℕ => ((nearestSaddleOrder c n:ℝ)/Real.log (nearestSaddleOrder c n))/(n:ℝ)^2)
      atTop (𝓝 (1/2:ℝ)) := by
  have hh := (nearestSaddleOrder_logarithmic_scale c).div (selected_log_scale c) (by norm_num : (2:ℝ)≠0)
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ), (nearestSaddleOrder_tendsto c).eventually_ge_atTop 2] with n hn2 hj2
  have hn : 0<Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have hj : 0<Real.log (nearestSaddleOrder c n:ℝ) := Real.log_pos (by exact_mod_cast hj2)
  simp only [Pi.div_apply]
  field_simp

/-- This is the one index map J from 2598–2605, instantiated at the
physical center constant; its error is at most 1/n, and the full sequence
rather than a further subsequence has the claimed logarithmic location. -/
theorem prescribed_order_on_every_odd_multiple {d : ℕ} (F : Family d) (hF : Admissible F)
    (η : Fin d→ℂ) :
    let n := resonantParticle F.denominator
    let c := centerConstant F η
    let J := fun k => nearestSaddleOrder c (n k)
    let R := fun k => realSaddleRoot c (n k)
    Tendsto J atTop atTop ∧
    (∀ᶠ k in atTop, slope c (n k) (R k)=0 ∧ |(J k:ℝ)-R k|≤1/2 ∧
       |slope c (n k) (J k)|≤1/(n k:ℝ) ∧ middle (1/16) (n k) (J k)) ∧
    Tendsto (fun k => (J k:ℝ)/(n k:ℝ)^2-Real.log (n k)-Real.log (Real.log (n k))/2+c)
      atTop (𝓝 0) := by
  let n := resonantParticle F.denominator
  let c := centerConstant F η
  have hn : Tendsto n atTop atTop := resonantParticle_tendsto (by have := hF.1; omega)
  obtain ⟨hJ,hroot,hloc⟩ := manuscript_nearest_saddle_orders c
  refine ⟨hJ.comp hn,?_,hloc.comp hn⟩
  have hrat := (saddle_middle_ratio c).comp hn
  have hlo := hrat.eventually_const_lt (by norm_num : (1/16:ℝ)<1/2)
  have hhi := hrat.eventually_lt_const (by norm_num : (1/2:ℝ)<16)
  filter_upwards [hn.eventually hroot,hlo,hhi,hn.eventually_ge_atTop 1] with k hr hlow hhigh hnk
  refine ⟨hr.1.2,hr.2.2.2.1,hr.2.2.2.2,?_⟩
  let j := nearestSaddleOrder c (n k)
  change (1/16:ℝ)<((j:ℝ)/Real.log j)/(n k:ℝ)^2 at hlow
  change ((j:ℝ)/Real.log j)/(n k:ℝ)^2<16 at hhigh
  have hn0 : (0:ℝ)<n k := by exact_mod_cast hnk
  have hsq := sq_pos_of_pos hn0
  have lo := (lt_div_iff₀ hsq).mp hlow
  have hi := (div_lt_iff₀ hsq).mp hhigh
  change (1/16:ℝ)*((j:ℝ)/Real.log j)≤(n k:ℝ)^2 ∧ (n k:ℝ)^2≤((j:ℝ)/Real.log j)/(1/16)
  constructor <;> linarith

end
end LinIsing.UISDC.Negative
