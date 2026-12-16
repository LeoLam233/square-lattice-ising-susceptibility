import IsingCommon.UISDCLocalScalarRecurrence
import IsingCommon.UISDCLocalA4ContourIntegrals

/-! Original-route support for the local collision period. The declaration-level source ranges and roles are recorded in a4-reuse-declarations.tsv. -/

namespace IsingBulk.AnisoF002.NegativeHT.Angular
noncomputable section
open MeasureTheory Set

theorem complex_sqrt_sq (h : ℂ) : (Complex.sqrt h) ^ 2 = h := by
  exact Complex.cpow_nat_inv_pow h two_ne_zero

theorem complex_sqrt_ne_zero {h : ℂ} (hh : h ≠ 0) : Complex.sqrt h ≠ 0 := by
  intro he
  have hs := complex_sqrt_sq h
  rw [he, zero_pow two_ne_zero] at hs
  exact hh hs.symm

theorem gaussian_complex_sqrt_phase {h : ℂ} (hh : 0 < h.re) :
    (Real.pi / h) ^ (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) / Complex.sqrt h := by
  have hh0 : h ≠ 0 := by intro he; simp [he] at hh
  have ha : h.arg ≠ Real.pi := (Complex.arg_lt_pi_iff.mpr (Or.inl hh.le)).ne
  rw [div_eq_mul_inv, complex_cpow_positive_real_mul Real.pi_pos (inv_ne_zero hh0),
    Complex.inv_cpow h (1 / 2 : ℂ) ha]
  have hp : (Real.pi : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
    rw [Real.sqrt_eq_rpow]
    convert (Complex.ofReal_cpow Real.pi_pos.le (1 / 2 : ℝ)).symm using 1
    norm_num
  rw [hp]
  simp only [Complex.sqrt, div_eq_mul_inv, one_mul]

theorem integral_inverse_complex_quadratic_sqrt {τ : ℝ} {h : ℂ}
    (hτ : 0 < τ) (hh : 0 < h.re) :
    (∫ x in Ioi (0 : ℝ), ((τ : ℂ) + h * (x : ℂ) ^ 2)⁻¹) =
      (Real.pi : ℂ) / (2 * (Real.sqrt τ : ℂ) * Complex.sqrt h) := by
  rw [integral_inverse_complex_quadratic hτ hh, gaussian_complex_sqrt_phase hh,
    Real.sqrt_inv, Complex.ofReal_mul, Complex.ofReal_inv]
  have hπ : (Real.sqrt Real.pi : ℂ) ^ 2 = Real.pi := by
    exact_mod_cast Real.sq_sqrt Real.pi_pos.le
  have hsτ : (Real.sqrt τ : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hτ).ne'
  have hsh : Complex.sqrt h ≠ 0 := complex_sqrt_ne_zero (by intro he; simp [he] at hh)
  field_simp
  linear_combination hπ

end
end IsingBulk.AnisoF002.NegativeHT.Angular


namespace BoundaryJets.Appendix.CommonHalfPlaneBeta
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter Metric
open scoped Topology
open IsingBulk.AnisoF002.NegativeHT.Angular

def halfIntegrand (a m : ℕ) (z : ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ (2 * a) / (z + (x : ℂ) ^ 2) ^ (a + m + 1)

theorem halfIntegrand_norm_bound (a m : ℕ) {c : ℝ} (hc : 0 < c)
    {z : ℂ} {x : ℝ} (hb : c * (1 + x ^ 2) ≤ ‖z + (x : ℂ) ^ 2‖) :
    ‖halfIntegrand a m z x‖ ≤ (c ^ (a + m + 1))⁻¹ * (1 + x ^ 2)⁻¹ := by
  have hy : 0 < 1 + x ^ 2 := by positivity
  have hy1 : 1 ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg x]
  have hn : ‖(x : ℂ) ^ (2 * a)‖ = (x ^ 2) ^ a := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, pow_mul, sq_abs]
  rw [halfIntegrand, norm_div, hn, norm_pow]
  calc
    _ ≤ (1 + x ^ 2) ^ a / (c * (1 + x ^ 2)) ^ (a + m + 1) := by gcongr; nlinarith
    _ = (c ^ (a + m + 1))⁻¹ / (1 + x ^ 2) ^ (m + 1) := by
      rw [mul_pow, show a + m + 1 = a + (m + 1) by omega, pow_add]
      field_simp
      simp only [pow_add]
    _ ≤ (c ^ (a + m + 1))⁻¹ / (1 + x ^ 2) := by
      apply div_le_div_of_nonneg_left (by positivity) hy
      simpa only [pow_one] using pow_le_pow_right₀ hy1 (show 1 ≤ m + 1 by omega)
    _ = _ := div_eq_mul_inv _ _

theorem halfIntegrand_integrable (a m : ℕ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    Integrable (halfIntegrand a m z) := by
  obtain ⟨r, c, hr, hc, hb⟩ := slit_denominator_neighborhood hz
  apply (integrable_inv_one_add_sq.const_mul ((c ^ (a + m + 1))⁻¹)).mono'
  · exact (show Measurable (halfIntegrand a m z) by unfold halfIntegrand; fun_prop).aestronglyMeasurable
  · exact Eventually.of_forall fun x => halfIntegrand_norm_bound a m hc
      (by simpa only [Complex.ofReal_pow] using hb z (mem_ball_self hr) (x ^ 2) (sq_nonneg x))

def quadraticBase (z : ℂ) : ℂ := ∫ x in Ioi (0 : ℝ), (z + (x : ℂ) ^ 2)⁻¹

theorem quadraticBase_differentiableAt {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    DifferentiableAt ℂ quadraticBase z := by
  obtain ⟨r, c, hr, hc, hb⟩ := slit_denominator_neighborhood hz
  let F : ℂ → ℝ → ℂ := fun w x => (w + (x : ℂ) ^ 2)⁻¹
  let D : ℂ → ℝ → ℂ := fun w x => -((w + (x : ℂ) ^ 2)⁻¹ ^ 2)
  have hmeas (w : ℂ) : AEStronglyMeasurable (F w) (volume.restrict (Ioi 0)) :=
    (show Measurable (F w) by dsimp [F]; fun_prop).aestronglyMeasurable
  have hDmeas : AEStronglyMeasurable (D z) (volume.restrict (Ioi 0)) :=
    (show Measurable (D z) by dsimp [D]; fun_prop).aestronglyMeasurable
  have hFi : Integrable (F z) (volume.restrict (Ioi 0)) := by
    have he : F z = halfIntegrand 0 0 z := by
      funext x
      simp [F, halfIntegrand]
    rw [he]
    exact (halfIntegrand_integrable 0 0 hz).integrableOn
  have hDb : ∀ᵐ x : ℝ ∂volume.restrict (Ioi 0), ∀ w ∈ ball z r,
      ‖D w x‖ ≤ (c ^ 2)⁻¹ * (1 + x ^ 2)⁻¹ := by
    apply Eventually.of_forall
    intro x w hw
    have h := halfIntegrand_norm_bound 0 1 hc
      (by simpa only [Complex.ofReal_pow] using hb w hw (x ^ 2) (sq_nonneg x))
    simpa only [D, norm_neg, halfIntegrand, mul_zero, zero_add, pow_zero,
      one_div, inv_pow] using h
  have hDi : Integrable (fun x : ℝ => (c ^ 2)⁻¹ * (1 + x ^ 2)⁻¹)
      (volume.restrict (Ioi 0)) :=
    (integrable_inv_one_add_sq.const_mul ((c ^ 2)⁻¹)).integrableOn
  have hderiv : ∀ᵐ x : ℝ ∂volume.restrict (Ioi 0), ∀ w ∈ ball z r,
      HasDerivAt (fun v => F v x) (D w x) w := by
    apply Eventually.of_forall
    intro x w hw
    have hpos : 0 < ‖w + (x : ℂ) ^ 2‖ := by
      have hh := hb w hw (x ^ 2) (sq_nonneg x)
      rw [Complex.ofReal_pow] at hh
      exact (mul_pos hc (by positivity)).trans_le hh
    convert (((hasDerivAt_id w).add_const ((x : ℂ) ^ 2)).inv
      (norm_pos_iff.mp hpos)) using 1 <;> simp [F, D, div_eq_mul_inv]
    rfl
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds z hr)
    (Eventually.of_forall hmeas) hFi hDmeas hDb hDi hderiv).2.differentiableAt

theorem quadraticBase_analytic : AnalyticOnNhd ℂ quadraticBase Complex.slitPlane := by
  intro z hz
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with w hw
  exact quadraticBase_differentiableAt hw

theorem quadraticBase_slit {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    quadraticBase z = (Real.pi : ℂ) / (2 * Complex.sqrt z) := by
  have hg : AnalyticOnNhd ℂ (fun z => (Real.pi : ℂ) / (2 * Complex.sqrt z))
      Complex.slitPlane := by
    intro w hw
    exact analyticAt_const.div (analyticAt_const.mul
      (analyticAt_id.cpow analyticAt_const hw))
      (mul_ne_zero (by norm_num) (complex_sqrt_ne_zero (Complex.slitPlane_ne_zero hw)))
  have he := IsingBulk.Anisotropic.analytic_eqOn_of_real_interval quadraticBase_analytic hg
    (Complex.starConvex_one_slitPlane.isPathConnected (by simp)).isConnected.isPreconnected
    (show (0 : ℝ) < 1 by norm_num)
    (fun x hx => Complex.ofReal_mem_slitPlane.mpr hx.1) (by
      intro x hx
      have hs : Complex.sqrt (x : ℂ) = (Real.sqrt x : ℂ) := by
        rw [Complex.sqrt, Real.sqrt_eq_rpow]
        convert (Complex.ofReal_cpow hx.1.le (1 / 2 : ℝ)).symm using 1; norm_num
      simpa only [quadraticBase, one_mul, Complex.sqrt_one, mul_one, hs] using
        integral_inverse_complex_quadratic_sqrt hx.1 (show 0 < (1 : ℂ).re by norm_num))
  exact he hz

end
end BoundaryJets.Appendix.CommonHalfPlaneBeta


namespace BoundaryJets.Appendix
noncomputable section
open Set Metric Filter MeasureTheory BoundaryJets.Tails
open scoped Topology

theorem analyticAt_integral_of_common_dominated_disk
    {X : Type*} [MeasurableSpace X] {mu : Measure X}
    {F : ℂ → X → ℂ} {z : ℂ} {r : ℝ} {M : X → ℝ} (hr : 0<r)
    (hM : Integrable M mu)
    (hm : ∀ u∈closedBall z r,AEStronglyMeasurable (F u) mu)
    (ha : ∀ᵐ x∂mu,AnalyticOnNhd ℂ (fun u => F u x) (closedBall z r))
    (hb : ∀ᵐ x∂mu,∀ u∈closedBall z r,‖F u x‖≤M x) :
    AnalyticAt ℂ (fun u => ∫ x,F u x∂mu) z := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [ball_mem_nhds z (half_pos hr)] with v hv
  have hv0 : v∈closedBall z r := closedBall_subset_closedBall (half_le_self hr.le)
    (ball_subset_closedBall hv)
  have hnb : closedBall z r∈𝓝 v :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds hv) (fun u hu =>
      closedBall_subset_closedBall (half_le_self hr.le) (ball_subset_closedBall hu))
  have hfint : Integrable (F v) mu := hM.mono'
    (hm v hv0) (hb.mono (fun x hx => hx v hv0))
  have hdm : AEStronglyMeasurable (fun x => deriv (fun u => F u x) v) mu :=
    aestronglyMeasurable_parameter_deriv hnb hm
      (ha.mono (fun x hx => (hx v hv0).differentiableAt))
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := fun u x => deriv (fun w => F w x) u)
    (bound := fun x => M x/(r/2)) (isOpen_ball.mem_nhds hv)
    (Filter.eventually_of_mem hnb (fun u hu => hm u hu)) hfint hdm
    (show ∀ᵐ x∂mu,∀ u∈ball z (r/2),
      ‖deriv (fun w => F w x) u‖≤M x/(r/2) from by
      filter_upwards [ha,hb] with x hx hbx
      exact fun u hu => parameter_disk_deriv_bound hr hx hbx (ball_subset_closedBall hu))
    (hM.div_const _)
    (show ∀ᵐ x∂mu,∀ u∈ball z (r/2),
      HasDerivAt (fun w => F w x) (deriv (fun w => F w x) u) u from by
      filter_upwards [ha] with x hx
      intro u hu
      exact (hx u (closedBall_subset_closedBall (half_le_self hr.le)
        (ball_subset_closedBall hu))).differentiableAt.hasDerivAt)
  exact h.2.differentiableAt

end
end BoundaryJets.Appendix


namespace BoundaryJets.Appendix
noncomputable section
open Complex Set Metric Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 600000

def quadraticStieltjesTail (b : ℝ) (w : ℂ) : ℂ :=
  ∫ t : ℝ in Ioi b, (w+(t : ℂ)^2)⁻¹

theorem quadraticStieltjesTail_denominator_bound {b t : ℝ} (hb : 0<b) (ht : b<t)
    {w : ℂ} (hw : w∈closedBall 0 (b^2/2)) :
    t^2/2≤‖w+(t : ℂ)^2‖ := by
  have hnorm : ‖(t : ℂ)^2‖=t^2 := by
    simp only [norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have htr := norm_sub_le (w+(t : ℂ)^2) w
  rw [add_sub_cancel_left,hnorm] at htr
  have hw' : ‖w‖≤b^2/2 := by simpa only [mem_closedBall,dist_zero_right] using hw
  nlinarith [sq_nonneg (t-b),sq_nonneg b]

theorem quadraticStieltjesTail_bound {b t : ℝ} (hb : 0<b) (ht : b<t)
    {w : ℂ} (hw : w∈closedBall 0 (b^2/2)) :
    ‖(w+(t : ℂ)^2)⁻¹‖≤2/t^2 := by
  have ht0 : 0<t := hb.trans ht
  have h := quadraticStieltjesTail_denominator_bound hb ht hw
  rw [norm_inv]
  calc
    ‖w+(t : ℂ)^2‖⁻¹≤(t^2/2)⁻¹ := inv_anti₀ (by positivity) h
    _=2/t^2 := by field_simp

theorem quadraticStieltjesTail_analyticAt {b : ℝ} (hb : 0<b) :
    AnalyticAt ℂ (quadraticStieltjesTail b) 0 := by
  have hM : Integrable (fun t : ℝ => 2/t^2) (volume.restrict (Ioi b)) := by
    have h := (integrableOn_Ioi_rpow_of_lt (a := -(2 : ℝ)) (by norm_num) hb).const_mul 2
    apply h.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [Real.rpow_neg (le_of_lt (hb.trans ht)),Real.rpow_ofNat,div_eq_mul_inv]
  apply analyticAt_integral_of_common_dominated_disk (r := b^2/2)
    (M := fun t : ℝ => 2/t^2) (by positivity) hM
  · intro w _
    exact (show Measurable (fun t : ℝ => (w+(t : ℂ)^2)⁻¹) by fun_prop).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro w hw
    apply (analyticAt_id.add analyticAt_const).inv
    apply norm_pos_iff.mp
    exact (show 0<t^2/2 by have := hb.trans ht; positivity).trans_le
      (quadraticStieltjesTail_denominator_bound hb ht hw)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact fun w hw => quadraticStieltjesTail_bound hb ht hw

end
end BoundaryJets.Appendix


namespace BoundaryJets.Appendix
noncomputable section
open Complex Set Metric Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

def radialStieltjesKernel (m : ℕ) (w : ℂ) (t : ℝ) : ℂ :=
  2*(t : ℂ)^m/(w+(t : ℂ)^2)

def radialStieltjes (b : ℝ) (m : ℕ) (w : ℂ) : ℂ :=
  ∫ t : ℝ in 0..b, radialStieltjesKernel m w t

theorem slit_add_nonnegative {w : ℂ} (hw : w∈slitPlane) {u : ℝ} (hu : 0≤u) :
    w+(u : ℂ)∈slitPlane := by
  rcases mem_slitPlane_iff.mp hw with hw|hw
  · apply mem_slitPlane_iff.mpr
    exact Or.inl (by simpa only [add_re,ofReal_re] using add_pos_of_pos_of_nonneg hw hu)
  · exact mem_slitPlane_iff.mpr (Or.inr (by simpa using hw))

theorem slit_add_sq {w : ℂ} (hw : w∈slitPlane) (t : ℝ) :
    w+(t : ℂ)^2∈slitPlane := by
  simpa only [ofReal_pow] using slit_add_nonnegative hw (sq_nonneg t)

theorem radialStieltjesKernel_continuous (m : ℕ) {w : ℂ} (hw : w∈slitPlane) :
    Continuous (radialStieltjesKernel m w) := by
  apply Continuous.div
  · fun_prop
  · fun_prop
  · exact fun t => slitPlane_ne_zero (slit_add_sq hw t)

theorem radialStieltjes_zero {b : ℝ} (hb : 0<b) {w : ℂ} (hw : w∈slitPlane) :
    radialStieltjes b 0 w=(Real.pi : ℂ)/Complex.sqrt w-2*quadraticStieltjesTail b w := by
  have hi : IntegrableOn (fun t : ℝ => (w+(t : ℂ)^2)⁻¹) (Ioi 0) := by
    have he : (fun t : ℝ => (w+(t : ℂ)^2)⁻¹)=CommonHalfPlaneBeta.halfIntegrand 0 0 w := by
      funext t
      simp [CommonHalfPlaneBeta.halfIntegrand]
    rw [he]
    exact (CommonHalfPlaneBeta.halfIntegrand_integrable 0 0 hw).integrableOn
  have he := intervalIntegral.integral_Ioi_sub_Ioi hi hb.le
  change CommonHalfPlaneBeta.quadraticBase w-quadraticStieltjesTail b w=
    ∫ t : ℝ in 0..b,(w+(t : ℂ)^2)⁻¹ at he
  simp only [radialStieltjes,radialStieltjesKernel,pow_zero,mul_one,div_eq_mul_inv,
    intervalIntegral.integral_const_mul]
  rw [← he,CommonHalfPlaneBeta.quadraticBase_slit hw]
  ring

theorem radialStieltjes_as_J (m : ℕ) {b : ℝ} (hb : 0≤b) (w : ℂ) :
    radialStieltjes b m w=LinIsing.UISDC.ScalarPeriod.J (((m:ℝ)+1)/2) (b^2) w := by
  simpa only [radialStieltjes,radialStieltjesKernel,LinIsing.UISDC.ScalarPeriod.J,one_mul,mul_one] using
    LinIsing.UISDC.ScalarPeriod.square_substitution (fun _ => (1:ℂ)) 1 w m hb

theorem manuscript_J_half {b : ℝ} (hb : 0<b) {w : ℂ} (hw : w∈slitPlane) :
    LinIsing.UISDC.ScalarPeriod.J (1/2) b w=(Real.pi:ℂ)/Complex.sqrt w-2*quadraticStieltjesTail (Real.sqrt b) w := by
  have he := radialStieltjes_as_J 0 (Real.sqrt_nonneg b) w
  rw [Real.sq_sqrt hb.le,Nat.cast_zero,zero_add] at he
  rw [←he,radialStieltjes_zero (Real.sqrt_pos.mpr hb) hw]

theorem radial_zero_from_J {b : ℝ} (hb : 0<b) {w : ℂ} (hw : w∈slitPlane) :
    radialStieltjes b 0 w=(Real.pi:ℂ)/Complex.sqrt w-2*quadraticStieltjesTail b w := by
  rw [radialStieltjes_as_J 0 hb.le,Nat.cast_zero,zero_add,manuscript_J_half (sq_pos_of_pos hb) hw,
    Real.sqrt_sq hb.le]

theorem radial_one_from_J {b : ℝ} (hb : 0<b) {w : ℂ} (hw : w∈slitPlane) :
    radialStieltjes b 1 w=Complex.log (w+(b:ℂ)^2)-Complex.log w := by
  rw [radialStieltjes_as_J 1 hb.le,Nat.cast_one,show ((1:ℝ)+1)/2=1 by norm_num,
    LinIsing.UISDC.ScalarPeriod.J_one (sq_nonneg b) hw,ofReal_pow]

theorem radial_step_from_J (m : ℕ) {b : ℝ} (hb : 0<b) {w : ℂ} (hw : w∈slitPlane) :
    radialStieltjes b (m+2) w=2*(b:ℂ)^(m+1)/((m+1:ℕ):ℂ)-w*radialStieltjes b m w := by
  let a := ((m:ℝ)+1)/2
  have ha : 0<a := by dsimp only [a];positivity
  have hm : ((((m+2:ℕ):ℝ)+1)/2)=a+1 := by dsimp only [a];push_cast;ring
  have hbpow : (b^2)^a=b^(m+1) := by
    rw [←Real.rpow_natCast b 2,←Real.rpow_mul hb.le,
      show ((2:ℕ):ℝ)*a=((m+1:ℕ):ℝ) by dsimp only [a];push_cast;ring,Real.rpow_natCast]
  rw [radialStieltjes_as_J (m+2) hb.le,radialStieltjes_as_J m hb.le,hm,
    LinIsing.UISDC.ScalarPeriod.J_step ha (sq_nonneg b) hw,hbpow]
  congr 1
  dsimp only [a]
  push_cast
  field_simp


end
end BoundaryJets.Appendix


namespace BoundaryJets.Appendix
noncomputable section
open Complex Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def stieltjesEvenAnalytic (b : ℝ) : ℕ → ℂ → ℂ
  | 0 => fun w => -2*quadraticStieltjesTail b w
  | j+1 => fun w => 2*(b : ℂ)^(2*j+1)/((2*j+1 : ℕ) : ℂ)-w*stieltjesEvenAnalytic b j w

def stieltjesOddAnalytic (b : ℝ) : ℕ → ℂ → ℂ
  | 0 => fun w => Complex.log (w+(b : ℂ)^2)
  | j+1 => fun w => 2*(b : ℂ)^(2*j+2)/((2*j+2 : ℕ) : ℂ)-w*stieltjesOddAnalytic b j w

theorem stieltjesEvenAnalytic_analyticAt {b : ℝ} (hb : 0<b) (j : ℕ) :
    AnalyticAt ℂ (stieltjesEvenAnalytic b j) 0 := by
  induction j with
  | zero => exact analyticAt_const.mul (quadraticStieltjesTail_analyticAt hb)
  | succ j ih => exact analyticAt_const.sub (analyticAt_id.mul ih)

theorem stieltjesOddAnalytic_analyticAt {b : ℝ} (hb : 0<b) (j : ℕ) :
    AnalyticAt ℂ (stieltjesOddAnalytic b j) 0 := by
  induction j with
  | zero =>
    apply (analyticAt_id.add analyticAt_const).clog
    change (0 : ℂ)+(b : ℂ)^2∈slitPlane
    simpa only [zero_add,← Complex.ofReal_pow,ofReal_mem_slitPlane] using
      (show 0<b^2 by positivity)
  | succ j ih => exact analyticAt_const.sub (analyticAt_id.mul ih)

/-- Exact principal-square-root singular term of the true finite radial
integral.  Its regular part is analytic across zero. -/
theorem radialStieltjes_even_decomposition {b : ℝ} (hb : 0<b) (j : ℕ)
    {w : ℂ} (hw : w∈slitPlane) :
    radialStieltjes b (2*j) w=stieltjesEvenAnalytic b j w+
      (-1 : ℂ)^j*w^j*((Real.pi : ℂ)/Complex.sqrt w) := by
  induction j with
  | zero =>
    rw [Nat.mul_zero,radial_zero_from_J hb hw]
    simp only [stieltjesEvenAnalytic,pow_zero,one_mul]
    ring
  | succ j ih =>
    rw [show 2*(j+1)=2*j+2 by omega,radial_step_from_J _ hb hw,ih]
    simp only [stieltjesEvenAnalytic,pow_succ]
    ring

/-- Exact principal-logarithm singular term, with the original alternating
sign.  All endpoint terms are in the analytic regular part. -/
theorem radialStieltjes_odd_decomposition {b : ℝ} (hb : 0<b) (j : ℕ)
    {w : ℂ} (hw : w∈slitPlane) :
    radialStieltjes b (2*j+1) w=stieltjesOddAnalytic b j w+
      (-1 : ℂ)^(j+1)*w^j*Complex.log w := by
  induction j with
  | zero =>
    rw [show 2*0+1=1 by omega,radial_one_from_J hb hw]
    simp only [stieltjesOddAnalytic,pow_zero,pow_one,mul_one]
    ring
  | succ j ih =>
    rw [show 2*(j+1)+1=(2*j+1)+2 by omega,radial_step_from_J _ hb hw,ih]
    simp only [stieltjesOddAnalytic,pow_succ]
    ring

end
end BoundaryJets.Appendix


namespace BoundaryJets.Appendix
noncomputable section
open Complex Set Metric Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def weightedRadialStieltjes (B : ℂ × ℂ → ℂ) (c : ℂ) (m : ℕ) (b : ℝ)
    (z : ℂ) : ℂ :=
  ∫ t : ℝ in 0..b, 2*(t : ℂ)^m*B (z,(t : ℂ)^2)/(z+c*(t : ℂ)^2)

theorem stieltjes_pointwise_division {B Q : ℂ × ℂ → ℂ} {c z : ℂ} {t : ℝ}
    (hc : c≠0) (hz : z/c∈slitPlane)
    (he : B (z,(t : ℂ)^2)-stieltjesAmplitude B c z=
      ((t : ℂ)^2+z/c)*Q (z,(t : ℂ)^2)) (m : ℕ) :
    2*(t : ℂ)^m*B (z,(t : ℂ)^2)/(z+c*(t : ℂ)^2)=
      (2/c)*(t : ℂ)^m*Q (z,(t : ℂ)^2)+
      (stieltjesAmplitude B c z/c)*radialStieltjesKernel m (z/c) t := by
  have hd := slitPlane_ne_zero (slit_add_sq hz t)
  have hd' : z+c*(t : ℂ)^2=c*(z/c+(t : ℂ)^2) := by field_simp
  have he' : B (z,(t : ℂ)^2)=stieltjesAmplitude B c z+
      ((t : ℂ)^2+z/c)*Q (z,(t : ℂ)^2) := by linear_combination he
  rw [he',hd',radialStieltjesKernel,add_comm ((t : ℂ)^2) (z/c)]
  generalize z/c+(t : ℂ)^2=v at hd ⊢
  field_simp [hc,hd]
  ring

/-- The true weighted radial Cauchy integral splits into an analytic
remainder and the exact scalar model, with the amplitude evaluated at
the actual pole.  The cutoff and the parameter neighborhood are produced
from joint analyticity, not supplied as additional regularity data. -/
theorem exists_weightedRadialStieltjes_split {B : ℂ × ℂ → ℂ} {c : ℂ}
    (hB : AnalyticAt ℂ B 0) (hc : c≠0) (m : ℕ) :
    ∃ delta : ℝ,0<delta ∧ ∀ b : ℝ,0<b → b<delta →
      ∃ R : ℂ → ℂ,AnalyticAt ℂ R 0 ∧
        ∀ z : ℂ,‖z‖<delta → z/c∈slitPlane →
          weightedRadialStieltjes B c m b z=R z+
            (stieltjesAmplitude B c z/c)*radialStieltjes b m (z/c) := by
  obtain ⟨Q,hQ,hdiv⟩ := exists_stieltjes_graph_division (c := c) hB
  obtain ⟨r,hr,hnear⟩ := Metric.eventually_nhds_iff.mp
    (hQ.eventually_analyticAt.and hdiv)
  obtain ⟨e,he,hrem⟩ := stieltjesRegularRemainder_analyticAt hQ c m
  let delta := min 1 (min r e)/2
  have hd : 0<delta := by dsimp [delta]; positivity
  have hd1 : delta≤1 := by dsimp [delta]; linarith [min_le_left 1 (min r e)]
  have hdr : delta<r := by
    have h := (min_le_right 1 (min r e)).trans (min_le_left r e)
    dsimp [delta]
    linarith
  have hde : delta<e := by
    have h := (min_le_right 1 (min r e)).trans (min_le_right r e)
    dsimp [delta]
    linarith
  refine ⟨delta,hd,?_⟩
  intro b hb hbd
  refine ⟨stieltjesRegularRemainder Q c m b,hrem b hb.le (hbd.trans hde),?_⟩
  intro z hz hslit
  have hlocal (t : ℝ) (ht : t∈Icc 0 b) :
      AnalyticAt ℂ Q (z,(t : ℂ)^2) ∧
      B (z,(t : ℂ)^2)-stieltjesAmplitude B c z=
        ((t : ℂ)^2+z/c)*Q (z,(t : ℂ)^2) := by
    apply hnear
    rw [dist_zero_right,Prod.norm_def,max_lt_iff]
    refine ⟨hz.trans hdr,?_⟩
    rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    have ht1 : t≤1 := ht.2.trans (hbd.le.trans hd1)
    have hts : t^2≤t := by nlinarith [ht.1]
    exact hts.trans_lt (ht.2.trans_lt (hbd.trans hdr))
  have hintQ : IntervalIntegrable
      (fun t : ℝ => (2/c)*(t : ℂ)^m*Q (z,(t : ℂ)^2)) volume 0 b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hb.le
    apply ContinuousOn.mul
    · fun_prop
    · intro t ht
      exact ((hlocal t ht).1.continuousAt.comp
        (f := fun t : ℝ => (z,(t : ℂ)^2))
        (by fun_prop)).continuousWithinAt
  have hintJ := ((radialStieltjesKernel_continuous m hslit).const_mul
    (stieltjesAmplitude B c z/c)).intervalIntegrable (μ := volume) 0 b
  have heq : weightedRadialStieltjes B c m b z=
      ∫ t : ℝ in 0..b,((2/c)*(t : ℂ)^m*Q (z,(t : ℂ)^2)+
        (stieltjesAmplitude B c z/c)*radialStieltjesKernel m (z/c) t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t∈Icc 0 b := by simpa only [uIcc_of_le hb.le] using ht
    exact stieltjes_pointwise_division hc hslit (hlocal t ht').2 m
  rw [heq,intervalIntegral.integral_add hintQ hintJ,
    intervalIntegral.integral_const_mul]
  rfl

end
end BoundaryJets.Appendix


namespace BoundaryJets.Appendix
noncomputable section
open Complex Filter Set Metric MeasureTheory
open IsingBulk.AnisoF002.NegativeHT.Angular
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def angularRadialKernel (H : E × (ℂ × ℂ) → ℂ) (c : ℂ) (m : ℕ)
    (w : ℂ × (E × ℂ)) : ℂ := w.2.2^m*H (w.2.1,(w.1,w.2.2))/(w.1+c*w.2.2^2)

def angularRegularKernel (Q : E × (ℂ × ℂ) → ℂ) (m : ℕ)
    (w : ℂ × (E × ℂ)) : ℂ := w.2.2^m*Q (w.2.1,(w.1,w.2.2))

theorem angularRegularKernel_analyticAt {Q : E × (ℂ × ℂ) → ℂ}
    {eta : E} {z xi : ℂ} (m : ℕ) (hQ : AnalyticAt ℂ Q (eta,(z,xi))) :
    AnalyticAt ℂ (angularRegularKernel Q m) (z,(eta,xi)) := by
  exact ((analyticAt_snd.comp analyticAt_snd).pow m).mul
    (hQ.comp_of_eq ((analyticAt_fst.comp analyticAt_snd).prod
      (analyticAt_fst.prod (analyticAt_snd.comp analyticAt_snd))) rfl)

end
end BoundaryJets.Appendix


namespace BoundaryJets.Appendix
noncomputable section
open Complex Filter Set Metric MeasureTheory
open IsingBulk.AnisoF002.NegativeHT.Angular
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def angularScaledKernel (H : E × (ℂ × ℂ) → ℂ) (a : ℝ) (c : ℂ) (m : ℕ)
    (w : ℂ × (E × ℂ)) : ℂ :=
  (a : ℂ)*angularRadialKernel H c m (w.1,(w.2.1,(a : ℂ)*w.2.2))

def angularForwardKernel (H : E × (ℂ × ℂ) → ℂ) (Phi : E × ℂ → ℂ)
    (a : ℝ) (c : ℂ) (m : ℕ) (w : ℂ × (E × ℂ)) : ℂ :=
  (a : ℂ)*scalarCoordinateSlope Phi (w.2.1,(a : ℂ)*w.2.2)*
    angularRadialKernel H c m (w.1,(w.2.1,Phi (w.2.1,(a : ℂ)*w.2.2)))

theorem angularRadialKernel_analyticAt {H : E × (ℂ × ℂ) → ℂ}
    {eta : E} {z xi c : ℂ} (m : ℕ) (hH : AnalyticAt ℂ H (eta,(z,xi)))
    (hne : z+c*xi^2≠0) :
    AnalyticAt ℂ (angularRadialKernel H c m) (z,(eta,xi)) :=
  (angularRegularKernel_analyticAt m hH).div
    (analyticAt_fst.add (analyticAt_const.mul ((analyticAt_snd.comp analyticAt_snd).pow 2))) hne

theorem angularScaledKernel_analyticAt {H : E × (ℂ × ℂ) → ℂ}
    {eta : E} {z t c : ℂ} (a : ℝ) (m : ℕ)
    (hH : AnalyticAt ℂ H (eta,(z,(a : ℂ)*t))) (hne : z+c*((a : ℂ)*t)^2≠0) :
    AnalyticAt ℂ (angularScaledKernel H a c m) (z,(eta,t)) := by
  exact analyticAt_const.mul ((angularRadialKernel_analyticAt m hH hne).comp_of_eq
    (analyticAt_fst.prod ((analyticAt_fst.comp analyticAt_snd).prod
      (analyticAt_const.mul (analyticAt_snd.comp analyticAt_snd)))) rfl)

theorem angularForwardKernel_analyticAt {H : E × (ℂ × ℂ) → ℂ}
    {Phi : E × ℂ → ℂ} {eta : E} {z t c : ℂ} (a : ℝ) (m : ℕ)
    (hPhi : AnalyticAt ℂ Phi (eta,(a : ℂ)*t))
    (hH : AnalyticAt ℂ H (eta,(z,Phi (eta,(a : ℂ)*t))))
    (hne : z+c*Phi (eta,(a : ℂ)*t)^2≠0) :
    AnalyticAt ℂ (angularForwardKernel H Phi a c m) (z,(eta,t)) := by
  have hi : AnalyticAt ℂ (fun w : ℂ × (E × ℂ) => (w.2.1,(a : ℂ)*w.2.2)) (z,(eta,t)) :=
    (analyticAt_fst.comp analyticAt_snd).prod (analyticAt_const.mul (analyticAt_snd.comp analyticAt_snd))
  have hx := hPhi.comp_of_eq hi rfl
  have hv := (scalarCoordinateSlope_analyticAt hPhi).comp_of_eq hi rfl
  exact (analyticAt_const.mul hv).mul ((angularRadialKernel_analyticAt m hH hne).comp_of_eq
    (analyticAt_fst.prod ((analyticAt_fst.comp analyticAt_snd).prod hx)) rfl)

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem angularScaledKernel_integral (d : ℕ) (H : E × (ℂ × ℂ) → ℂ)
    (g : AngularSphere d → E) (a : ℝ) (c : ℂ) (m : ℕ) (z : ℂ) :
    angularIntervalIntegral d (angularScaledKernel H a c m) g 0 1 z=
      angularIntervalIntegral d (angularRadialKernel H c m) g 0 a z := by
  simp only [angularIntervalIntegral,angularScaledKernel,integral_const_mul,
    intervalIntegral.integral_const_mul]
  have hh := intervalIntegral.smul_integral_comp_mul_left
    (fun r : ℝ => ∫ theta : AngularSphere d,angularRadialKernel H c m (z,(g theta,(r : ℂ))) ∂angularLaw d)
    (a := 0) (b := 1) a
  simpa only [Complex.real_smul,ofReal_mul,mul_zero,mul_one] using hh

theorem radialStraightening_endpoint_close {omega : E → ℂ} {c : ℂ} {eta : E}
    {a e : ℝ} (ha : 0<a) (he : e≤1/2)
    (hroot : ‖Complex.sqrt (normalizedRadialSquare omega c (eta,(a : ℂ)))-1‖<e) :
    ‖radialStraightening omega c (eta,(a : ℂ))-(a : ℂ)‖<a/2 := by
  have heq : radialStraightening omega c (eta,(a : ℂ))-(a : ℂ)=
      (a : ℂ)*(Complex.sqrt (normalizedRadialSquare omega c (eta,(a : ℂ)))-1) := by
    simp only [radialStraightening,mul_sub,mul_one]
  rw [heq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
  have hh := mul_lt_mul_of_pos_left hroot ha
  have hh' := mul_le_mul_of_nonneg_left he ha.le
  linarith

theorem angular_radial_contour_deformation {d : ℕ} (hd : 0<d)
    {H : E × (ℂ × ℂ) → ℂ} {omega : E → ℂ} {c : ℂ}
    {g : AngularSphere d → E} (hg : Continuous g)
    {a R q e : ℝ} (ha : 0<a) (hR : 2*a<R) (hq : 0<q)
    (hehalf : e≤1/2) (heq : e≤q/2)
    (hPhi : ∀ theta,∀ t∈Icc (0 : ℝ) 1,
      AnalyticAt ℂ (radialStraightening omega c) (g theta,((a*t : ℝ) : ℂ)))
    (hroot : ∀ theta,∀ t∈Icc (0 : ℝ) 1,
      ‖Complex.sqrt (normalizedRadialSquare omega c (g theta,((a*t : ℝ) : ℂ)))-1‖<e)
    {z : ℂ} (m : ℕ)
    (hH : ∀ theta,∀ xi : ℂ,‖xi‖<R → AnalyticAt ℂ H (g theta,(z,xi)))
    (hpoles : ∀ xi∈positiveRadialWedge q,z+c*xi^2≠0) :
    let Phi := radialStraightening omega c
    angularIntervalIntegral d (angularForwardKernel H Phi a c m) g 0 1 z=
      angularIntervalIntegral d (angularRadialKernel H c m) g 0 a z+
      angularIntervalIntegral d (angularEndpointIntegrand H Phi a c m) g 0 1 z := by
  let Phi := radialStraightening omega c
  have hforward (t : ℝ) (ht : t∈Icc (0 : ℝ) 1) (theta : AngularSphere d) :
      AnalyticAt ℂ (angularForwardKernel H Phi a c m) (z,(g theta,(t : ℂ))) := by
    obtain ⟨hw,hn⟩ := radialStraightening_path_wedge hq hehalf heq ha ht (hroot theta t ht)
    apply angularForwardKernel_analyticAt a m
    · simpa only [ofReal_mul] using hPhi theta t ht
    · apply hH
      simpa only [radialImagePath,ofReal_mul] using hn.trans hR
    · apply hpoles
      simpa only [radialImagePath,ofReal_mul] using hw
  have hstraight (t : ℝ) (ht : t∈Icc (0 : ℝ) 1) (theta : AngularSphere d) :
      AnalyticAt ℂ (angularScaledKernel H a c m) (z,(g theta,(t : ℂ))) := by
    have hat : 0≤a*t := mul_nonneg ha.le ht.1
    have hta : a*t<R := by nlinarith [ht.2]
    apply angularScaledKernel_analyticAt a m
    · apply hH
      simpa only [← ofReal_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hat] using hta
    · apply hpoles
      simpa only [ofReal_mul] using positiveRadialWedge_real hq.le hat
  have hend (t : ℝ) (ht : t∈Icc (0 : ℝ) 1) (theta : AngularSphere d) :
      AnalyticAt ℂ (angularEndpointIntegrand H Phi a c m) (z,(g theta,(t : ℂ))) := by
    have hPhi1 : AnalyticAt ℂ Phi (g theta,(a : ℂ)) := by
      simpa only [mul_one] using hPhi theta 1 ⟨zero_le_one,le_rfl⟩
    have hr1 : ‖Complex.sqrt (normalizedRadialSquare omega c (g theta,(a : ℂ)))-1‖<e := by
      simpa only [mul_one] using hroot theta 1 ⟨zero_le_one,le_rfl⟩
    have hclose := radialStraightening_endpoint_close ha hehalf hr1
    have hbounds := radialEndpoint_bounds ha ht hclose
    apply angularEndpointIntegrand_analyticAt m hPhi1 (hH theta _ (hbounds.2.trans hR))
    apply hpoles
    rw [radialEndpoint_eq_lineMap]
    apply (positiveRadialWedge_convex q).lineMap_mem (positiveRadialWedge_real hq.le ha.le) _ ht
    have hlast := (radialStraightening_path_wedge hq hehalf heq ha ⟨zero_le_one,le_rfl⟩
      (hroot theta 1 ⟨zero_le_one,le_rfl⟩)).1
    simpa only [radialImagePath,mul_one] using hlast
  have he (theta : AngularSphere d) := radial_image_contour_deformation ha hR hq hehalf heq
    (hPhi theta) (hroot theta) (H := fun w : ℂ × ℂ => H (g theta,w)) m
    (fun xi hxi => (hH theta xi hxi).curry_right) hpoles
  have hid := angularIntervalIntegral_deformation hd hg zero_le_one hforward hstraight hend
    (fun theta => by
      have hh := he theta
      dsimp only at hh
      convert hh using 1 <;>
        simp only [Phi,angularForwardKernel,angularScaledKernel,angularRadialKernel,
          angularEndpointIntegrand,radialImagePath,radialImageVelocity,radialEndpoint_eq_lineMap,
          ofReal_mul,mul_one,AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add,sub_zero,
          add_zero,Complex.real_smul,mul_div_assoc,mul_assoc,mul_comm])
  rw [angularScaledKernel_integral] at hid
  exact hid

end
end BoundaryJets.Appendix

