import IsingCommon.RealCurveLimit

/-! Logarithms of the vacuum, transfer and one-particle corrections
are single or double unnormalized midpoint differences. -/
namespace LinIsing.UISDC.RealSpin.Curve
noncomputable section
open Mesh Spin External Filter Set
open scoped BigOperators Topology
variable {q : Phase} {x y : ℝ}

theorem split_delta (w : ℕ) (f : ℝ → ℝ) :
    delta (len w) f =
      (∑ i,f ((evenFan w).θ i)) - (∑ j,f ((evenFan w).φ j)) := by
  rw [delta,←p_sum (len_even w),←a_sum (len_even w)]
  rfl

theorem log_radii (x y : ℝ) {n : ℕ} (θ : Fin n → ℝ) :
    Real.log (∏ i,trueR x y (θ i)) = -∑ i,gamma x y (θ i) := by
  rw [Real.log_prod (fun _ _ => (trueR_pos _ _ _).ne')]
  simp only [trueR,Real.log_exp,Finset.sum_neg_distrib]

theorem reva_pos (h : realPhase q x y) {t : ℝ} (ht : t ∈ radialSet x y)
    {n : ℕ} (θ : Fin n → ℝ) :
    0 < Cauchy.rev (fun i => trueR x y (θ i)) t :=
  Finset.prod_pos (s:=Finset.univ) fun i _ => radial_pole h ht (θ i)

theorem log_reverse (h : realPhase q x y) {t : ℝ} (ht : t ∈ radialSet x y)
    {n : ℕ} (θ : Fin n → ℝ) :
    Real.log (Cauchy.rev (fun i => trueR x y (θ i)) t) = ∑ i,logLeg x y t (θ i) :=
  Real.log_prod (fun _ _ => (radial_pole h ht _).ne')

theorem cross_pos (h : realPhase q x y) {n : ℕ} (θ φ : Fin n → ℝ) :
    0 < Cauchy.crossRev (fun i => trueR x y (θ i)) (fun i => trueR x y (φ i)) :=
  Finset.prod_pos (s:=Finset.univ) fun i _ => reva_pos h (radial_mem h (θ i)) φ

theorem log_cross (h : realPhase q x y) {n : ℕ} (θ φ : Fin n → ℝ) :
    Real.log (Cauchy.crossRev (fun i => trueR x y (θ i)) (fun i => trueR x y (φ i))) =
      ∑ i, ∑ j,logPair x y (θ i) (φ j) := by
  change Real.log (∏ i,Cauchy.rev (fun j => trueR x y (φ j)) (trueR x y (θ i))) = _
  rw [Real.log_prod (fun i _ => (reva_pos h (radial_mem h (θ i)) φ).ne')]
  exact Finset.sum_congr rfl fun _ _ => log_reverse h (radial_mem h _) φ

namespace Fan
variable {m n : ℕ} [NeZero m] [NeZero n] (u : Fan m n)
theorem ra_function (x y : ℝ) : u.ra x y = (fun i => trueR x y (u.φ i)) := funext (u.ra_eq x y)
theorem rt_function (x y : ℝ) : u.rt x y = (fun i => trueR x y (u.θ i)) := rfl

theorem corr_pos (h : realPhase q x y) : 0 < u.Rt x y := by
  rw [Rt,u.rt_function,u.ra_function,corr]
  exact Real.sqrt_pos.mpr <| Real.sqrt_pos.mpr <| div_pos (pow_pos (cross_pos h _ _) _)
    (mul_pos (abs_pos.mpr (cross_pos h _ _).ne') (cross_pos h _ _))

theorem log_corr_formula (h : realPhase q x y) :
    Real.log (u.Rt x y) =
      ((∑ i,∑ j,logPair x y (u.θ i) (u.φ j)) +
      (∑ i,∑ j,logPair x y (u.φ i) (u.θ j)) -
      (∑ i,∑ j,logPair x y (u.θ i) (u.θ j)) -
      (∑ i,∑ j,logPair x y (u.φ i) (u.φ j)))/4 := by
  have k := congrArg Real.log (corr_fourth (p:=fun i => trueR x y (u.θ i))
    (cross_pos h u.φ u.φ).le)
  rw [Real.log_pow,abs_of_pos (cross_pos h _ _),
    Real.log_div (pow_pos (cross_pos h _ _) _).ne'
      (mul_pos (cross_pos h _ _) (cross_pos h _ _)).ne',
    Real.log_pow,Real.log_mul (cross_pos h _ _).ne' (cross_pos h _ _).ne'] at k
  rw [Rt,u.rt_function,u.ra_function,←log_cross h,←log_cross h,←log_cross h,←log_cross h,
    Cauchy.cross_swap (fun i => trueR x y (u.φ i)) (fun i => trueR x y (u.θ i))]
  norm_num at k
  linarith

end Fan

theorem log_corr (h : realPhase q x y) (w : ℕ) :
    Real.log ((evenFan w).Rt x y) =
      -delta (len w) (fun θ => delta (len w) (logPair x y θ))/4 := by
  rw [(evenFan w).log_corr_formula h]
  simp only [split_delta,Finset.sum_sub_distrib]
  ring

theorem log_transfer (h : realPhase q x y) (w : ℕ) :
    Real.log ((evenFan w).ft x y) = delta (len w) (gamma x y)/2 := by
  let u := evenFan w
  have a := congrArg Real.log (Real.sq_sqrt (div_pos (u.raProd_pos h)
    (show 0 < ∏ i,u.rt x y i from Finset.prod_pos (fun i _ => u.rt_pos x y i))).le)
  rw [Real.log_pow,Real.log_div (u.raProd_pos h).ne'
    (Finset.prod_pos (fun i _ => u.rt_pos x y i)).ne'] at a
  change (2:ℕ) * Real.log (u.ft x y) = _ at a
  conv_rhs at a =>
    rw [u.ra_function,u.rt_function,log_radii,log_radii]
  rw [split_delta]
  change Real.log (u.ft x y) = ((∑ i,gamma x y (u.θ i))-(∑ i,gamma x y (u.φ i)))/2
  norm_num at a
  linarith

theorem eta_exp (h : realPhase q x y) (w : ℕ) {t : ℝ} (ht : t ∈ radialSet x y) :
    eta ((evenFan w).rt x y) ((evenFan w).ra x y) t =
      Real.exp (delta (len w) (logLeg x y t)) := by
  rw [eta,Fan.ra_function,Fan.rt_function,abs_of_pos (reva_pos h ht _),split_delta,
    ←log_reverse h ht,←log_reverse h ht,Real.exp_sub,Real.exp_log (reva_pos h ht _),
    Real.exp_log (reva_pos h ht _)]

theorem transfer_limit (h : realPhase q x y) :
    Tendsto (fun w => (evenFan w).ft x y) atTop (𝓝 1) := by
  have a := (((gamma_delta h).comp len_top).div_const 2).rexp
  simpa only [Function.comp_apply,zero_div,Real.exp_zero,←log_transfer h,Real.exp_log
    ((evenFan _).ft_pos h)] using a

theorem corr_limit (h : realPhase q x y) :
    Tendsto (fun w => (evenFan w).Rt x y) atTop (𝓝 1) := by
  have a := ((((pair_delta h).comp len_top).neg).div_const 4).rexp
  simpa only [Function.comp_apply,neg_zero,zero_div,Real.exp_zero,←log_corr h,Real.exp_log
    ((evenFan _).corr_pos h)] using a

theorem eta_limit (h : realPhase q x y) :
    TendstoUniformlyOn (fun w => eta ((evenFan w).rt x y) ((evenFan w).ra x y))
      (fun _ => 1) atTop (radialSet x y) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,H⟩ := Metric.continuousAt_iff.mp (Real.continuous_exp.continuousAt
    (x:=(0:ℝ))) ε hε
  filter_upwards [len_top.eventually (Metric.tendstoUniformlyOn_iff.mp (leg_delta h) δ hδ)] with w hw
  intro t ht
  rw [eta_exp h w ht,←Real.exp_zero,dist_comm]
  exact H (by rw [dist_comm];exact hw t ht)

end
end LinIsing.UISDC.RealSpin.Curve
