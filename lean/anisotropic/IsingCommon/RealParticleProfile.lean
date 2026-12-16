import IsingCommon.RealParticleBound

/-! Uniformly varying particle profiles and the exact continuum integral.
No implicit factor of two comes from folding the grid. -/
namespace LinIsing.UISDC.RealSpin.Particles
noncomputable section
open Curve External PhysicalResidues Mesh Filter Set MeasureTheory Spin
open scoped BigOperators Real Topology Filter
variable {q : Phase} {x y : ℝ} {d : ℕ}

def budget (x y : ℝ) := Real.sqrt (realB x y)/trueH x y 0
def weighted (x y : ℝ) (a : ℕ) (b : ℤ) (z : Fin d → ℝ) :=
  Real.sqrt (realB x y)^d *
   (realSiteBase x y a z * Real.cos ((b:ℝ)*(∑ j,z j)))
def leg (x y : ℝ) (w : ℕ) (θ : ℝ) :=
  eta ((evenFan w).rt x y) ((evenFan w).ra x y) (trueR x y θ)
def corrected (x y : ℝ) (a : ℕ) (b : ℤ) (w : ℕ) (z : Fin d → ℝ) :=
  (∏ i,leg x y w (z i)) * weighted x y a b z

theorem budget_pos (h : realPhase q x y) : 0 < budget x y :=
  div_pos (Real.sqrt_pos.mpr (Curve.beta_pos h)) (trueH_pos h _)

theorem weighted_bound (h : realPhase q x y) (a : ℕ) (b : ℤ) (z : Fin d → ℝ) :
    |weighted x y a b z| ≤ budget x y ^ d := by
  rw [weighted,abs_mul,abs_mul,abs_pow,abs_of_nonneg (Real.sqrt_nonneg _),
    budget,div_pow,div_eq_mul_inv,←inv_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
  simpa only [one_div] using base_bound h a z

theorem leg_limit (h : realPhase q x y) (i : Fin d) :
    Tendsto (fun p : ℕ × (Fin d → ℝ) => leg x y p.1 (p.2 i))
      (atTop ×ˢ 𝓟 (closed d)) (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  apply eventually_prod_principal_iff.mpr
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (eta_limit h) ε hε] with w hw
  intro z _
  rw [dist_comm]
  exact hw _ (radial_mem h _)

theorem leg_product (h : realPhase q x y) (d : ℕ) :
    Tendsto (fun p : ℕ × (Fin d → ℝ) => ∏ i, leg x y p.1 (p.2 i))
      (atTop ×ˢ 𝓟 (closed d)) (𝓝 1) := by
  simpa only [Finset.prod_const_one] using
    tendsto_finsetProd (f:=fun i (p : ℕ × (Fin d → ℝ)) => leg x y p.1 (p.2 i))
      (a:=fun _ => (1:ℝ)) Finset.univ (fun i _ => leg_limit h i)

theorem corrected_limit (h : realPhase q x y) (a : ℕ) (b : ℤ) (d : ℕ) :
    TendstoUniformlyOn (corrected (d:=d) x y a b) (weighted x y a b) atTop (closed d) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hb := pow_pos (budget_pos h) d
  have e := Metric.tendsto_nhds.mp (leg_product h d) (ε / budget x y ^ d) (div_pos hε hb)
  filter_upwards [eventually_prod_principal_iff.mp e] with w hw
  intro z hz
  have k := hw z hz
  rw [Real.dist_eq] at k
  rw [dist_comm,Real.dist_eq,corrected,←sub_one_mul,abs_mul]
  exact (mul_le_mul_of_nonneg_left (weighted_bound h a b z) (abs_nonneg _)).trans_lt
    ((lt_div_iff₀ hb).mp k)

theorem continuous_weighted (h : realPhase q x y) (a : ℕ) (b : ℤ) (d : ℕ) :
    Continuous (@weighted d x y a b) := by
  apply continuous_const.mul
  exact (real_site_continuous q h d a).mul (by fun_prop)

theorem corrected_average (h : realPhase q x y) (a : ℕ) (b : ℤ) (d : ℕ) :
    Tendsto (fun w => average (len w) (corrected (d:=d) x y a b w)) atTop
      (𝓝 (integralMean (@weighted d x y a b))) :=
  varying_riemann (continuous_weighted h a b d) (corrected_limit h a b d)

theorem physical_mean (h : realPhase q x y) (a : ℕ) (b : ℤ) (d : ℕ) :
    integralMean (@weighted d x y a b) / d.factorial =
      publishedSiteParticle x y (a,b) d := by
  unfold integralMean weighted
  rw [integral_const_mul,Real.sqrt_eq_rpow,
    ←Real.rpow_mul_natCast (Curve.beta_pos h).le,show (1/2:ℝ)*d=(d:ℝ)/2 by ring]
  simp only [publishedSiteParticle,Int.natAbs_natCast,realSiteBase,realSitePair]
  rw [show Real.rpow (realB x y) ((d:ℝ)/2) = (realB x y)^((d:ℝ)/2) from rfl]
  ring

end
end LinIsing.UISDC.RealSpin.Particles
