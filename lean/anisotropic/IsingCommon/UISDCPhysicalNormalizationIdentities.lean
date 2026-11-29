import IsingCommon.UISDCComplexAngularSite

/-! Original 976–981 and 1114–1119. Compare the cylinder anisotropy and the
local compatible square roots directly with the genuine lattice coefficients. -/
namespace LinIsing.UISDC.RealLattice
noncomputable section
open Complex

theorem cylinder_anisotropy_ratio {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.tanh y * (1-Real.tanh x^2) / (Real.tanh x * (1-Real.tanh y^2)) =
      Real.sinh (2*y) / Real.sinh (2*x) := by
  have ident (a : ℝ) : 1-Real.tanh a^2 = (Real.cosh a^2)⁻¹ := by
    rw [Real.tanh_eq_sinh_div_cosh,div_pow]
    field_simp [(Real.cosh_pos a).ne']
    linarith [Real.cosh_sq_sub_sinh_sq a]
  rw [ident x,ident y,Real.tanh_eq_sinh_div_cosh,Real.tanh_eq_sinh_div_cosh,
    Real.sinh_two_mul,Real.sinh_two_mul]
  field_simp [(Real.sinh_pos_iff.mpr hx).ne',(Real.sinh_pos_iff.mpr hy).ne',
    (Real.cosh_pos x).ne',(Real.cosh_pos y).ne']

/-- For either choice of square root u of p, the compatible square root of
B is u/S. The N-particle normalization and the HT division use that same u. -/
theorem compatible_angular_normalizations (phase : Phase) {K : Coupling}
    (hK : K ∈ phaseDomain phase) (hS : S K ≠ 0) (hT : T K ≠ 0)
    {u : ℂ} (hu : u^2=p K) :
    (u / S K)^2 = T K / S K ∧
    ∀ k : ℕ,
      let n := particleIndex phase k
      let C := (u/S K)^n * (T K/S K)^ISO.pairCount n *
        Angular.coefficient n false 0 (angularEnergy K)
      globalParticle phase k K =
        (match phase with | .high => globalPrefix .high K / u | .low => globalPrefix .low K)*C := by
  have hpn : p K≠0 := mul_ne_zero hS hT
  have hun : u ≠ 0 := fun h => hpn (by rw [←hu,h];norm_num)
  constructor
  · rw [div_pow,hu,p];field_simp [hS]
  · intro k
    let n:=particleIndex phase k
    have hn : 0<n := by cases phase <;> dsimp [n,particleIndex] <;> omega
    have hC := complex_angular_site phase hK hS n hn
    have hscale :
        (u/S K)^n*(T K/S K)^ISO.pairCount n*Angular.coefficient n false 0 (angularEnergy K)
          = u^n*fullSiteSum K n := by
      rw [mul_assoc,←hC,div_pow]
      field_simp [hS]
    change globalParticle phase k K = _ * ((u/S K)^n*(T K/S K)^ISO.pairCount n*_)
    rw [hscale]
    cases phase with
    | high =>
      dsimp [globalParticle,n,particleIndex]
      rw [←hu,pow_succ u (2*k),pow_mul u 2 k]
      field_simp [hun]
    | low =>
      dsimp [globalParticle,n,particleIndex]
      rw [←hu,show 2*k+2=2*(k+1) by omega,pow_mul]
      ring

end
end LinIsing.UISDC.RealLattice
