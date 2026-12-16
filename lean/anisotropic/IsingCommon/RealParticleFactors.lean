import IsingCommon.RealParticleProfile

/-! Exact finite-to-continuum normalization: residue of the periodic
momentum, the pair denominator and the one-body density. -/
namespace LinIsing.UISDC.RealSpin.Particles
noncomputable section
open Curve Spin RealPlane PhysicalResidues External
open scoped BigOperators
variable {n d : ℕ} [NeZero n] {q : Phase} {x y : ℝ}

theorem residue_power {z : ℂ} (h : z^n = 1) (b : ℤ) :
    z ^ (b : ZMod n).val = z ^ b := by
  have hz : z ≠ 0 := by
    intro e
    rw [e,zero_pow (NeZero.ne n)] at h
    exact zero_ne_one h
  let k := (b : ZMod n).val
  have e : (n:ℤ) ∣ (k:ℤ)-b := (ZMod.intCast_eq_intCast_iff_dvd_sub b k n).mp (by
    rw [Int.cast_natCast];exact (ZMod.natCast_zmod_val _).symm)
  obtain ⟨m,hm⟩ := e
  change z^k = z^b
  rw [←zpow_natCast,sub_eq_iff_eq_add.mp hm,zpow_add₀ hz,zpow_mul,zpow_natCast,h,
    one_zpow,one_mul]

theorem wave_cos (b : ℤ) (i : Fin d → Fin n) :
    ((∏ j,phase (pAngle n (i j)))^(b:ZMod n).val).re =
      Real.cos ((b:ℝ)*∑ j,pAngle n (i j)) := by
  have a : (∏ j,phase (pAngle n (i j)))^n=1 := by
    rw [←Finset.prod_pow]
    exact Finset.prod_eq_one fun j _ => p_pow _
  have c : (∏ j,phase (pAngle n (i j))) = phase (∑ j,pAngle n (i j)) := by
    rw [phase_as_exp,Complex.ofReal_sum,←Finset.sum_neg_distrib,Finset.sum_mul,Complex.exp_sum]
    simp only [phase_as_exp]
  rw [residue_power a b,c,phase_as_exp,←Complex.exp_int_mul,
    show (b:ℂ) * (-((∑ j,pAngle n (i j):ℝ):ℂ) * Complex.I) =
      -(((b:ℝ)*∑ j,pAngle n (i j):ℝ):ℂ) * Complex.I by push_cast;ring,←phase_as_exp]
  rw [phase,Complex.sub_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im,
    Complex.ofReal_im]
  ring

theorem hyperbolic_squared (u v : ℝ) :
    Real.sinh ((u+v)/2)^2 =
      (1-Real.exp (-u)*Real.exp (-v))^2 / (4*Real.exp (-u)*Real.exp (-v)) := by
  have a : Real.exp (-u)*Real.exp (-v) = (Real.exp ((u+v)/2))⁻¹^2 := by
    rw [←Real.exp_add,←neg_add,Real.exp_neg,inv_pow,←Real.exp_nat_mul]
    norm_num
    ring
  rw [show 4*Real.exp (-u)*Real.exp (-v)=4*(Real.exp (-u)*Real.exp (-v)) from mul_assoc ..,
    a,Real.sinh_eq,Real.exp_neg]
  have h := Real.exp_pos ((u+v)/2)
  field_simp
  ring

theorem continuum_K (x y θ φ : ℝ) :
    pair (realB x y) (trueR x y θ) (trueR x y φ) θ φ = realSitePair x y θ φ := by
  rw [realSitePair,hyperbolic_squared,pair,trueR,trueR,div_div_eq_mul_div]
  ring

theorem continuum_W (h : realPhase q x y) (w : ℕ) (i : Fin (len w)) :
    (evenFan w).Wt x y i =
      ((evenFan w).ft x y * Real.sqrt (realB x y) / (len w:ℝ)) *
      leg x y w (pAngle (len w) i) * (1/trueH x y (pAngle (len w) i)) := by
  let t := trueR x y (pAngle (len w) i)
  have hp : 0 < 1-t^2 := by rw [_root_.sq]; exact radial_pole h (radial_mem h _) _
  have ht : 0 < t := trueR_pos _ _ _
  rw [Fan.Wt,density,←trueMass]
  change 2*Real.sqrt (realB x y)*t*(evenFan w).ft x y*leg x y w (pAngle (len w) i) /
    ((len w:ℝ)*|1-t^2|) = _ * (1/((t⁻¹-t)/2))
  rw [abs_of_pos hp,show t⁻¹-t = (1-t^2)/t by field_simp]
  field_simp

end
end LinIsing.UISDC.RealSpin.Particles
