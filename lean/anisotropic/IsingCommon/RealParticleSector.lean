import IsingCommon.RealTuplePair
import IsingCommon.RealParticleFactors

/-! The exact sector formula at every width. -/
namespace LinIsing.UISDC.RealSpin.Particles
noncomputable section
open Curve Spin RealPlane PhysicalResidues External Mesh
open scoped BigOperators
variable {d : ℕ} {q : Phase} {x y : ℝ}

def common (q : Phase) (x y : ℝ) (a w d : ℕ) :=
  realPrefix q (realP x y) * (evenFan w).Rt x y * (evenFan w).ft x y ^ (a+d)

def term (q : Phase) (x y : ℝ) (a : ℕ) (b : ℤ) (w d : ℕ) :=
  if parity q d then
    common q x y a w d * average (len w) (corrected (d:=d) x y a b w) / d.factorial
  else 0

theorem actual_tuple (h : realPhase q x y) (a : ℕ) (b : ℤ)
    (w : ℕ) (i : Fin d → Fin (len w)) :
    ((evenFan w).positiveTerm q x y a (b:Side w).val (List.ofFn i)).re =
      common q x y a w d * corrected x y a b w (fun j => pAngle (len w) (i j)) /
      (len w:ℝ)^d := by
  have k (s t : Fin (len w)) : (evenFan w).Kt x y s t =
      realSitePair x y (pAngle (len w) s) (pAngle (len w) t) := continuum_K x y _ _
  have p (s : Fin (len w)) : (evenFan w).rt x y s = trueR x y (pAngle (len w) s) := rfl
  have r (s : Fin (len w)) : (evenFan w).θ s = pAngle (len w) s := rfl
  simp only [Fan.positiveTerm,waveTerm,weightTerm,List.map_ofFn,Fin.prod_ofFn,
    Function.comp_apply,pair_tuple,continuum_W h,k,p,r,←Complex.ofReal_pow,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero]
  rw [wave_cos b i]
  simp only [Finset.prod_mul_distrib,Fin.prod_const,common,corrected,weighted,realSiteBase,
    trueH,trueR,pow_add,div_pow,mul_pow]
  ring

theorem sector_formula (h : realPhase q x y) (a : ℕ) (b : ℤ) (w d : ℕ) :
    ∑ t ∈ sector (len w) d,(if parity q t.length then
      ((evenFan w).positiveTerm q x y a (b:Side w).val t).re else 0) = term q x y a b w d := by
  let Y := fun t => ((evenFan w).positiveTerm q x y a (b:Side w).val t).re
  have hp (u t) (e : u.Perm t) : Y u = Y t := congrArg Complex.re (positive_perm _ _ _ _ _ _ _ _ e)
  have hd (u) (e : ¬u.Nodup) : Y u = 0 := by dsimp [Y];rw [positive_diag _ _ _ _ _ _ _ e];rfl
  rw [term]
  split
  next pd =>
    trans ∑ t ∈ sector (len w) d,Y t
    · exact Finset.sum_congr rfl fun t ht => ite_eq_left (by rw [(sector_mem.mp ht).2];exact pd)
    rw [tuple_sector Y d hp hd,average,mul_div_assoc',Finset.mul_sum]
    congr 1
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun i _ => actual_tuple h a b w i)
  next pd =>
    exact Finset.sum_eq_zero fun t ht => ite_eq_right (by rw [(sector_mem.mp ht).2];exact pd)

end
end LinIsing.UISDC.RealSpin.Particles
