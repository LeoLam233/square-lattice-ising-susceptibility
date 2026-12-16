import IsingCommon.RealFiniteNorm

/-! Full-grid variables for the signed and unsigned formulas. -/
namespace LinIsing.UISDC.RealSpin.Curve
noncomputable section
open Spin External FormFactor
open scoped BigOperators
variable {m n : ℕ} [NeZero m] [NeZero n] {q : Phase} {x y : ℝ}

def scaleRatio {n : ℕ} (p a : Fin n → ℝ) := Real.sqrt ((∏ i,a i)/(∏ i,p i))
def eta {n : ℕ} (p a : Fin n → ℝ) (t : ℝ) := |Cauchy.rev p t| / Cauchy.rev a t
def density {n : ℕ} (β : ℝ) (p a : Fin n → ℝ) (i : Fin n) :=
  2*Real.sqrt β*p i * scaleRatio p a * eta p a (p i) / ((n:ℝ)*|1-(p i)^2|)
def pair (β r t θ φ : ℝ) :=
  4*β*r*t*Real.sin ((θ-φ)/2)^2 / (1-r*t)^2
def matrixPair {n : ℕ} (β : ℝ) (p θ : Fin n → ℝ) (i j : Fin n) :=
  pair β (p i) (p j) (θ i) (θ j)

omit [NeZero n] in
theorem lambda_ratio {p a : Fin n → ℝ} (ha : ∀ i,0 < a i) :
    lambda p / lambda a = scaleRatio p a := by
  have e (v : Fin n → ℝ) : ((List.finRange n).map v).prod = ∏ i,v i := by
    rw [←List.prod_toFinset _ (List.nodup_finRange n)]
    simp
  rw [lambda,lambda,inv_div_inv,e,e,scaleRatio,Real.sqrt_div (Finset.prod_pos fun i _ => ha i).le]

theorem pair_kernel (h : realPhase q x y) (θ ψ : ℝ) :
    kernel (point x y θ) (point x y ψ) ^ 2 =
      pair (realB x y) (rad x y θ) (rad x y ψ) θ ψ := by
  rw [kernel,div_pow,mul_pow,mul_pow,(point_law h θ).wt,(point_law h ψ).wt,pair,
    sub_div,Real.sin_sub]
  simp only [diff,den,point]
  rw [show 2 * Real.sqrt (realB x y) * rad x y θ *
      (2 * Real.sqrt (realB x y) * rad x y ψ) =
      4 * realB x y * rad x y θ * rad x y ψ by
    linear_combination 4 * rad x y θ * rad x y ψ * Real.sq_sqrt (beta_pos h).le]

namespace Fan
variable (u : Fan m n)

theorem rp_prod (h : realPhase q x y) :
    ∏ i,u.rp x y i = (ell y*u.collective x y)^2 := by
  have a := u.P_split x y id
  simp only [id_eq,u.prod_rx h] at a
  rw [a,mul_mul_mul_comm,show endRad x y (!false) * endRad x y (!true) = ell y^2 from
    endpoint_mul h.1 y,mul_pow,_root_.sq (u.collective x y)]

theorem ra_prod (x y : ℝ) :
    ∏ i,u.ra x y i = (∏ i,u.ry x y i)^2 := u.A_split x y id

theorem scale_eq (h : realPhase q x y) :
    scaleRatio (u.rp x y) (u.ra x y) = u.vacuumScale x y := by
  rw [scaleRatio,u.rp_prod h,u.ra_prod,←div_pow]
  exact Real.sqrt_sq (u.scale_pos h).le

theorem rp_rev (h : realPhase q x y) (t : ℝ) :
    Cauchy.rev (u.rp x y) t = pole (top x y) t * pole (bottom x y) t * u.interior x y t ^ 2 := by
  have a : Cauchy.rev (u.rp x y) t =
      Cauchy.rev (u.rx x y false) t * Cauchy.rev (u.rx x y true) t := u.P_split x y (pole t)
  rw [a,u.rev_rx h,u.rev_rx h,mul_mul_mul_comm,_root_.sq]
  rfl

theorem ra_rev (x y t : ℝ) :
    Cauchy.rev (u.ra x y) t = Cauchy.rev (u.ry x y) t ^ 2 := u.A_split x y (pole t)

theorem eta_eq (h : realPhase q x y) (θ : ℝ) :
    eta (u.rp x y) (u.ra x y) (rad x y θ) =
    U x y θ ^ 2 * (gap x y * |1-rad x y θ ^ 2|) * u.ratio x y (rad x y θ)^2 := by
  rw [eta,u.rp_rev h,u.ra_rev,←u_factor h,abs_mul,abs_mul,abs_mul,
    abs_of_nonneg (sq_nonneg (U x y θ)),abs_of_pos (gap_pos h),
    abs_of_nonneg (sq_nonneg (u.interior x y (rad x y θ))),ratio,div_pow,mul_div_assoc]

theorem W_eq (h : realPhase q x y) :
    u.W x y = density (realB x y) (u.rp x y) (u.ra x y) := by
  funext i
  rw [W,div_pow,amp,mul_pow,Real.sq_sqrt (mul_pos (kappa_pos h _) (u.scale_pos h)).le,
    (point_law h _).wt,density,u.scale_eq h]
  change _ = 2*Real.sqrt (realB x y)*rad x y (u.θ i)*u.vacuumScale x y*
    eta _ _ (rad x y (u.θ i)) / ((n:ℝ)*|1-rad x y (u.θ i)^2|)
  rw [u.eta_eq h,kappa,leg,show (point x y (u.θ i)).r = rad x y (u.θ i) from rfl]
  have hn := NeZero.pos n
  have hc := abs_pos.mpr (diag_ne h (u.θ i))
  have hr := rad_pos h.1 y (u.θ i)
  have b := beta_pos h
  field_simp
  rw [Real.sq_sqrt b.le]
  ring

theorem kernel_eq (h : realPhase q x y) :
    (fun i j => kernel (u.points x y i) (u.points x y j)^2) =
      matrixPair (realB x y) (u.rp x y) u.θ := by funext i j;exact pair_kernel h _ _

end Fan
end
end LinIsing.UISDC.RealSpin.Curve
