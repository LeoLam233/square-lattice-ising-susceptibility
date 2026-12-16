import IsingCommon.RealSwitchProducts

/-! The two reciprocal zero-mode weights. The factor in the full-grid
cosine product is essential: the two extremal periodic nodes each occur once. -/
namespace LinIsing.UISDC.RealSpin.Curve.Fan
noncomputable section
open External Spin Finset
open scoped BigOperators
variable {m n : ℕ} [NeZero m] [NeZero n] {q : Phase} {x y : ℝ} (u : Fan m n)

def Ws (x y : ℝ) := density (realB x y) (u.rp x y) (u.ra x y)
def Wt (x y : ℝ) := density (realB x y) (u.rt x y) (u.ra x y)
def Kp (x y : ℝ) := matrixPair (realB x y) (u.rp x y) u.θ
def Kt (x y : ℝ) := matrixPair (realB x y) (u.rt x y) u.θ
def fs (x y : ℝ) := scaleRatio (u.rp x y) (u.ra x y)
def ft (x y : ℝ) := scaleRatio (u.rt x y) (u.ra x y)
def baseWeight (x y r L : ℝ) := 2*Real.sqrt (realB x y)*r*L * u.reduced x y r /
  ((n:ℝ) * Cauchy.rev (u.ra x y) r)

theorem fs_pos (h : realPhase q x y) : 0 < u.fs x y := by
  rw [fs,u.scale_eq h];exact u.scale_pos h

theorem raProd_pos (h : realPhase q x y) : 0 < ∏ j,u.ra x y j :=
  Finset.prod_pos fun i _ => u.ra_pos h.1 y i

theorem ft_pos (h : realPhase q x y) : 0 < u.ft x y :=
  Real.sqrt_pos.mpr (div_pos (u.raProd_pos h) (Finset.prod_pos fun i _ => u.rt_pos _ _ i))

theorem fs_sq (h : realPhase q x y) :
    u.fs x y ^ 2 = (∏ j,u.ra x y j) / (u.rp x y u.z * u.restProd x y) := by
  rw [fs,scaleRatio,u.extend (u.rp x y)]
  exact Real.sq_sqrt (div_pos (u.raProd_pos h)
    (mul_pos (u.rp_pos h.1 _ _) (u.rest_pos h))).le

theorem ft_sq (h : realPhase q x y) :
    u.ft x y ^ 2 = (∏ j,u.ra x y j) / (u.rt x y u.z * u.restProd x y) := by
  rw [ft,scaleRatio,u.extend (u.rt x y),u.rest_rt]
  exact Real.sq_sqrt (div_pos (u.raProd_pos h)
    (mul_pos (u.rt_pos _ _ _) (u.rest_pos h))).le

theorem scale_switch (h : realPhase .high x y) : u.ft x y = u.fs x y * u.rp x y u.z := by
  have a := u.rp_pos h.1 y u.z
  apply (pow_left_inj₀ (u.ft_pos h).le (mul_pos (u.fs_pos h) a).le (show 2≠0 by decide)).mp
  rw [u.ft_sq h,mul_pow,u.fs_sq h,u.z_inv h]
  have p := u.rest_pos h
  field_simp

theorem scale_mul (h : realPhase .high x y) :
    u.fs x y * u.ft x y = (∏ j,u.ra x y j) / u.restProd x y := by
  rw [u.scale_switch h,←mul_assoc,←_root_.sq,u.fs_sq h]
  have a := u.rp_pos h.1 y u.z
  have b := u.rest_pos h
  field_simp

theorem Ws_eq (h : realPhase q x y) :
    u.Ws x y u.z = u.baseWeight x y (u.rp x y u.z) (u.fs x y) := by
  have a : 0 < u.reduced x y (u.rp x y u.z) := u.reduced_pos h _
  have b : 0 < |1-u.rp x y u.z^2| := abs_pos.mpr (diag_ne h _)
  rw [Ws,density,eta,u.rev_signed,abs_mul,abs_of_pos a,←_root_.sq,baseWeight,fs]
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp

theorem Wt_eq (h : realPhase q x y) :
    u.Wt x y u.z = u.baseWeight x y (u.rt x y u.z) (u.ft x y) := by
  have a := u.reduced_small h (u.rt_small h u.z)
  have b : 0 < |1-u.rt x y u.z^2| := abs_pos.mpr (by
    rw [_root_.sq]
    exact (pole_small (u.rt_small h _) (u.rt_small h _) (u.rt_pos _ _ _)).ne')
  rw [Wt,density,eta,u.rev_true,abs_mul,abs_of_pos a,←_root_.sq,baseWeight,ft]
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp

theorem zero_product (h : realPhase .high x y) : u.Ws x y u.z * u.Wt x y u.z = 1 := by
  have ht := u.rp_pos h.1 y u.z
  have a : 0 < Cauchy.rev (u.ra x y) (u.rp x y u.z) :=
    Finset.prod_pos (s:=univ) fun i _ => pole_positive h (u.θ u.z) (u.angleA_ne i)
  have b : 0 < Cauchy.rev (u.ra x y) (u.rt x y u.z) :=
    Finset.prod_pos (s:=univ) fun i _ => pole_small (u.rt_small h _) (u.ra_small h i) (u.ra_pos h.1 _ _)
  have p := u.rest_pos h
  have hn := NeZero.pos n
  rw [u.Ws_eq h,u.Wt_eq h,baseWeight,baseWeight,div_mul_div_comm]
  apply (div_eq_iff (by positivity)).mpr
  have e : u.rp x y u.z * u.rt x y u.z = 1 := by rw [u.z_inv h,mul_inv_cancel₀ ht.ne']
  calc
    _ = 4 * Real.sqrt (realB x y)^2 * (u.rp x y u.z*u.rt x y u.z) *
        (u.fs x y*u.ft x y) * (u.reduced x y (u.rp x y u.z)*u.reduced x y (u.rt x y u.z)) := by ring
    _ = _ := by
      rw [e,Real.sq_sqrt (beta_pos h).le,u.scale_mul h,u.reduced_mul h,one_mul,
        mul_mul_mul_comm (n:ℝ) _ (n:ℝ),u.anti_mul h,←_root_.sq,
        show (2*realB x y)^n=(2*realB x y)^u.rest.card * (2*realB x y) by
          rw [←pow_succ,u.rest_card]]
      field_simp
      linear_combination -2*realB x y * (∏ i,u.ra x y i) * (2*realB x y)^u.rest.card * u.cos_ratio

end
end LinIsing.UISDC.RealSpin.Curve.Fan
