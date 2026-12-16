import IsingCommon.RealPositiveBranch

/-! Full-grid products at the exceptional signed zero mode. -/
namespace LinIsing.UISDC.RealSpin.Curve.Fan
noncomputable section
open External Spin Finset
open scoped BigOperators Real
variable {m n : ℕ} [NeZero m] [NeZero n] {q : Phase} {x y : ℝ} (u : Fan m n)

def reduced (x y r : ℝ) := ∏ i ∈ u.rest,(1-r*u.rp x y i)
def restProd (x y : ℝ) := ∏ i ∈ u.rest,u.rp x y i
def cosP := ∏ i ∈ u.rest, (1-Real.cos (u.θ i))
def cosA := ∏ i, (1-Real.cos (u.φ i))

theorem extend (v : Fin n → ℝ) : ∏ i,v i = v u.z * ∏ i ∈ u.rest,v i :=
  (Finset.mul_prod_erase _ _ (mem_univ _)).symm

theorem rest_card : u.rest.card + 1 = n := by
  rw [rest,card_erase_add_one (mem_univ _),card_univ,Fintype.card_fin]

theorem rest_even (k : ℝ → ℝ) (hk : ∀ θ,k (-θ) = k θ) :
    ∏ i ∈ u.rest,k (u.θ i) = k π * (∏ i ∈ univ.erase 0,k (u.X false i))^2 := by
  have a : ∏ i,(if i=u.z then 1 else k (u.θ i)) = ∏ i ∈ u.rest,k (u.θ i) := by
    rw [u.extend,show (if u.z=u.z then 1 else k (u.θ u.z)) = 1 by simp,one_mul]
    apply Finset.prod_congr rfl
    intro i hi
    simp only [(mem_erase.mp hi).1,ite_false]
  rw [←a,u.split_prod,←Finset.mul_prod_erase _ _ (mem_univ (0:Fin m))]
  have t : (∏ i, if u.r i = u.z then 1 else k (u.θ (u.r i))) =
      k π * ∏ i ∈ univ.erase 0,k (u.X false i) := by
    rw [←Finset.mul_prod_erase _ _ (mem_univ (0:Fin m)),u.rzero]
    simp only [z,(u.lr_ne _ _).symm,ite_false]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    rw [u.lneg (mem_erase.mp hi).1,hk,X_E]
  rw [t,show (if u.l 0=u.z then 1 else k (u.θ (u.l 0))) = 1 by simp [z],one_mul]
  rw [mul_left_comm,_root_.sq]
  congr 2
  apply Finset.prod_congr rfl
  intro i hi
  have b : u.l i ≠ u.z := u.linj.ne (mem_erase.mp hi).1
  simp only [b,ite_false,X_E]

theorem cos_ratio : (n:ℝ)^2 * u.cosA = 2*u.cosP := by
  have a := u.node_formula false 0
  have p := Cauchy.node_ne (u.ainj false) 0
  simp only [Cauchy.value,Cauchy.node,A,X_E,u.lzero,Real.cos_zero,endSign,mult,
    ite_true,halfBasis,c_zero,B,one_pow,mul_one,one_mul] at a p
  have t : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp at a
  have b := u.rest_even (fun θ => 1-Real.cos θ) (by simp)
  have c := u.Y_prod (fun θ => 1-Real.cos θ) (by simp)
  rw [cosA,cosP,b,c,Real.cos_pi,sub_neg_eq_add]
  simp only [X_E]
  rw [←mul_pow,mul_comm (n:ℝ),a]
  ring

theorem rest_rt (x y : ℝ) : ∏ i ∈ u.rest,u.rt x y i = u.restProd x y :=
  Finset.prod_congr rfl fun _ hi => u.rt_rp x y (mem_erase.mp hi).1

theorem rev_signed (x y r : ℝ) :
    Cauchy.rev (u.rp x y) r = (1-r*u.rp x y u.z)*u.reduced x y r := u.extend _
theorem rev_true (x y r : ℝ) :
    Cauchy.rev (u.rt x y) r = (1-r*u.rt x y u.z)*u.reduced x y r := by
  rw [Cauchy.rev,u.extend]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [u.rt_rp x y (mem_erase.mp hi).1]

theorem reduced_pos (h : realPhase q x y) (θ : ℝ) : 0 < u.reduced x y (rad x y θ) :=
  Finset.prod_pos fun _ hi => pole_positive h θ (u.theta_ne (mem_erase.mp hi).1)

theorem reduced_small (h : realPhase q x y) {t : ℝ} (ht : t < 1) :
    0 < u.reduced x y t := Finset.prod_pos (u.rpr h t ht)

theorem rest_pos (h : realPhase q x y) : 0 < u.restProd x y := Finset.prod_pos fun i _ => u.rp_pos h.1 _ i

theorem reduced_mul (h : realPhase .high x y) :
    u.reduced x y (u.rp x y u.z) * u.reduced x y (u.rt x y u.z) =
      (2*realB x y)^u.rest.card * u.restProd x y * u.cosP := by
  rw [reduced,reduced,←Finset.prod_mul_distrib,u.rp_zero,u.rt_zero]
  have a : ∏ i ∈ u.rest,2*realB x y * u.rp x y i * (1-Real.cos (u.θ i)) =
      (2*realB x y)^u.rest.card * u.restProd x y * u.cosP := by
    rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const];rfl
  rw [←a]
  exact Finset.prod_congr rfl fun _ _ => cross_base h _

theorem anti_mul (h : realPhase .high x y) :
    Cauchy.rev (u.ra x y) (u.rp x y u.z) * Cauchy.rev (u.ra x y) (u.rt x y u.z) =
      (2*realB x y)^n * (∏ i,u.ra x y i) * u.cosA := by
  rw [Cauchy.rev,Cauchy.rev,←Finset.prod_mul_distrib,u.rp_zero,u.rt_zero]
  have a : ∏ i,2*realB x y * u.ra x y i * (1-Real.cos (u.φ i)) =
      (2*realB x y)^n * (∏ i,u.ra x y i) * u.cosA := by
    rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,card_univ,Fintype.card_fin];rfl
  rw [←a]
  exact Finset.prod_congr rfl fun _ _ => cross_base h _

end
end LinIsing.UISDC.RealSpin.Curve.Fan
