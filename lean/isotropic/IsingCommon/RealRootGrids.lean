import IsingCommon.RealAngleGrid
import IsingCommon.RealCylinderTrace

/-! Explicit periodic and antiperiodic grids, with opposite momenta paired.
This proves existence of the first thermodynamic limit for every fixed
width, without an external expansion or spectral input. -/
namespace LinIsing.UISDC.RealSpin.Curve
noncomputable section
open Spin Spin.Matching RealPlane Filter
open scoped Topology Real

def angle (n : ℕ) (t : ℝ) (k : ℤ) := ((k:ℝ)+t)*(2*Real.pi)/(n:ℝ)
def posIndex {n : ℕ} (i : Fin n) : ℤ :=
  if 2*i.val ≤ n then i.val else ((n/2:ℕ):ℤ) - (i.val:ℤ)
def antiIndex {n : ℕ} (i : Fin n) : ℤ :=
  if 2*i.val < n then i.val else ((n/2:ℕ):ℤ) - 1 - (i.val:ℤ)
def pAngle (n : ℕ) (i : Fin n) := angle n 0 (posIndex i)
def aAngle (n : ℕ) (i : Fin n) := angle n (1/2) (antiIndex i)

variable {n : ℕ} [NeZero n]

theorem phase_congr {a b : ℝ} (h : phase a = phase b) :
    ∃ k : ℤ,b-a = k * (2*Real.pi) := by
  rw [phase_as_exp,phase_as_exp,Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨k,h⟩ := h
  have e := congrArg Complex.im h
  simp [Complex.mul_im] at e
  exact ⟨k,by linarith⟩

theorem angle_pow (t : ℝ) (k : ℤ) :
    phase (angle n t k)^n = Complex.exp (-(t:ℂ)*(2*Real.pi*Complex.I)) := by
  rw [phase_as_exp,←Complex.exp_nat_mul]
  have h : (n:ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  have e : (n:ℂ)*(-(angle n t k:ℂ)*Complex.I) =
      ((-k:ℤ):ℂ)*(2*Real.pi*Complex.I) + (-(t:ℂ)*(2*Real.pi*Complex.I)) := by
    unfold angle
    push_cast
    field_simp
    ring
  rw [e,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,one_mul]

theorem angle_inj (t : ℝ) {i j : ℤ} (hi : -((n:ℕ):ℤ)<j-i) (hj : j-i<(n:ℤ))
    (h : phase (angle n t i) = phase (angle n t j)) : i=j := by
  obtain ⟨k,hk⟩ := phase_congr h
  have a : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have e : (j:ℝ)-i=k*(n:ℝ) := by
    unfold angle at hk
    field_simp at hk
    linarith
  have u : j-i=k*(n:ℤ) := by exact_mod_cast e
  rcases lt_trichotomy k 0 with neg|zero|pos
  · have h' := mul_le_mul_of_nonneg_right (show k ≤ -1 by omega) (Int.natCast_nonneg n)
    omega
  · rw [zero,zero_mul] at u
    omega
  · have h' := mul_le_mul_of_nonneg_right (show 1 ≤ k by omega) (Int.natCast_nonneg n)
    omega

theorem p_pow (i : Fin n) : phase (pAngle n i)^n = 1 := by
  rw [pAngle,angle_pow]; simp

theorem a_pow (i : Fin n) : phase (aAngle n i)^n = -1 := by
  rw [aAngle,angle_pow]
  rw [show -((1/2:ℝ):ℂ)*(2*Real.pi*Complex.I) = -(Real.pi*Complex.I) by push_cast; ring,
    Complex.exp_neg_pi_mul_I]

theorem p_inj : Function.Injective (fun i => phase (pAngle n i)) := by
  intro i j h
  have e := angle_inj 0 (n:=n) (i:=posIndex i) (j:=posIndex j)
    (by unfold posIndex; split_ifs <;> omega) (by unfold posIndex; split_ifs <;> omega) h
  apply Fin.ext
  unfold posIndex at e
  split_ifs at e <;> omega

theorem a_inj (he : Even n) : Function.Injective (fun i => phase (aAngle n i)) := by
  intro i j h
  rcases he with ⟨k,hk⟩
  have e := angle_inj (1/2) (n:=n) (i:=antiIndex i) (j:=antiIndex j)
    (by unfold antiIndex; split_ifs <;> omega) (by unfold antiIndex; split_ifs <;> omega) h
  apply Fin.ext
  unfold antiIndex at e
  split_ifs at e <;> omega

theorem len_even (w : ℕ) : Even (len w) := ⟨w+2,by unfold len; omega⟩

variable {q : Phase} {x y : ℝ}
def antiGrid (h : realPhase q x y) (w : ℕ) :=
  anti_grid h (len_even w) (aAngle (len w)) a_pow (a_inj (len_even w))
def perGrid (h : realPhase q x y) (w : ℕ) :=
  periodic_grid h (len_even w) (pAngle (len w)) p_pow p_inj

theorem cylinder_readout (h : realPhase q x y) (w a : ℕ) (b : ℤ) :
    Tendsto (periodicPair x y (a,b) w) atTop (𝓝 (cylinderPair x y (a,b) w)) ∧
    (cylinderPair x y (a,b) w:ℂ) = (antiGrid h w).vacuumTrace a (b:Side w).val :=
  (antiGrid h w).cylinder_eq (anti_small h (len_even w) a_pow (a_inj (len_even w))) a b

theorem first_limit (h : realPhase q x y) (v : ℤ × ℤ) (w : ℕ) :
    Tendsto (periodicPair x y v w) atTop (𝓝 (cylinderPair x y v w)) := by
  obtain ⟨a,b⟩ := v
  by_cases ha : 0 ≤ a
  · have e : (a,b) = ((a.toNat:ℤ),b) := by rw [Int.toNat_of_nonneg ha]
    rw [e]
    exact (cylinder_readout h w a.toNat b).1
  · have e : (a,b) = -((( -a).toNat:ℤ),-b) := by
      simp [Int.toNat_of_nonneg (show 0 ≤ -a by omega)]
    have f : periodicPair x y (a,b) w = periodicPair x y (((-a).toNat:ℤ),-b) w :=
      funext fun l => by rw [e,periodic_neg]
    rw [cylinderPair,f]
    exact (cylinder_readout h w _ _).1

end
end LinIsing.UISDC.RealSpin.Curve
