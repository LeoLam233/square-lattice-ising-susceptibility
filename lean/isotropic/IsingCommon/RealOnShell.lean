import IsingCommon.RealTransfer
import IsingCommon.RealTwists

/-! Diagonalization on the Ising spectral curve, including a signed zero
mode. The two scalar equations express dispersion and the half-angle phase. -/
namespace LinIsing.UISDC.RealSpin.Spin
noncomputable section
open Matrix CAR Matching
open scoped Matrix BigOperators
variable {n : ℕ}

def diagonalTerm (x y : Boost) (z : ℂ) :=
  x.c * (y.c^2+y.s^2) - x.s*y.c*y.s*(z+star z)
def phaseTerm (x y : Boost) (z : ℂ) :=
  2*y.c*y.s*x.c - x.s*(y.c^2*z+y.s^2*star z)

theorem conj_phaseTerm (x y : Boost) (z : ℂ) :
    star (phaseTerm x y z) = 2*y.c*y.s*x.c - x.s*(y.c^2*star z+y.s^2*z) := by
  simp only [phaseTerm,star_sub,star_mul,star_add,star_pow,star_star,star_ofNat,
    Boost.star_c,Boost.star_s]
  ring

theorem mixP_eq (x y : Boost) {z : ℂ} (hz : z*star z=1) (a b : ℂ) :
    mixP x y z a b = diagonalTerm x y z * a - star z * phaseTerm x y z * b := by
  have zi : z⁻¹ = star z := inv_eq_of_mul_eq_one_right hz
  simp only [mixP,rotP,rotQ,zi,inv_neg,inv_one,show x.u^2+x.v^2=x.c by rfl,
    show 2*x.u*x.v=x.s by rfl,
    show y.u^2+y.v^2=y.c by rfl,show 2*y.u*y.v=y.s by rfl]
  unfold diagonalTerm phaseTerm
  linear_combination (y.s^2*x.c*a - x.s*y.c^2*b)*hz

theorem mixQ_eq (x y : Boost) {z : ℂ} (hz : z*star z=1) (a b : ℂ) :
    mixQ x y z a b = diagonalTerm x y z * b - z * star (phaseTerm x y z) * a := by
  have zi : z⁻¹ = star z := inv_eq_of_mul_eq_one_right hz
  simp only [mixQ,rotP,rotQ,zi,inv_neg,inv_one,show x.u^2+x.v^2=x.c by rfl,
    show 2*x.u*x.v=x.s by rfl,
    show y.u^2+y.v^2=y.c by rfl,show 2*y.u*y.v=y.s by rfl]
  rw [conj_phaseTerm]
  unfold diagonalTerm
  linear_combination (y.s^2*x.c*b - x.s*y.c^2*a)*hz

structure Shell (x y : Boost) (z a r : ℂ) : Prop where
  real : star r = r
  ne : r ≠ 0
  diag : diagonalTerm x y z = (r⁻¹+r)/2
  half : star z * phaseTerm x y z = (r⁻¹-r)/2 * a^2

namespace Shell
variable {x y : Boost} {z a r : ℂ} (h : Shell x y z a r)
include h

theorem evalP (hz : z * star z = 1) (ha : a * star a = 1) :
    mixP x y z a (-star a) = r⁻¹ * a := by
  rw [mixP_eq _ _ hz,h.diag,h.half]
  linear_combination (r⁻¹-r)/2 * a * ha

theorem evalQ (hz : z * star z = 1) (ha : a * star a = 1) :
    mixQ x y z a (-star a) = r⁻¹ * (-star a) := by
  have e : z * star (phaseTerm x y z) = (r⁻¹-r)/2 * (star a)^2 := by
    have k := congrArg star h.half
    simpa only [star_mul,star_star,star_div₀,star_sub,star_inv₀,star_ofNat,h.real,
      star_pow,mul_comm] using k
  rw [mixQ_eq _ _ hz,h.diag,e]
  linear_combination -(r⁻¹-r)/2 * star a * ha

theorem eigen {τ : Twist} (hz : z * star z = 1) (ha : a * star a = 1) (ht : z^n = τ.sign) :
    transfer x y n τ * ann n z a = r⁻¹ • (ann n z a * transfer x y n τ) := by
  rw [ann,transfer_wave _ _ _ ht (left_ne_zero_of_mul_eq_one hz),h.evalP hz ha,h.evalQ hz ha,
    wave_smul,smul_mul_assoc]

end Shell

variable {x y : Boost} {τ : Twist} {z a r : Fin n → ℂ}

theorem shell_action (f : Frame z a) (ht : ∀ i, z i^n = τ.sign)
    (h : ∀ i, Shell x y (z i) (a i) (r i)) :
    Action (transfer x y n τ) (modes z a) r :=
  selfadjoint_action (transfer_adj _ _ _ _) (fun i => (h i).ne) (fun i => (h i).real)
    (fun i => (h i).eigen (f.phase i) (f.unit i) (ht i))

theorem shell_normalization (he : Even n) (f : Frame z a) (ht : ∀ i, z i^n = τ.sign)
    (h : ∀ i, Shell x y (z i) (a i) (r i)) (hp : ∀ i, 1+r i ≠ 0) :
    (ground z a * transfer x y n τ).trace ^ 2 * ((List.finRange n).map r).prod = 1 := by
  have rev := reversal (List.nodup_finRange n) (fun i => by simp) (by simpa using he)
  exact (shell_action f ht h).normalize (fun i => (h i).ne) hp (transfer_inv x y τ n)
    (transfer_inv' x y τ n) rev.unit rev.inv (transfer_reverse x y τ rev)
    f.system (List.nodup_finRange n) (by simp)

end
end LinIsing.UISDC.RealSpin.Spin
