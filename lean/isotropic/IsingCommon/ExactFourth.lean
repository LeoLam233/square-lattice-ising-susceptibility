import IsingCommon.ExactNickel

/-! Exact algebraic form of the principal fourth root on the physical
sheet, needed to certify the displayed complex decimal. -/
namespace LinIsing.ISO.Sharp.Five
noncomputable section
open Complex Filter Set MeasureTheory Metric Asymptotics
open BoundaryJets.Appendix BoundaryJets.RadialContinuation
open IsingBulk.AnisoF002.NegativeHT.Angular
open LinIsing.UISDC.Radial.Chart
open scoped BigOperators Topology Real
variable {n m : ℕ} {x q : ℝ} {σ : Sign}
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate

def radicand := 1-sStar^4
def W := radicand^(4⁻¹:ℂ)
def radius := Real.sqrt 15/4
def mid := Real.sqrt ((radius+15/32)/2)
def wr := Real.sqrt ((Real.sqrt radius+mid)/2)
def wi := Real.sqrt ((Real.sqrt radius-mid)/2)
def gain := 2*Real.sqrt 15^11/(86625*Real.sqrt 5*π^2)

theorem fourth_as_two (z : ℂ) : z^(4⁻¹:ℂ)=(z^(2⁻¹:ℂ))^(2⁻¹:ℂ) := by
  have h : (Complex.log z*(2⁻¹:ℂ)).im=z.arg/2 := by
    rw [show (2⁻¹:ℂ)=((2⁻¹:ℝ):ℂ) by norm_num,mul_im,ofReal_im,ofReal_re,log_im]
    ring
  rw [show (4⁻¹:ℂ)=2⁻¹*2⁻¹ by norm_num]
  exact Complex.cpow_mul _ (by rw [h];linarith [Complex.neg_pi_lt_arg z,Real.pi_pos])
    (by rw [h];linarith [Complex.arg_le_pi z,Real.pi_pos])

theorem radicand_re : radicand.re=15/32 := by
  rw [radicand,star_fourth]
  norm_num [Complex.div_re]

theorem radicand_im : radicand.im=7*Real.sqrt 15/32 := by
  rw [radicand,star_fourth]
  norm_num [Complex.div_im]
  ring

theorem radicand_norm : ‖radicand‖=radius := by
  have he : ‖radicand‖^2=radius^2 := by
    rw [←normSq_eq_norm_sq,normSq_apply,radicand_re,radicand_im,radius]
    nlinarith [Real.sq_sqrt (show (0:ℝ)≤15 by norm_num)]
  have hr : 0≤radius := by unfold radius;positivity
  nlinarith [norm_nonneg radicand]

theorem fourth_parts : W.re=wr ∧ W.im=wi := by
  let u:=radicand^(2⁻¹:ℂ)
  have h0 : 0≤radicand.im := by rw [radicand_im];positivity
  have hu : 0≤u.im := by rw [show u=radicand^(2⁻¹:ℂ) by rfl,cpow_inv_two_im_eq_sqrt h0];positivity
  have hsq : u^2=radicand := by
    simpa only [u,Nat.cast_ofNat] using Complex.cpow_nat_inv_pow radicand (n:=2) (by decide)
  have hrad : ‖u‖=Real.sqrt radius := by
    rw [←radicand_norm,←hsq,norm_pow,Real.sqrt_sq (norm_nonneg _)]
  have hmid : u.re=mid := by
    rw [show u=radicand^(2⁻¹:ℂ) by rfl,cpow_inv_two_re,radicand_norm,radicand_re]
    rfl
  rw [W,fourth_as_two]
  change (u^(2⁻¹:ℂ)).re=wr ∧ (u^(2⁻¹:ℂ)).im=wi
  rw [cpow_inv_two_re u,cpow_inv_two_im_eq_sqrt hu,hrad,hmid]
  exact ⟨rfl,rfl⟩

theorem B_exact : BStar=(gain:ℂ)*((Real.sqrt 15:ℂ)+I)*W := by
  have e : sStar⁻¹= (-1+I*(Real.sqrt 15:ℂ))/4 := by
    rw [Complex.inv_eq_conj star_norm,sStar]
    simp [map_ofNat]
  rw [BStar,prefactor,div_eq_mul_inv,e,coefficient,gain]
  have hi : (-I)^11=I := by
    rw [show 11=2*5+1 by rfl,pow_succ,pow_mul,neg_sq,I_sq];norm_num
  push_cast
  rw [mul_pow (-I),hi]
  change W*_ * _ * _ = _
  simp only [div_eq_mul_inv,mul_inv_rev]
  linear_combination (W*(Real.sqrt 15:ℂ)^12*(Real.sqrt 5:ℂ)⁻¹*(π:ℂ)⁻¹^2*(-2/86625))*I_sq

theorem B_components :
    BStar.re=gain*(Real.sqrt 15*wr-wi) ∧ BStar.im=gain*(wr+Real.sqrt 15*wi) := by
  rw [B_exact]
  simp [Complex.mul_re,Complex.mul_im,fourth_parts.1,fourth_parts.2]
  constructor <;> ring

end
end LinIsing.ISO.Sharp.Five

