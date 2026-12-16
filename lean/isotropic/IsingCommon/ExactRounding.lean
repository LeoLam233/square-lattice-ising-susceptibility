import IsingCommon.ExactFourth
import Mathlib.Analysis.Real.Pi.Bounds

/-! The two rounded numbers in Appendix B are certified using rational
inequalities, without runtime numerical or native decision procedures. -/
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


theorem S15 : 3.872983346207416≤Real.sqrt 15 ∧ Real.sqrt 15≤3.872983346207417 :=
  ⟨Real.le_sqrt_of_sq_le (by norm_num),Real.sqrt_le_iff.mpr (by norm_num)⟩
theorem S5 : 2.236067977499789≤Real.sqrt 5 ∧ Real.sqrt 5≤2.236067977499790 :=
  ⟨Real.le_sqrt_of_sq_le (by norm_num),Real.sqrt_le_iff.mpr (by norm_num)⟩

theorem mid_range : 0.847642565162891≤mid ∧ mid≤0.847642565162892 := by
  unfold mid radius
  exact ⟨Real.le_sqrt_of_sq_le (by linarith [S15.1]),
    Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [S15.2]⟩⟩

theorem radius_range : 0.983994835632715≤Real.sqrt radius ∧
    Real.sqrt radius≤0.983994835632716 := by
  unfold radius
  exact ⟨Real.le_sqrt_of_sq_le (by linarith [S15.1]),
    Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [S15.2]⟩⟩

theorem wr_range : 0.95698416935589≤wr ∧ wr≤0.95698416935591 := by
  unfold wr
  exact ⟨Real.le_sqrt_of_sq_le (by linarith [radius_range.1,mid_range.1]),
    Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [radius_range.2,mid_range.2]⟩⟩

theorem wi_range : 0.26110560169193≤wi ∧ wi≤0.26110560169196 := by
  unfold wi
  exact ⟨Real.le_sqrt_of_sq_le (by linarith [radius_range.1,mid_range.2]),
    Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [radius_range.2,mid_range.1]⟩⟩

theorem gain_range : 3.0768330030465≤gain ∧ gain≤3.0768330030467 := by
  unfold gain
  constructor
  · calc
      (3.0768330030465:ℝ) ≤ 2*3.872983346207416^11/(86625*2.236067977499790*3.14159265358979323847^2) := by norm_num
      _ ≤ 2*Real.sqrt 15^11/(86625*Real.sqrt 5*π^2) := by gcongr; exact S15.1; exact S5.2; exact Real.pi_lt_d20.le
  · calc
      2*Real.sqrt 15^11/(86625*Real.sqrt 5*π^2) ≤ 2*3.872983346207417^11/(86625*2.236067977499789*3.14159265358979323846^2) := by
        gcongr; exact S15.2; exact S5.1; exact Real.pi_gt_d20.le
      _ ≤ (3.0768330030467:ℝ) := by norm_num

theorem B_rounding : |BStar.re-10.60054551|<0.000000005 ∧
    |BStar.im-6.05595138|<0.000000005 := by
  have hp : 0≤gain := (by norm_num : (0:ℝ)≤3.0768330030465).trans gain_range.1
  have hl : 3.872983346207416*0.95698416935589-0.26110560169196 ≤ Real.sqrt 15*wr-wi :=
    sub_le_sub (mul_le_mul S15.1 wr_range.1 (by norm_num) (by positivity)) wi_range.2
  have hu : Real.sqrt 15*wr-wi ≤ 3.872983346207417*0.95698416935591-0.26110560169193 :=
    sub_le_sub (mul_le_mul S15.2 wr_range.2 (by unfold wr;positivity) (by norm_num)) wi_range.1
  have il : 0.95698416935589+3.872983346207416*0.26110560169193 ≤ wr+Real.sqrt 15*wi :=
    add_le_add wr_range.1 (mul_le_mul S15.1 wi_range.1 (by norm_num) (by positivity))
  have iu : wr+Real.sqrt 15*wi ≤ 0.95698416935591+3.872983346207417*0.26110560169196 :=
    add_le_add wr_range.2 (mul_le_mul S15.2 wi_range.2 (by unfold wi;positivity) (by norm_num))
  rw [B_components.1,B_components.2,abs_lt,abs_lt]
  constructor
  · have h1:=mul_le_mul gain_range.1 hl (by norm_num) hp
    have h2:=mul_le_mul gain_range.2 hu ((by norm_num : (0:ℝ)≤
      3.872983346207416*0.95698416935589-0.26110560169196).trans hl) (by norm_num)
    constructor <;> linarith
  · have h1:=mul_le_mul gain_range.1 il (by norm_num) hp
    have h2:=mul_le_mul gain_range.2 iu (by unfold wr wi;positivity) (by norm_num)
    constructor <;> linarith

end
end LinIsing.ISO.Sharp.Five

