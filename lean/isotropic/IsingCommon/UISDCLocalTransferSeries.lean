import IsingCommon.UISDCLocalTransferPowers
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! The full winding-power sums and the original sharp split at 1/h.
The estimates use the difference of a true analytic term, its first
derivative, and the two normally convergent particle/power sums. -/
namespace BoundaryJets.Tails
noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators Topology
set_option maxHeartbeats 900000

def transferScalarKernel (a h x : ℝ) : ℝ :=
  min (h*x^(1-a)) (2*x^(-a))

theorem transferScalarKernel_nonneg {a h x : ℝ} (hh : 0≤h) (hx : 0≤x) :
    0≤transferScalarKernel a h x :=
  le_min (mul_nonneg hh (Real.rpow_nonneg hx _))
    (mul_nonneg (by norm_num) (Real.rpow_nonneg hx _))

theorem transferScalarKernel_antitone {a h : ℝ} (ha : 1<a) (hh : 0≤h) :
    AntitoneOn (transferScalarKernel a h) (Ici (1 : ℝ)) := by
  intro x hx y hy hxy
  apply min_le_min
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx) hxy (by linarith)) hh
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx) hxy (by linarith)) (by norm_num)

theorem transferScalarKernel_integrable {a h : ℝ} (ha : 1<a) (hh : 0≤h) :
    IntegrableOn (transferScalarKernel a h) (Ioi (1 : ℝ)) := by
  have hm : Measurable (transferScalarKernel a h) := by
    unfold transferScalarKernel
    fun_prop
  apply ((integrableOn_Ioi_rpow_of_lt (by linarith : -a < -1) zero_lt_one).const_mul 2).mono'
    hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_of_nonneg (transferScalarKernel_nonneg hh (zero_lt_one.trans hx).le)]
  exact min_le_right _ _

theorem transferScalarKernel_summable {a h : ℝ} (ha : 1<a) (hh : 0≤h) :
    Summable (fun n : ℕ => transferScalarKernel a h (n+1 : ℕ)) := by
  have hs : Summable (fun n : ℕ => ((n+1 : ℕ) : ℝ)^(-a)) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith))
  apply (hs.mul_left 2).of_nonneg_of_le
  · exact fun n => transferScalarKernel_nonneg hh (by positivity)
  · exact fun n => min_le_right _ _

theorem transfer_scalar_split_bound {a h T : ℝ} (ha : 1<a) (hh : 0≤h) (hT : 1≤T) :
    (∑' n : ℕ,transferScalarKernel a h (n+1 : ℕ))≤
      h+h*(∫ x in (1 : ℝ)..T,x^(1-a))+2*(-T^(1-a)/(1-a)) := by
  have hTpos : 0<T := zero_lt_one.trans_le hT
  have hi := transferScalarKernel_integrable ha hh
  have hiT : IntegrableOn (transferScalarKernel a h) (Ioi T) :=
    hi.mono_set (Ioi_subset_Ioi hT)
  have hs := transferScalarKernel_summable ha hh
  have htail := AntitoneOn.tsum_comp_add_le_integral
    (f := transferScalarKernel a h) 1
    (by simpa only [Nat.cast_one] using transferScalarKernel_antitone ha hh)
    (by simpa only [Nat.cast_one] using hi)
    (fun x hx => transferScalarKernel_nonneg hh
      (zero_lt_one.trans (by simpa only [Nat.cast_one,mem_Ioi] using hx)).le)
  have hsplit := intervalIntegral.integral_interval_add_Ioi hi hiT
  have hlo : (∫ x in (1 : ℝ)..T,transferScalarKernel a h x)≤
      h*(∫ x in (1 : ℝ)..T,x^(1-a)) := by
    rw [intervalIntegral.integral_of_le hT]
    rw [← intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le hT]
    apply integral_mono_of_nonneg
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact transferScalarKernel_nonneg hh (by linarith [hx.1])
    · exact ((ContinuousOn.rpow_const continuousOn_id (fun x hx => Or.inl
        (ne_of_gt (zero_lt_one.trans_le hx.1)))).const_mul h).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · exact Filter.Eventually.of_forall (fun _ => min_le_left _ _)
  have hhi : (∫ x in Ioi T,transferScalarKernel a h x)≤2*(-T^(1-a)/(1-a)) := by
    calc
      _ ≤ ∫ x in Ioi T,2*x^(-a) := by
        apply integral_mono_of_nonneg
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          exact transferScalarKernel_nonneg hh (hTpos.trans hx).le
        · exact (integrableOn_Ioi_rpow_of_lt (by linarith : -a < -1) hTpos).const_mul 2
        · exact Filter.Eventually.of_forall (fun _ => min_le_right _ _)
      _ = _ := by
        rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith : -a < -1) hTpos]
        congr 2 <;> ring
  rw [hs.tsum_eq_zero_add]
  have hfirst : transferScalarKernel a h (((0 : ℕ)+1 : ℕ) : ℝ)≤h := by
    simpa only [transferScalarKernel,Nat.zero_add,Nat.cast_one,Real.one_rpow,mul_one] using
      (min_le_left (h*(1 : ℝ)^(1-a)) (2*(1 : ℝ)^(-a)))
  have htail' : (∑' n : ℕ,transferScalarKernel a h ((n+1+1 : ℕ) : ℝ))≤
      ∫ x in Ioi (1 : ℝ),transferScalarKernel a h x := by
    simpa only [Nat.cast_one] using htail
  calc
    _ ≤ h+∫ x in Ioi (1 : ℝ),transferScalarKernel a h x := add_le_add hfirst htail'
    _ = h+((∫ x in (1 : ℝ)..T,transferScalarKernel a h x)+
        ∫ x in Ioi T,transferScalarKernel a h x) := by rw [hsplit]
    _ ≤ h+(h*(∫ x in (1 : ℝ)..T,x^(1-a))+2*(-T^(1-a)/(1-a))) :=
      add_le_add le_rfl (add_le_add hlo hhi)
    _ = _ := by ring

theorem transfer_scalar_sqrt_modulus {h : ℝ} (hh : 0<h) (hh1 : h≤1) :
    (∑' n : ℕ,transferScalarKernel (3/2) h (n+1 : ℕ))≤6*Real.sqrt h := by
  have hT : 1≤h⁻¹ := (one_le_inv₀ hh).mpr hh1
  have hb := transfer_scalar_split_bound (a := 3/2) (h := h) (T := h⁻¹)
    (by norm_num) hh.le hT
  have hlo : (∫ x in (1 : ℝ)..h⁻¹,x^(1-(3/2 : ℝ)))=
      2*((Real.sqrt h)⁻¹-1) := by
    rw [integral_rpow (Or.inl (by norm_num : -1<1-(3/2 : ℝ)))]
    norm_num only [show (1-(3/2 : ℝ))+1=1/2 by norm_num,Real.one_rpow]
    rw [← Real.sqrt_eq_rpow,Real.sqrt_inv]
    ring
  have hpow : (h⁻¹)^(1-(3/2 : ℝ))=Real.sqrt h := by
    rw [show 1-(3/2 : ℝ)=-(1/2 : ℝ) by norm_num,
      Real.rpow_neg (inv_nonneg.mpr hh.le),← Real.sqrt_eq_rpow,Real.sqrt_inv,inv_inv]
  rw [hlo,hpow] at hb
  have hmul : h*(Real.sqrt h)⁻¹=Real.sqrt h := by
    have hs := Real.sq_sqrt hh.le
    have hn := (Real.sqrt_pos.mpr hh).ne'
    field_simp
    nlinarith
  norm_num at hb
  simp only [Nat.cast_add,Nat.cast_one] at ⊢
  nlinarith

theorem transfer_scalar_log_modulus {h : ℝ} (hh : 0<h) (hh1 : h≤1) :
    (∑' n : ℕ,transferScalarKernel 2 h (n+1 : ℕ))≤
      3*h*Real.log (Real.exp 1/h) := by
  have hT : 1≤h⁻¹ := (one_le_inv₀ hh).mpr hh1
  have hb := transfer_scalar_split_bound (a := 2) (h := h) (T := h⁻¹)
    (by norm_num) hh.le hT
  have hz : (0 : ℝ)∉uIcc 1 h⁻¹ := by
    rw [uIcc_of_le hT]
    simp only [mem_Icc,not_and_or]
    exact Or.inl (by norm_num)
  have hlo : (∫ x in (1 : ℝ)..h⁻¹,x^(1-(2 : ℝ)))=-Real.log h := by
    simp_rw [show 1-(2 : ℝ)= -1 by norm_num,Real.rpow_neg_one]
    rw [integral_inv hz,div_one,Real.log_inv]
  have hpow : (h⁻¹)^(1-(2 : ℝ))=h := by
    rw [show 1-(2 : ℝ)= -1 by norm_num,Real.rpow_neg_one,inv_inv]
  rw [hlo,hpow] at hb
  have hl := Real.log_nonpos hh.le hh1
  rw [Real.log_div (Real.exp_pos _).ne' hh.ne',Real.log_exp]
  norm_num at hb
  simp only [Nat.cast_add,Nat.cast_one] at ⊢
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hh.le hl]

end
end BoundaryJets.Tails


namespace BoundaryJets.Tails
noncomputable section
open Set Filter
open scoped BigOperators Topology
set_option maxHeartbeats 1000000

theorem transfer_pseries_summable {a : ℝ} (ha : 1<a) :
    Summable (fun l : ℕ => ((l+1 : ℕ) : ℝ)^(-a)) :=
  (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith))

theorem transfer_single_difference {f : ℂ → ℂ} {S : Set ℂ} {W a t : ℝ}
    (hW : 0≤W) (hS : Convex ℝ S)
    (hd : ∀ z∈S,DifferentiableAt ℂ f z)
    (hb : ∀ z∈S,‖f z‖≤W*t^(-a))
    (hdb : ∀ z∈S,‖deriv f z‖≤W*t^(1-a))
    {x y : ℂ} (hx : x∈S) (hy : y∈S) :
    ‖f y-f x‖≤W*transferScalarKernel a ‖y-x‖ t := by
  have hlin := hS.norm_image_sub_le_of_norm_deriv_le hd hdb hx hy
  have hsize := (norm_sub_le (f y) (f x)).trans (add_le_add (hb y hy) (hb x hx))
  unfold transferScalarKernel
  rw [mul_min_of_nonneg _ _ hW]
  apply le_min <;> nlinarith

theorem transfer_double_summable {F : ℕ → ℕ → ℂ → ℂ} {W : ℕ → ℝ}
    {a : ℝ} (ha : 1<a) (hW : Summable W)
    {z : ℂ} (hb : ∀ n l,‖F n l z‖≤W n*((l+1 : ℕ) : ℝ)^(-a)) :
    (∀ n,Summable (fun l => F n l z)) ∧
      Summable (fun n => ∑' l,F n l z) := by
  have hp := transfer_pseries_summable ha
  have hin (n : ℕ) : Summable (fun l => F n l z) :=
    (hp.mul_left (W n)).of_norm_bounded (hb n)
  refine ⟨hin,?_⟩
  apply (hW.mul_right (∑' l : ℕ,((l+1 : ℕ) : ℝ)^(-a))).of_norm_bounded
  intro n
  exact tsum_of_norm_bounded (hp.hasSum.mul_left (W n)) (hb n)

theorem transfer_double_continuousOn {F : ℕ → ℕ → ℂ → ℂ} {W : ℕ → ℝ}
    {S : Set ℂ} {a : ℝ} (ha : 1<a) (hW : Summable W)
    (hcont : ∀ n l,ContinuousOn (F n l) S)
    (hb : ∀ n l z,z∈S → ‖F n l z‖≤W n*((l+1 : ℕ) : ℝ)^(-a)) :
    ContinuousOn (fun z => ∑' n,∑' l,F n l z) S := by
  have hp := transfer_pseries_summable ha
  apply continuousOn_tsum
  · intro n
    exact continuousOn_tsum (hcont n) (hp.mul_left (W n)) (fun l z hz => hb n l z hz)
  · exact hW.mul_right (∑' l : ℕ,((l+1 : ℕ) : ℝ)^(-a))
  · intro n z hz
    exact tsum_of_norm_bounded (hp.hasSum.mul_left (W n)) (fun l => hb n l z hz)

theorem transfer_double_modulus {F : ℕ → ℕ → ℂ → ℂ} {W : ℕ → ℝ}
    {S : Set ℂ} {a : ℝ} (ha : 1<a) (hW : Summable W) (hW0 : ∀ n,0≤W n)
    (hS : Convex ℝ S) (hd : ∀ n l z,z∈S → DifferentiableAt ℂ (F n l) z)
    (hb : ∀ n l z,z∈S → ‖F n l z‖≤W n*((l+1 : ℕ) : ℝ)^(-a))
    (hdb : ∀ n l z,z∈S → ‖deriv (F n l) z‖≤W n*((l+1 : ℕ) : ℝ)^(1-a))
    {x y : ℂ} (hx : x∈S) (hy : y∈S) :
    ‖(∑' n,∑' l,F n l y)-(∑' n,∑' l,F n l x)‖≤
      (∑' n,W n)*(∑' l : ℕ,transferScalarKernel a ‖y-x‖ (l+1 : ℕ)) := by
  have hsy := transfer_double_summable ha hW (fun n l => hb n l y hy)
  have hsx := transfer_double_summable ha hW (fun n l => hb n l x hx)
  have hk := transferScalarKernel_summable ha (norm_nonneg (y-x))
  have hb' (n l : ℕ) : ‖F n l y-F n l x‖≤
      W n*transferScalarKernel a ‖y-x‖ (l+1 : ℕ) :=
    transfer_single_difference (hW0 n) hS (hd n l) (hb n l) (hdb n l) hx hy
  rw [← hsy.2.tsum_sub hsx.2]
  apply tsum_of_norm_bounded (hW.hasSum.mul_right _)
  intro n
  rw [← (hsy.1 n).tsum_sub (hsx.1 n)]
  exact tsum_of_norm_bounded (hk.hasSum.mul_left (W n)) (hb' n)

theorem transfer_double_sqrt_modulus {F : ℕ → ℕ → ℂ → ℂ} {W : ℕ → ℝ}
    {S : Set ℂ} (hW : Summable W) (hW0 : ∀ n,0≤W n)
    (hS : Convex ℝ S) (hd : ∀ n l z,z∈S → DifferentiableAt ℂ (F n l) z)
    (hb : ∀ n l z,z∈S → ‖F n l z‖≤W n*((l+1 : ℕ) : ℝ)^(-(3/2 : ℝ)))
    (hdb : ∀ n l z,z∈S → ‖deriv (F n l) z‖≤W n*((l+1 : ℕ) : ℝ)^(1-(3/2 : ℝ)))
    {x y : ℂ} (hx : x∈S) (hy : y∈S) (hxy : 0<‖y-x‖) (hxy1 : ‖y-x‖≤1) :
    ‖(∑' n,∑' l,F n l y)-(∑' n,∑' l,F n l x)‖≤
      (6*(∑' n,W n))*Real.sqrt ‖y-x‖ := by
  have h := transfer_double_modulus (a := 3/2) (by norm_num) hW hW0 hS hd hb hdb hx hy
  exact h.trans ((mul_le_mul_of_nonneg_left (transfer_scalar_sqrt_modulus hxy hxy1)
    (tsum_nonneg hW0)).trans_eq (by ring))

theorem transfer_double_log_modulus {F : ℕ → ℕ → ℂ → ℂ} {W : ℕ → ℝ}
    {S : Set ℂ} (hW : Summable W) (hW0 : ∀ n,0≤W n)
    (hS : Convex ℝ S) (hd : ∀ n l z,z∈S → DifferentiableAt ℂ (F n l) z)
    (hb : ∀ n l z,z∈S → ‖F n l z‖≤W n*((l+1 : ℕ) : ℝ)^(-(2 : ℝ)))
    (hdb : ∀ n l z,z∈S → ‖deriv (F n l) z‖≤W n*((l+1 : ℕ) : ℝ)^(1-(2 : ℝ)))
    {x y : ℂ} (hx : x∈S) (hy : y∈S) (hxy : 0<‖y-x‖) (hxy1 : ‖y-x‖≤1) :
    ‖(∑' n,∑' l,F n l y)-(∑' n,∑' l,F n l x)‖≤
      (3*(∑' n,W n))*‖y-x‖*Real.log (Real.exp 1/‖y-x‖) := by
  have h := transfer_double_modulus (a := 2) (by norm_num) hW hW0 hS hd hb hdb hx hy
  exact h.trans ((mul_le_mul_of_nonneg_left (transfer_scalar_log_modulus hxy hxy1)
    (tsum_nonneg hW0)).trans_eq (by ring))

end
end BoundaryJets.Tails


namespace BoundaryJets.Tails
noncomputable section
open Set

theorem transfer_double_lipschitz {F : ℕ → ℕ → ℂ → ℂ} {W : ℕ → ℝ}
    {S : Set ℂ} {a : ℝ} (ha : 2<a) (hW : Summable W) (hW0 : ∀ n,0≤W n)
    (hS : Convex ℝ S) (hd : ∀ n l z,z∈S → DifferentiableAt ℂ (F n l) z)
    (hb : ∀ n l z,z∈S → ‖F n l z‖≤W n*((l+1 : ℕ) : ℝ)^(-a))
    (hdb : ∀ n l z,z∈S → ‖deriv (F n l) z‖≤W n*((l+1 : ℕ) : ℝ)^(1-a))
    {x y : ℂ} (hx : x∈S) (hy : y∈S) :
    ‖(∑' n,∑' l,F n l y)-(∑' n,∑' l,F n l x)‖≤
      ((∑' n,W n)*(∑' l : ℕ,((l+1 : ℕ) : ℝ)^(1-a)))*‖y-x‖ := by
  have hp : Summable (fun l : ℕ => ((l+1 : ℕ) : ℝ)^(1-a)) := by
    convert transfer_pseries_summable (by linarith : 1<a-1) using 1
    funext l
    congr 1
    ring
  have h := transfer_double_modulus (a := a) (by linarith) hW hW0 hS hd hb hdb hx hy
  have hk := transferScalarKernel_summable (a := a) (by linarith) (norm_nonneg (y-x))
  have hb' : (∑' l : ℕ,transferScalarKernel a ‖y-x‖ (l+1 : ℕ))≤
      ‖y-x‖*(∑' l : ℕ,((l+1 : ℕ) : ℝ)^(1-a)) := by
    simpa only [transferScalarKernel,tsum_mul_left] using
      Summable.tsum_le_tsum (fun l => min_le_left (‖y-x‖*((l+1 : ℕ) : ℝ)^(1-a))
        (2*((l+1 : ℕ) : ℝ)^(-a))) hk (hp.mul_left ‖y-x‖)
  exact h.trans ((mul_le_mul_of_nonneg_left hb' (tsum_nonneg hW0)).trans_eq (by ring))

end
end BoundaryJets.Tails


namespace BoundaryJets.Tails
noncomputable section
open Set Metric Filter
open scoped Topology
set_option maxHeartbeats 700000

theorem uniform_disk_jet_bound {f : ℂ → ℂ} {z x : ℂ} {r M : ℝ}
    (hr : 0<r) (hf : AnalyticOnNhd ℂ f (closedBall z r))
    (hb : ∀ u∈closedBall z r,‖f u‖≤M) (hx : x∈closedBall z (r/2)) (j : ℕ) :
    ‖iteratedDeriv j f x‖≤(j.factorial : ℝ)*M/(r/2)^j := by
  have hsub : closedBall x (r/2)⊆closedBall z r := by
    apply closedBall_subset_closedBall'
    have h := mem_closedBall.mp hx
    linarith
  apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j (half_pos hr)
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (half_pos hr).ne']
    exact fun u hu => (hf u (hsub hu)).differentiableAt.differentiableWithinAt
  · exact fun u hu => hb u (hsub (sphere_subset_closedBall hu))

theorem uniform_disk_hasDerivAt_tsum {I : Type*} {f : I → ℂ → ℂ} {M : I → ℝ}
    {z x : ℂ} {r : ℝ} (hr : 0<r) (hM : Summable M)
    (hf : ∀ i,AnalyticOnNhd ℂ (f i) (closedBall z r))
    (hb : ∀ i u,u∈closedBall z r → ‖f i u‖≤M i)
    (hx : x∈ball z (r/2)) (j : ℕ) :
    HasDerivAt (fun u => ∑' i,iteratedDeriv j (f i) u)
      (∑' i,iteratedDeriv (j+1) (f i) x) x := by
  let B := fun k i => (k.factorial : ℝ)*M i/(r/2)^k
  have hB (k : ℕ) : Summable (B k) := by
    convert hM.mul_left ((k.factorial : ℝ)/(r/2)^k) using 1
    funext i
    dsimp [B]
    ring
  have hjet (k : ℕ) (i : I) (u : ℂ) (hu : u∈ball z (r/2)) :
      ‖iteratedDeriv k (f i) u‖≤B k i :=
    uniform_disk_jet_bound hr (hf i) (hb i) (ball_subset_closedBall hu) k
  apply hasDerivAt_tsum_of_isPreconnected (hB (j+1)) isOpen_ball
    (convex_ball z (r/2)).isPreconnected
    (g := fun i => iteratedDeriv j (f i)) (g' := fun i => iteratedDeriv (j+1) (f i))
    (y₀ := z)
  · intro i u hu
    have ha := (hf i u (closedBall_subset_closedBall (half_le_self hr.le)
      (ball_subset_closedBall hu))).iterated_deriv j
    simpa only [iteratedDeriv_succ,iteratedDeriv_eq_iterate] using ha.differentiableAt.hasDerivAt
  · exact hjet (j+1)
  · exact mem_ball_self (half_pos hr)
  · exact (hB j).of_norm_bounded (fun i => hjet j i z (mem_ball_self (half_pos hr)))
  · exact hx

theorem uniform_disk_iteratedDeriv_tsum {I : Type*} {f : I → ℂ → ℂ} {M : I → ℝ}
    {z x : ℂ} {r : ℝ} (hr : 0<r) (hM : Summable M)
    (hf : ∀ i,AnalyticOnNhd ℂ (f i) (closedBall z r))
    (hb : ∀ i u,u∈closedBall z r → ‖f i u‖≤M i)
    (hx : x∈ball z (r/2)) (j : ℕ) :
    iteratedDeriv j (fun u => ∑' i,f i u) x=∑' i,iteratedDeriv j (f i) x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    have heq : (fun u => iteratedDeriv j (fun v => ∑' i,f i v) u) =ᶠ[𝓝 x]
        (fun u => ∑' i,iteratedDeriv j (f i) u) := by
      filter_upwards [isOpen_ball.mem_nhds hx] with u hu
      exact ih hu
    rw [iteratedDeriv_succ]
    exact heq.deriv_eq.trans (uniform_disk_hasDerivAt_tsum hr hM hf hb hx j).deriv

theorem uniform_disk_analytic_tsum {I : Type*} {f : I → ℂ → ℂ} {M : I → ℝ}
    {z : ℂ} {r : ℝ} (hr : 0<r) (hM : Summable M)
    (hf : ∀ i,AnalyticOnNhd ℂ (f i) (closedBall z r))
    (hb : ∀ i u,u∈closedBall z r → ‖f i u‖≤M i) :
    AnalyticAt ℂ (fun u => ∑' i,f i u) z := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [ball_mem_nhds z (half_pos hr)] with x hx
  exact (uniform_disk_hasDerivAt_tsum hr hM hf hb hx 0).differentiableAt

end
end BoundaryJets.Tails

