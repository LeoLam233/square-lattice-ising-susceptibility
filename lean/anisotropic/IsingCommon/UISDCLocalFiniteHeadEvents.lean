import IsingCommon.UISDCLocalCollarTargets
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! UISDC 1302–1308. The set removed from the original real arc is an
explicit finite list of cosines of angular grid points. -/
namespace LinIsing.UISDC.Collar
open Set Complex
noncomputable section

theorem exceptional_grid_value {b : ℝ} (hb : b∈Icc (-1:ℝ) 1) {N : ℕ} (hN : 0<N)
    (he : exceptional b N) :
    ∃ k : ℕ,k≤N ∧ b=Real.cos (2*Real.pi*k/N) := by
  have hangle : 0≤((N:ℂ)*(Real.arccos b:ℂ)*Complex.I).im := by
    simpa using mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (Real.arccos_nonneg b)
  obtain ⟨k,hk⟩:= (Complex.exp_eq_one_iff_of_im_nonneg hangle).mp he
  have hk' : (N:ℝ)*Real.arccos b=k*(2*Real.pi) := by simpa using congrArg Complex.im hk
  have hupper := mul_le_mul_of_nonneg_left (Real.arccos_le_pi b) (Nat.cast_nonneg (α:=ℝ) N)
  have hkN : (k:ℝ)≤N := by
    apply le_of_mul_le_mul_right (a:=2*Real.pi) _ (by positivity)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) Real.pi_pos.le]
  have hn : (N:ℝ)≠0 := by positivity
  have hφ : Real.arccos b=2*Real.pi*k/N := (eq_div_iff hn).mpr (by linarith)
  exact ⟨k,by exact_mod_cast hkN,(Real.cos_arccos hb.1 hb.2).symm.trans (congrArg Real.cos hφ)⟩

theorem excluded_head_finite (m : ℕ) :
    {b : ℝ | b∈Icc (-1:ℝ) 1 ∧ ¬headAllowed m b}.Finite := by
  classical
  let T:=(Finset.range (m+1)).product (Finset.range (m+1))
  let S:= T.image (fun u : ℕ×ℕ=>Real.cos (2*Real.pi*u.2/u.1))
  apply S.finite_toSet.subset
  rintro b ⟨hb,hn⟩
  unfold headAllowed at hn
  push Not at hn
  obtain ⟨N,hN,hNm,_,hE⟩ := hn
  obtain ⟨k,hk,rfl⟩:=exceptional_grid_value hb hN hE
  exact Finset.mem_image.mpr ⟨(N,k),Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩,rfl⟩

end
end LinIsing.UISDC.Collar
