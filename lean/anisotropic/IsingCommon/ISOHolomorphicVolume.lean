import IsingCommon.ISOBoxStokes
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! The physical holomorphic form F dz₁∧⋯∧dz_m is closed as a real form.
We use the actual determinant on the independent constrained coordinates
and transfer its exterior derivative through a smooth real homotopy. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex
open scoped Topology BigOperators

def complexVolume (m : ℕ) : ContinuousAlternatingMap ℂ (Fin m → ℂ) ℂ (Fin m) :=
  { Matrix.detRowAlternating with cont := (continuous_id.matrix_det : Continuous (fun A : Matrix (Fin m) (Fin m) ℂ => A.det)) }

def physicalComplexVolume {m : ℕ} (f : (Fin m → ℂ) → ℂ) (z : Fin m → ℂ) :
    ContinuousAlternatingMap ℂ (Fin m → ℂ) ℂ (Fin m) := f z • complexVolume m
def physicalRealVolume {m : ℕ} (f : (Fin m → ℂ) → ℂ) (z : Fin m → ℂ) :
    ContinuousAlternatingMap ℝ (Fin m → ℂ) ℂ (Fin m) := f z • (complexVolume m).restrictScalars ℝ

theorem holomorphic_volume_closed {m : ℕ} {f : (Fin m → ℂ) → ℂ} {z : Fin m → ℂ} (hf : DifferentiableAt ℂ f z) :
    extDeriv (physicalRealVolume f) z=0 := by
  have hC : DifferentiableAt ℂ (physicalComplexVolume f) z := hf.smul_const _
  have hR : DifferentiableAt ℝ (physicalRealVolume f) z := (hf.restrictScalars ℝ).smul_const _
  ext v
  have hzero : (extDeriv (physicalComplexVolume f) z) v=0 := by
    apply (extDeriv (physicalComplexVolume f) z).toAlternatingMap.map_linearDependent v
    intro hi
    have hdim := hi.fintype_card_le_finrank
    simp only [Fintype.card_fin,Module.finrank_pi] at hdim
    omega
  change (extDeriv (physicalRealVolume f) z) v=0
  rw [←hzero,extDeriv_apply hR,extDeriv_apply hC]
  apply Finset.sum_congr rfl
  intro i _
  let g := fun w => f w * complexVolume m (i.removeNth v)
  have hg : DifferentiableAt ℂ g z := hf.mul_const _
  change (-1:ℤ)^i.val • fderiv ℝ g z (v i)=(-1:ℤ)^i.val • fderiv ℂ g z (v i)
  rw [hg.fderiv_restrictScalars ℝ]; rfl

def homotopyVolume {m : ℕ} (f : (Fin m → ℂ) → ℂ) (H : ParameterBox (m+1) → (Fin m → ℂ)) (w : ParameterBox (m+1)) :
    ContinuousAlternatingMap ℝ (ParameterBox (m+1)) ℂ (Fin m) :=
  (physicalRealVolume f (H w)).compContinuousLinearMap (fderiv ℝ H w)

theorem physical_pullback_closed {m : ℕ} {f : (Fin m → ℂ) → ℂ} {H : ParameterBox (m+1) → (Fin m → ℂ)}
    {w : ParameterBox (m+1)} (hf : DifferentiableAt ℂ f (H w)) (hH : ContDiffAt ℝ 2 H w) :
    extDeriv (homotopyVolume f H) w=0 := by
  have hω : DifferentiableAt ℝ (physicalRealVolume f) (H w) := (hf.restrictScalars ℝ).smul_const _
  change extDeriv (fun z => (physicalRealVolume f (H z)).compContinuousLinearMap (fderiv ℝ H z)) w=0
  rw [extDeriv_pullback hω hH (by simp),holomorphic_volume_closed hf]; rfl

theorem physical_pullback_differentiable {m : ℕ} {f : (Fin m → ℂ) → ℂ} {H : ParameterBox (m+1) → (Fin m → ℂ)}
    {w : ParameterBox (m+1)} (hf : DifferentiableAt ℂ f (H w)) (hH : ContDiffAt ℝ 2 H w) :
    DifferentiableAt ℝ (homotopyVolume f H) w := by
  have hω : DifferentiableAt ℝ (physicalRealVolume f) (H w) := (hf.restrictScalars ℝ).smul_const _
  have h1 : DifferentiableAt ℝ H w := hH.differentiableAt (by norm_num)
  have h2 : DifferentiableAt ℝ (fderiv ℝ H) w := (hH.fderiv_right (m:=1) (by norm_num)).differentiableAt_one
  exact ((hω.comp w h1).hasFDerivAt.continuousAlternatingMapCompContinuousLinearMap h2.hasFDerivAt).differentiableAt

end
end LinIsing.ISO
