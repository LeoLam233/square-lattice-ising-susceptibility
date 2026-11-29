import IsingCommon.ISOTorusShift
import IsingCommon.ISOOuterKernel
import IsingCommon.ISOSiteAnalytic

/-! The signed constrained torus in multiplicative coordinates, with
the last circle fixed by the product character. ISO 206–219,225–229. -/
namespace LinIsing.ISO

noncomputable section
open Set
open scoped Topology BigOperators

def parityCharacter (n : ℕ) : Sign := if Even n then .plus else .minus

theorem parityCharacter_value (n : ℕ) : signValue (parityCharacter n)=(-1:ℂ)^n := by
  rw [neg_one_pow_eq_ite]
  by_cases h : Even n <;> simp [parityCharacter,h,signValue]

def constrainedPoints {n : ℕ} (σ : Sign) (v : Fin n → ℂ) : Fin (n+1) → ℂ :=
  Fin.snoc v (signValue σ/(∏ i,v i))

theorem norm_signValue (σ : Sign) : ‖signValue σ‖=1 := by cases σ <;> simp [signValue]

theorem constrainedPoints_unit {m : ℕ} {v : Fin m → ℂ} (hv : unitTuple v) (σ : Sign) : unitTuple (constrainedPoints σ v) := by
  apply snoc_unitTuple.mpr
  refine ⟨hv,?_⟩
  change ∀ i,‖v i‖=1 at hv
  simp [norm_prod,hv,norm_signValue]

theorem constrainedPoints_angles {m : ℕ} (σ : Sign) (a : Fin m → ℝ) :
    constrainedPoints σ (fun i => anglePoint (a i:ℂ))=fun i => anglePoint (constrainedAngles σ a i:ℂ) := by
  have hsign : anglePoint (signAngle σ:ℂ)=signValue σ := by cases σ <;> simp [anglePoint,signAngle,signValue,Complex.exp_pi_mul_I]
  funext i
  cases i using Fin.lastCases with
  | cast j => simp [constrainedPoints,constrainedAngles]
  | last =>
    simp only [constrainedPoints,constrainedAngles,Fin.snoc_last,Complex.ofReal_sub,Complex.ofReal_sum]
    rw [anglePoint_sub,hsign]
    congr 1
    unfold anglePoint
    rw [Finset.sum_mul,Complex.exp_sum]

theorem constrainedPoints_shift {m : ℕ} (v : Fin m → ℂ) :
    constrainedPoints .plus (-v) = -(constrainedPoints (parityCharacter (m+1)) v) := by
  have hfac : ((-1:ℂ)^m)⁻¹=(-1:ℂ)^m := by rw [←inv_pow]; simp
  funext i
  cases i using Fin.lastCases with
  | cast j => simp [constrainedPoints]
  | last =>
    simp only [constrainedPoints,Fin.snoc_last,Pi.neg_apply,Finset.prod_neg,Finset.card_univ,Fintype.card_fin,parityCharacter_value,pow_succ,div_eq_mul_inv,mul_inv_rev,hfac]
    simp [signValue,mul_comm]

theorem unit_root_offSegment {w E : ℂ} (hE : E∈slitEnergySet) (hw : ‖w‖=1) : offSegment (E-spectralTrace w) := by
  have hz : anglePoint (w.arg:ℂ)=w := by simpa [anglePoint,hw] using Complex.norm_mul_exp_arg_mul_I w
  have ht : spectralTrace w=(Real.cos w.arg:ℂ) := by
    change (w+w⁻¹)/2=_
    rw [←hz,anglePoint_trace,←Complex.ofReal_cos]
    rw [hz]
    ring
  rw [ht]
  exact energy_angle_offSegment hE _

theorem unit_root_neg {w E : ℂ} (hE : E∈slitEnergySet) (hw : ‖w‖=1) :
    annulusRoot (-E) (-w) = -annulusRoot E w := by
  have hW := unit_root_offSegment hE hw
  have hneg : offSegment (-(E-spectralTrace w)) := by simpa only [offSegment,Complex.neg_im,Complex.neg_re,neg_ne_zero,abs_neg] using hW
  obtain ⟨hsolve,hu⟩ := diskRoot_spec hW
  have hkernel : -E-spectralTrace (-w)= -(E-spectralTrace w) := by simp [spectralTrace]; ring
  unfold annulusRoot
  rw [hkernel]
  apply diskRoot_unique hneg _ (by simpa using hu)
  unfold solvesDispersion at hsolve ⊢
  linear_combination hsolve

def constrainedCircleDensity {m : ℕ} (σ : Sign) (E : ℂ) (v : Fin m → ℂ) : ℂ :=
  let z := constrainedPoints σ v
  let u := fun i => annulusRoot E (z i)
  (1+signValue σ*∏ i,u i)/(1-signValue σ*∏ i,u i) *
    pairProduct (fun i j => pairSquared (u i) (u j) (z i) (z j)) * ∏ i,oneBody (u i)

theorem constrainedCircleDensity_angles {m : ℕ} (σ : Sign) (E : ℂ) (a : Fin m → ℝ) :
    constrainedCircleDensity σ E (fun i => anglePoint (a i:ℂ)) =
      bulkDensity σ (fun i => angleRoot E (constrainedAngles σ a i)) (fun i => (constrainedAngles σ a i:ℂ)) := by
  have hu (t : ℝ) : annulusRoot E (anglePoint (t:ℂ))=angleRoot E t := by
    unfold annulusRoot angleRoot spectralTrace
    rw [anglePoint_trace]
    ring_nf
  unfold constrainedCircleDensity bulkDensity actualPairs
  rw [constrainedPoints_angles]
  simp_rw [hu]

theorem particle_as_constrained_torus {m : ℕ} (σ : Sign) (E : ℂ) :
    particleCoefficient σ (m+1) E = ((m+1).factorial:ℂ)⁻¹ * torusMean 1 (constrainedCircleDensity (m:=m) σ E) := by
  unfold particleCoefficient haarFactor torusMean
  simp only [siteCirclePoint,Complex.ofReal_one,one_mul,Nat.add_sub_cancel,mul_inv_rev,constrainedCircleDensity_angles]
  ring

theorem constrainedCircleDensity_continuous {m : ℕ} (σ : Sign) {E : ℂ} (hE : E∈slitEnergySet)
    {v : Fin m → ℂ} (hv : unitTuple v) : ContinuousAt (constrainedCircleDensity σ E) v := by
  let z := fun (i : Fin (m+1)) (y : Fin m → ℂ) => constrainedPoints σ y i
  have hvp : ∏ i,v i≠0 := Finset.prod_ne_zero_iff.mpr (fun i _ => norm_pos_iff.mp (by rw [hv i]; norm_num))
  have hz (i : Fin (m+1)) : ContinuousAt (z i) v := by
    cases i using Fin.lastCases with
    | last =>
      simp only [z,constrainedPoints,Fin.snoc_last]
      exact continuousAt_const.div (continuous_finsetProd _ (fun i _ => continuous_apply i)).continuousAt hvp
    | cast j => simpa only [z,constrainedPoints,Fin.snoc_castSucc] using (continuous_apply j).continuousAt (x:=v)
  have hzu (i) : ‖z i v‖=1 := constrainedPoints_unit hv σ i
  have hz0 (i) : z i v≠0 := norm_pos_iff.mp (by rw [hzu i]; norm_num)
  let u := fun i y => annulusRoot E (z i y)
  have hu (i : Fin (m+1)) : ContinuousAt (u i) v := by
    let W := fun y => E-spectralTrace (z i y)
    have hW : ContinuousAt W v := continuousAt_const.sub (((hz i).add ((hz i).inv₀ (hz0 i))).div_const 2)
    exact (diskRoot_analytic_offSegment (unit_root_offSegment hE (hzu i))).continuousAt.comp (f:=W) hW
  have hnorm (i) : ‖u i v‖<1 := (diskRoot_spec (unit_root_offSegment hE (hzu i))).2
  have hZ : ‖signValue σ*∏ i,u i v‖<1 := by
    rw [norm_mul,norm_signValue,one_mul,norm_prod,Fin.prod_univ_castSucc]
    apply (mul_le_of_le_one_left (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => (hnorm i.castSucc).le))).trans_lt
    exact hnorm _
  have hflux : 1-signValue σ*∏ i,u i v≠0 := by intro h; rw [←sub_eq_zero.mp h,norm_one] at hZ; exact lt_irrefl _ hZ
  have hprod : ContinuousAt (fun y : Fin m → ℂ => signValue σ*∏ i,u i y) v := continuousAt_const.mul (tendsto_finsetProd Finset.univ (fun i _ => hu i))
  unfold constrainedCircleDensity pairProduct
  apply ContinuousAt.mul
  · apply ContinuousAt.mul
    · exact (continuousAt_const.add hprod).div (continuousAt_const.sub hprod) hflux
    · apply tendsto_finsetProd
      intro j _
      apply tendsto_finsetProd
      intro i _
      let a : Fin (m+1) := ⟨i.val,i.isLt.trans j.isLt⟩
      have hgap := reciprocal_gap_in_disk (hnorm a) (hnorm j)
      exact (((hu a).mul (hu j)).neg.div ((hz a).mul (hz j)) (mul_ne_zero (hz0 a) (hz0 j))).mul
        ((((hz a).sub (hz j)).div (continuousAt_const.sub ((hu a).mul (hu j))) hgap).pow 2)
  · apply tendsto_finsetProd
    intro i _
    exact (continuousAt_const.mul (hu i)).div (continuousAt_const.sub ((hu i).pow 2)) (by simpa [pow_two] using reciprocal_gap_in_disk (hnorm i) (hnorm i))

end
end LinIsing.ISO
