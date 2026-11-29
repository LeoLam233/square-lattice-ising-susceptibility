import IsingCommon.ISOProfileHomotopy
import IsingCommon.ManuscriptHadamard

/-! Differentiating the true constrained mean, including the signed last
angle. The Jacobian entries of every smoothed sheet are bounded throughout
the shrinking wall bands and through all their intersections. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex
open scoped Topology BigOperators

def rawAngleDirection {m : ℕ} (h : ParameterBox (m+1)) (i : Fin (m+1)) : ℝ :=
  Fin.snoc (α:=fun _ : Fin (m+1) => ℝ) (Fin.tail h) (-∑ j : Fin m,h j.succ) i
def meanDirection {m : ℕ} (d : Fin (m+1) → ℝ) (h : ParameterBox (m+1)) : ℝ :=
  (∑ i,d i*rawAngleDirection h i)/((m+1:ℕ):ℝ)
def profileTangent {m : ℕ} (σ : Sign) (g : ℝ → ℝ) (w : ParameterBox (m+1))
    (d : Fin (m+1) → ℝ) (h : ParameterBox (m+1)) (i : Fin m) : ℂ :=
  (h i.succ:ℂ)+((h 0*(g (w i.succ)-profileMean σ g (Fin.tail w))+
    w 0*(d i.castSucc*h i.succ-meanDirection d h):ℝ):ℂ)*I

theorem profileHomotopy_fderiv {m : ℕ} (σ : Sign) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (w h : ParameterBox (m+1)) :
    fderiv ℝ (profileHomotopy σ g) w h =
      profileTangent σ g w (fun i => deriv g (constrainedAngles σ (Fin.tail w) i)) h := by
  let P := fun t : ℝ => w+t•h
  let d := fun i => deriv g (constrainedAngles σ (Fin.tail w) i)
  have he : P 0=w := by simp [P]
  have hP : HasDerivAt P h 0 := by simpa [P] using (((hasDerivAt_id (0:ℝ)).smul_const h).const_add w)
  have hw (j : Fin (m+1)) : HasDerivAt (fun t => P t j) (h j) 0 := hasDerivAt_pi.mp hP j
  have hq (i : Fin (m+1)) : HasDerivAt (fun t => constrainedAngles σ (Fin.tail (P t)) i) (rawAngleDirection h i) 0 := by
    cases i using Fin.lastCases with
    | cast i => simpa only [constrainedAngles,rawAngleDirection,Fin.snoc_castSucc,Fin.tail] using hw i.succ
    | last =>
      simp only [constrainedAngles,rawAngleDirection,Fin.snoc_last,Fin.tail]
      simpa only [zero_sub,Pi.sub_apply] using! (hasDerivAt_const (0:ℝ) (signAngle σ)).sub (HasDerivAt.fun_sum (u:=Finset.univ) (fun (j : Fin m) _ => hw j.succ))
  have hga (i : Fin (m+1)) : HasDerivAt (fun t => g (constrainedAngles σ (Fin.tail (P t)) i)) (d i*rawAngleDirection h i) 0 := by
    have h := ((hg.differentiable (by norm_num) (constrainedAngles σ (Fin.tail (P 0)) i)).hasDerivAt).comp 0 (hq i)
    simpa only [Function.comp_def,he,d] using! h
  have hmean : HasDerivAt (fun t => profileMean σ g (Fin.tail (P t))) (meanDirection d h) 0 :=
    (HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => hga i)).div_const _
  have htotal : HasDerivAt (fun t => profileHomotopy σ g (P t)) (profileTangent σ g w d h) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    have hgi : HasDerivAt (fun t => g (P t i.succ)) (d i.castSucc*h i.succ) 0 := by
      simpa only [constrainedAngles,rawAngleDirection,Fin.snoc_castSucc,Fin.tail] using hga i.castSucc
    have hsub := (hw 0).mul (hgi.sub hmean)
    have hadd := (hw i.succ).ofReal_comp.add (hsub.ofReal_comp.mul_const I)
    simpa only [profileHomotopy,profileTangent,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,he] using! hadd
  have hh := ((profileHomotopy_smooth σ hg).differentiable (by norm_num) w).hasFDerivAt.comp_hasDerivAt_of_eq 0 hP he.symm
  exact hh.unique htotal

theorem spatial_raw_direction {m : ℕ} (j : Fin m) (i : Fin (m+1)) :
    |rawAngleDirection (coordinateBasis j.succ) i|≤1 := by
  have he : Fin.tail (coordinateBasis j.succ)=coordinateBasis j := by
    funext l
    rcases eq_or_ne l j with e|e
    · subst l; simp [Fin.tail,coordinateBasis]
    · simp [Fin.tail,coordinateBasis,Pi.single_eq_of_ne e,Pi.single_eq_of_ne ((Fin.succ_injective _).ne e)]
  cases i using Fin.lastCases with
  | cast i =>
    rw [rawAngleDirection,Fin.snoc_castSucc,he]
    rcases eq_or_ne i j with h|h
    · subst i; simp [coordinateBasis]
    · simp [coordinateBasis,Pi.single_eq_of_ne h]
  | last =>
    rw [rawAngleDirection,Fin.snoc_last,abs_neg]
    change |∑ l : Fin m,(Fin.tail (coordinateBasis j.succ)) l|≤1
    rw [he]; simp [coordinateBasis]

theorem meanDirection_uniform {m : ℕ} {d : Fin (m+1) → ℝ} {L : ℝ} (hd : ∀ i,|d i|≤L) (j : Fin m) :
    |meanDirection d (coordinateBasis j.succ)|≤L := by
  have hn : 0<((m+1:ℕ):ℝ) := by positivity
  rw [meanDirection,abs_div,abs_of_pos hn]
  apply (div_le_iff₀ hn).mpr
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have he (i : Fin (m+1)) : |d i*rawAngleDirection (coordinateBasis j.succ) i|≤L := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (spatial_raw_direction j i)).trans (hd i)
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => he i)).trans_eq (by simp [nsmul_eq_mul,mul_comm])

theorem smooth_jacobian_entry_bound {m : ℕ} (σ : Sign) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {L : ℝ} (hd : ∀ r,|deriv g r|≤L)
    (w : ParameterBox (m+1)) (i j : Fin m) :
    ‖fderiv ℝ (profileHomotopy σ g) w (coordinateBasis j.succ) i‖≤1+|w 0| *(L+L) := by
  let d := fun l => deriv g (constrainedAngles σ (Fin.tail w) l)
  let h := coordinateBasis j.succ
  have hzero : h 0=0 := by simp [h,coordinateBasis]
  have hb : |h i.succ|≤1 := by simpa only [h,rawAngleDirection,Fin.snoc_castSucc,Fin.tail] using spatial_raw_direction j i.castSucc
  have hc : |d i.castSucc*h i.succ-meanDirection d h|≤L+L :=
    (abs_sub _ _).trans (add_le_add (by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans (hd _)) (meanDirection_uniform (fun l => hd _) j))
  rw [profileHomotopy_fderiv σ hg]
  change ‖(h i.succ:ℂ)+((h 0*_+w 0*(d i.castSucc*h i.succ-meanDirection d h):ℝ):ℂ)*I‖≤_
  rw [hzero,zero_mul,zero_add]
  apply (norm_add_le _ _).trans
  simp only [Complex.norm_real,Real.norm_eq_abs,norm_mul,norm_I,mul_one]
  exact add_le_add hb (mul_le_mul_of_nonneg_left hc (abs_nonneg _))

theorem smooth_jacobian_bound {m : ℕ} (σ : Sign) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {L : ℝ} (hL : 0≤L)
    (hd : ∀ r,|deriv g r|≤L) (t : ℝ) (a : Fin m → ℝ) :
    ‖(complexVolume m) (fun j => fderiv ℝ (profileHomotopy σ g) (Fin.cons t a) (coordinateBasis j.succ))‖≤
      (Real.sqrt m)^m*(1+|t| *(L+L))^m := by
  change ‖Matrix.det (fun j i => fderiv ℝ (profileHomotopy σ g) (Fin.cons t a) (coordinateBasis j.succ) i)‖≤_
  have he (j i : Fin m) := smooth_jacobian_entry_bound σ hg hd (Fin.cons t a) i j
  simpa only [Fin.cons_zero,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    LinIsing.ManuscriptHadamard.row_bound_by_entry (fun j i => fderiv ℝ (profileHomotopy σ g) (Fin.cons t a) (coordinateBasis j.succ) i)
      (fun _ => 1+|t| *(L+L)) (fun _ => by positivity) (fun j i => by simpa only [Fin.cons_zero] using he j i)

end
end LinIsing.ISO
