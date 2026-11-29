import IsingCommon.ISOSectionForm
import IsingCommon.ISOPeriodicStokes
import IsingCommon.ISOSmoothedProfile

/-! The smooth approximants use the same signed final angle and the same
mean subtraction as the original graph. Both spatial translations and
the displacement bound hold on the entire independent-angle torus. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators

def profileMean {m : ℕ} (σ : Sign) (g : ℝ → ℝ) (a : Fin m → ℝ) : ℝ :=
  (∑ i,g (constrainedAngles σ a i))/((m+1:ℕ):ℝ)
def profileHomotopy {m : ℕ} (σ : Sign) (g : ℝ → ℝ) (w : ParameterBox (m+1)) (i : Fin m) : ℂ :=
  (w i.succ:ℂ)+((w 0*(g (w i.succ)-profileMean σ g (Fin.tail w)):ℝ):ℂ)*I

theorem profileHomotopy_physical {m : ℕ} (σ : Sign) (x t : ℝ) (a : Fin m → ℝ) :
    profileHomotopy σ (periodicContourProfile x) (Fin.cons t a)=independentGraph σ x t a := by
  funext i
  simp only [profileHomotopy,Fin.cons_succ,Fin.cons_zero,Fin.tail_cons,independentGraph,periodicConstrainedGraph,constrainedAngles,Fin.snoc_castSucc]
  rfl

theorem profileMean_axis_period {m : ℕ} (σ : Sign) {g : ℝ → ℝ} (hg : Function.Periodic g (2*Real.pi)) (a : Fin m → ℝ) (j : Fin m) :
    profileMean σ g (a+realAxisPeriod j)=profileMean σ g a := by
  unfold profileMean
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  cases i using Fin.lastCases with
  | cast i =>
    simp only [constrainedAngles,Fin.snoc_castSucc,Pi.add_apply]
    rcases eq_or_ne i j with h|h
    · subst i; simpa only [realAxisPeriod,Pi.single_eq_same] using hg (a j)
    · simp [realAxisPeriod,Pi.single_eq_of_ne h]
  | last =>
    simp only [constrainedAngles,Fin.snoc_last]
    have hs : (∑ i,(a+realAxisPeriod j) i)=(∑ i,a i)+2*Real.pi := by simp [realAxisPeriod,Pi.add_apply,Finset.sum_add_distrib]
    rw [hs,show signAngle σ-((∑ i,a i)+2*Real.pi)=signAngle σ-(∑ i,a i)-2*Real.pi by ring]; exact hg.sub_eq _

theorem profileHomotopy_axis_period {m : ℕ} (σ : Sign) {g : ℝ → ℝ} (hg : Function.Periodic g (2*Real.pi))
    (j : Fin m) (w : ParameterBox (m+1)) :
    profileHomotopy σ g (w+realAxisPeriod j.succ)=profileHomotopy σ g w+complexAxisPeriod j := by
  have tail_eq : Fin.tail (w+realAxisPeriod j.succ)=Fin.tail w+realAxisPeriod j := by
    funext i
    by_cases h : i=j
    · subst i; simp [Fin.tail,realAxisPeriod,Pi.add_apply]
    · simp [Fin.tail,realAxisPeriod,Pi.add_apply,Pi.single_eq_of_ne h,Pi.single_eq_of_ne (Fin.succ_injective _ |>.ne h)]
  have ht : (w+realAxisPeriod j.succ) 0=w 0 := by simp [realAxisPeriod]
  funext i
  simp only [profileHomotopy,ht,tail_eq,profileMean_axis_period σ hg,Pi.add_apply]
  rcases eq_or_ne i j with h|h
  · subst i; simp only [realAxisPeriod,complexAxisPeriod,Pi.single_eq_same]; rw [hg (w j.succ)]; push_cast; ring
  · simp [realAxisPeriod,complexAxisPeriod,Pi.single_eq_of_ne h,Pi.single_eq_of_ne ((Fin.succ_injective _).ne h)]

theorem sectionBulk_axis_period {m : ℕ} (σ : Sign) (E : ℂ) (j : Fin m) (z : Fin m → ℂ) :
    sectionBulk σ E (z+complexAxisPeriod j)=sectionBulk σ E z := by
  let k : Fin m → ℤ := Pi.single j 1
  have he : z+complexAxisPeriod j=fun i => z i+(k i:ℂ)*(2*(Real.pi:ℂ)) := by
    funext i
    rcases eq_or_ne i j with h|h
    · subst i; simp [complexAxisPeriod,k]
    · simp [complexAxisPeriod,k,Pi.single_eq_of_ne h]
  rw [he,section_bulk_int_periods]

theorem profileHomotopy_smooth {m : ℕ} (σ : Sign) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 2 (profileHomotopy (m:=m) σ g) := by
  have hq (i : Fin (m+1)) : ContDiff ℝ 2 (fun w : ParameterBox (m+1) => constrainedAngles σ (Fin.tail w) i) := by
    cases i using Fin.lastCases with
    | cast i => simp only [constrainedAngles,Fin.snoc_castSucc,Fin.tail]; fun_prop
    | last => simp only [constrainedAngles,Fin.snoc_last,Fin.tail]; fun_prop
  have hmean : ContDiff ℝ 2 (fun w : ParameterBox (m+1) => profileMean σ g (Fin.tail w)) := by
    have hitems (i : Fin (m+1)) := hg.comp (hq i)
    unfold profileMean; fun_prop (disch := assumption)
  apply contDiff_pi.mpr
  intro i
  have hc : ContDiff ℝ 2 ((↑):ℝ → ℂ) := Complex.ofRealCLM.contDiff
  have hci : ContDiff ℝ 2 (fun w : ParameterBox (m+1) => w i.succ) := by fun_prop
  have hc₀ : ContDiff ℝ 2 (fun w : ParameterBox (m+1) => w 0) := by fun_prop
  exact (hc.comp hci).add ((hc.comp (hc₀.mul ((hg.comp hci).sub hmean))).mul contDiff_const)

theorem profileMean_distance {m : ℕ} (σ : Sign) (a : Fin m → ℝ) {g h : ℝ → ℝ} {d : ℝ}
    (hb : ∀ r,|g r-h r|≤d) :
    |profileMean σ g a-profileMean σ h a|≤d := by
  have hn : 0<((m+1:ℕ):ℝ) := by positivity
  rw [profileMean,profileMean,←sub_div,←Finset.sum_sub_distrib,abs_div,abs_of_pos hn]
  apply (div_le_iff₀ hn).mpr
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hb (constrainedAngles σ a i))).trans
  simp [nsmul_eq_mul,mul_comm]

theorem profileHomotopy_distance {m : ℕ} (σ : Sign) (w : ParameterBox (m+1)) {g h : ℝ → ℝ} {d : ℝ} (hd : 0≤d)
    (hb : ∀ r,|g r-h r|≤d) :
    dist (profileHomotopy σ g w) (profileHomotopy σ h w)≤2*|w 0| *d := by
  rw [dist_pi_le_iff (by positivity)]
  intro i
  let e := g (w i.succ)-h (w i.succ)
  let b := profileMean σ g (Fin.tail w)-profileMean σ h (Fin.tail w)
  have hEq : profileHomotopy σ g w i-profileHomotopy σ h w i=((w 0*(e-b):ℝ):ℂ)*I := by
    dsimp [profileHomotopy,e,b]; push_cast; ring
  rw [dist_eq_norm,hEq,norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul]
  have h1 : |e-b|≤d+d := (abs_sub _ _).trans (add_le_add (hb _) (profileMean_distance σ (Fin.tail w) hb))
  apply (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans
  apply le_of_eq; ring

end
end LinIsing.ISO
