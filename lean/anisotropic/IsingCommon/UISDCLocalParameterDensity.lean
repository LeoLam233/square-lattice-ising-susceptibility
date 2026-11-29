import IsingCommon.UISDCLocalPhysicalJetSum
import IsingCommon.UISDCLocalNegativeBranch
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! For a fixed positive odd particle number the unwrapped torus density
is holomorphic jointly in its two scalar arguments and all independent
complex angles near the complete real torus. The final angle is constrained.
The prescribed logarithm and the actual coth denominator are retained. -/

namespace LinIsing.UISDC.Negative
noncomputable section
open Set Complex Filter Metric MeasureTheory BoundaryJets.Tails
open IsingBulk.AnisoF002.Isotropic
open scoped Topology BigOperators

def unwrappedAngles {d : ℕ} (v : Fin d→ℂ) (i : Fin (d+1)) : ℂ :=
  Fin.lastCases (-(∑ k,v k)) v i-(Real.pi:ℂ)

def realAngleInclusion {d : ℕ} (x : Fin d→ℝ) : Fin d→ℂ := fun i=>(x i:ℂ)

theorem unwrapped_real_angles {d : ℕ} (x : Fin d→ℝ) (i : Fin (d+1)) :
    unwrappedAngles (realAngleInclusion x) i=((Angular.constrainedAngles 0 x i-Real.pi:ℝ):ℂ) := by
  cases i using Fin.lastCases with
  | last => simp [unwrappedAngles,realAngleInclusion,Angular.constrainedAngles]
  | cast j => simp [unwrappedAngles,realAngleInclusion,Angular.constrainedAngles]

theorem unwrapped_angle_analytic {d : ℕ} (i : Fin (d+1)) (v : Fin d→ℂ) :
    AnalyticAt ℂ (fun z=>unwrappedAngles z i) v := by
  have hproj (k : Fin d) : AnalyticAt ℂ (fun z : Fin d→ℂ=>z k) v :=
    (ContinuousLinearMap.proj k : (Fin d→ℂ)→L[ℂ]ℂ).analyticAt v
  cases i using Fin.lastCases with
  | last => simpa only [unwrappedAngles,Fin.lastCases_last] using
      ((Finset.analyticAt_fun_sum Finset.univ (fun k _=>hproj k)).fun_neg.fun_sub analyticAt_const :
        AnalyticAt ℂ (fun z : Fin d→ℂ=> -(∑ k,z k)-(Real.pi:ℂ)) v)
  | cast k => simpa only [unwrappedAngles,Fin.lastCases_castSucc] using
      ((hproj k).fun_sub analyticAt_const : AnalyticAt ℂ (fun z : Fin d→ℂ=>z k-(Real.pi:ℂ)) v)

def freeOddKernel {d : ℕ} (φ : ℝ) (sheet : ℤ) (p : (ℂ × ℂ)×(Fin d→ℂ)) : ℂ :=
  cothWeight (fun t=>edgeGamma φ (fun _=>p.1.2) t (unwrappedAngles p.2))
    (fun t=>edgeWeight φ (fun _=>p.1.2) (chosenLog sheet p.1.2) t (unwrappedAngles p.2)) p.1.1

theorem free_kernel_is_physical {s d : ℕ} (F : Family s) (η : Fin s→ℂ) (t : ℂ) (x : Fin d→ℝ) :
    freeOddKernel (phase F) F.logSheet ((t,F.chart t η),realAngleInclusion x)=oddTorusDensity F η t x := by
  rw [odd_torus_without_shorts]
  simp only [freeOddKernel,cothWeight,edgeGamma,edgeWeight,unwrapped_real_angles,edgeDispersion,edgeSpectral]

theorem free_kernel_analytic_at_center {s d : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ}
    (hη : η∈parameterSet F) (ho : Odd (d+1)) (x : Fin d→ℝ) :
    AnalyticAt ℂ (freeOddKernel (d:=d) (phase F) F.logSheet) ((0,F.chart 0 η),realAngleInclusion x) := by
  let φ := phase F
  let b := F.chart 0 η
  let p₀ : (ℂ × ℂ)×(Fin d→ℂ) := ((0,b),realAngleInclusion x)
  let q := physicalShortDisplacements x
  let Q := fun p : (ℂ × ℂ)×(Fin d→ℂ)=>unwrappedAngles p.2
  let g := fun (i : Fin (d+1)) (p : (ℂ × ℂ)×(Fin d→ℂ))=>edgeDispersion φ (fun _=>p.1.2) p.1.1 (Q p i)
  have htime : AnalyticAt ℂ (fun p : (ℂ × ℂ)×(Fin d→ℂ)=>p.1.1) p₀ := analyticAt_fst.comp analyticAt_fst
  have hcoef : AnalyticAt ℂ (fun p : (ℂ × ℂ)×(Fin d→ℂ)=>p.1.2) p₀ := analyticAt_snd.comp analyticAt_fst
  have hq (i : Fin (d+1)) : AnalyticAt ℂ (fun p : (ℂ × ℂ)×(Fin d→ℂ)=>Q p i) p₀ :=
    (unwrapped_angle_analytic i _).comp analyticAt_snd
  have hcd (i : Fin (d+1)) : cos (q i:ℂ)=cos (Q p₀ i) := by
    rw [show Q p₀ i=((Angular.constrainedAngles 0 x i-Real.pi:ℝ):ℂ) from unwrapped_real_angles x i]
    exact short_cos _
  have hval (i : Fin (d+1)) : edgeDispersion φ (fun z=>F.chart z η) 0 (q i:ℂ)=g i p₀ := by
    simp only [edgeDispersion,edgeSpectral,g,p₀,b,hcd]
  have hfdata := hF
  obtain ⟨_,_,_,_,_,_,_,_,⟨M,hM⟩,β,hβ,hI⟩ := hfdata
  obtain ⟨r,hr,_,_,_,_,hbranch⟩ := gaussian_on_coefficient_range (M:=M) (admissible_phase_bounds hF).1 (admissible_phase_bounds hF).2 hβ
  have bnd := hbranch (d+1) q (fun _=>transferShortAngle_abs_le _) 0 (mem_closedBall_self hr.le) b
    (hM 0 (mem_ball_self hF.2.2.2.2.2.1) η hη) (hI η hη)
  have hag (i : Fin (d+1)) : AnalyticAt ℂ (g i) p₀ := by
    have hs : AnalyticAt ℂ (fun p : (ℂ × ℂ)×(Fin d→ℂ)=>edgeSpectral φ (fun _=>p.1.2) p.1.1 (Q p i)) p₀ :=
      analyticAt_const.add (hcoef.mul ((htime.sub analyticAt_const).add ((Complex.analyticAt_cos).comp (hq i))))
    have hbr : AnalyticAt ℂ arcoshLift (edgeSpectral φ (fun _=>p₀.1.2) p₀.1.1 (Q p₀ i)) := by
      simpa only [edgeSpectral,p₀,b,hcd] using bnd.1 i
    exact hbr.fun_comp_of_eq hs rfl
  have he (i : Fin (d+1)) : exp (-(g i p₀))=negativeAngularRoot φ 0 b (q i) := by
    rw [←hval]
    exact exp_neg_arcoshLift _
  have hne (i k : Fin (d+1)) : sinh ((g i p₀+g k p₀)/2)≠0 := sinh_half_nonzero_of_gap (by rw [he,he];exact bnd.2.1 i k)
  have hsingle (i) : sinh (g i p₀)≠0 := by simpa only [show (g i p₀+g i p₀)/2=g i p₀ by ring] using hne i i
  have hlog : AnalyticAt ℂ (fun p : (ℂ × ℂ)×(Fin d→ℂ)=>chosenLog F.logSheet p.1.2) p₀ :=
    (hcoef.clog (admissible_chart_slit hF hη)).add analyticAt_const
  let n := d+1
  have hnorm : AnalyticAt ℂ (fun p : (ℂ × ℂ)×(Fin d→ℂ)=>particleNormalization n (chosenLog F.logSheet p.1.2)) p₀ :=
    ((analyticAt_const.mul hlog).div_const).cexp.div_const
  have hprod := Finset.analyticAt_fun_prod Finset.univ (fun i _=>(Complex.analyticAt_sinh.comp (hag i)).inv (hsingle i))
  have hpair := Finset.analyticAt_fun_prod (indexPairs n) (fun e _=>
    ((Complex.analyticAt_sin.comp (((hq e.1).sub (hq e.2)).div_const (c:=(2:ℂ)))).pow 2).div
      ((Complex.analyticAt_sinh.comp (((hag e.1).add (hag e.2)).div_const)).pow 2) (pow_ne_zero 2 (hne e.1 e.2)))
  obtain ⟨E,hE,a,ha,c,hc,H⟩ := physical_inward_disks hF (K:={η}) isCompact_singleton (singleton_subset_iff.mpr hη)
  have H₀ := H η (mem_singleton _) d ho x 0 ⟨le_rfl,hE.le⟩ 0 (by
    simp only [Complex.ofReal_zero,neg_zero];exact mem_closedBall_self (by positivity))
  have hrG : 0<(∑ i,g i p₀).re := by
    have heq : (∑ i,edgeDispersion φ (fun z=>F.chart z η) 0 (q i:ℂ))=(∑ i,g i p₀) :=
      Finset.sum_congr rfl (fun i _=>hval i)
    rw [←heq]
    have hlow : c*(1/((d:ℝ)+1)) ≤ (∑ i,edgeDispersion φ (fun z=>F.chart z η) 0 (q i:ℂ)).re := by
      simpa only [mul_zero,zero_add,edgeGamma] using H₀.2
    exact (mul_pos hc (one_div_pos.mpr (by positivity : 0<(d:ℝ)+1))).trans_le hlow
  have hey := (Finset.analyticAt_fun_sum Finset.univ (fun i _=>hag i)).neg.cexp
  exact (((analyticAt_const.add hey).div (analyticAt_const.sub hey) (coth_on_right_half hrG).1).mul
    ((hnorm.mul hprod).mul hpair))

end
end LinIsing.UISDC.Negative
