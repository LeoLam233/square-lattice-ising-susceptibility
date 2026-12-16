import IsingCommon.UISDCLocalGaussianBranch
import IsingCommon.UISDCLocalResidueCenter
import IsingCommon.UISDCLocalModelIntegerPowers

/-! The Gaussian suppression acts on the complete pair product, including
one factor of B per pair. All remaining factors have at most exponential
cost in particle number on the genuine physical branch. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Complex PhysicalResidues Cluster IsingBulk.AnisoF002.Isotropic
open scoped Topology BigOperators

theorem upperRoot_analytic_of_germ {W : ℂ} (h : AnalyticAt ℂ arcoshLift W) : AnalyticAt ℂ ISO.upperRoot W := by
  have hg := h.neg.cexp
  exact hg.congr (Filter.Eventually.of_forall (fun z => exp_neg_arcoshLift z))

theorem angular_curve_analytic {φ : ℝ} {t B q : ℂ} (h : AnalyticAt ℂ arcoshLift (edgeSpectral φ (fun _ => B) t q)) :
    AnalyticAt ℂ (negativeAngularRoot φ t B) q := by
  apply (upperRoot_analytic_of_germ h).comp
  exact analyticAt_const.add (analyticAt_const.mul (analyticAt_const.add Complex.analyticAt_cos))

theorem gaussian_pair_bound {φ : ℝ} {t B : ℂ} {q w : ℝ} {d A M : ℝ} (hd : 0<d) (hB : ‖B‖≤M)
    (hu : ‖negativeAngularRoot φ t B q‖≤A) (hv : ‖negativeAngularRoot φ t B w‖≤A)
    (hg : d≤‖1-negativeAngularRoot φ t B q*negativeAngularRoot φ t B w‖) :
    ‖negativeFermionPair φ t B q w‖≤M*(4*A*A/d^2) := by
  let u := negativeAngularRoot φ t B q
  let v := negativeAngularRoot φ t B w
  let a := (Real.pi+q-(Real.pi+w))/2
  have ha : ‖(Real.sin a:ℂ)‖^2≤1 := by simpa only [Complex.norm_real,Real.norm_eq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg (Real.sin a)) (Real.abs_sin_le_one a) 2
  have hM : 0≤M := (norm_nonneg B).trans hB
  have hA : 0≤A := (norm_nonneg u).trans hu
  rw [negative_pair_real,norm_mul]
  apply mul_le_mul hB _ (norm_nonneg _) hM
  change ‖4*u*v*(Real.sin a:ℂ)^2/(1-u*v)^2‖≤_
  simp only [norm_div,norm_mul,norm_pow,Complex.norm_ofNat]
  have hnum : 4*‖u‖*‖v‖*‖(Real.sin a:ℂ)‖^2≤4*A*A := by
    calc _≤4*‖u‖*‖v‖*1 := mul_le_mul_of_nonneg_left ha (by positivity)
         _≤_ := by rw [mul_one];exact mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num)) hv (norm_nonneg _) (by positivity)
  exact div_le_div₀ (by positivity) hnum (sq_pos_of_pos hd) (pow_le_pow_left₀ hd.le hg 2)

theorem gaussian_one_bound {d A : ℝ} {u : ℂ} (hd : 0<d) (hu : ‖u‖≤A) (hg : d≤‖1-u*u‖) :
    ‖ISO.oneBody u‖≤2*A/d := by
  rw [ISO.oneBody,norm_div,norm_mul,Complex.norm_ofNat,pow_two]
  exact div_le_div₀ (by have ha := (norm_nonneg u).trans hu;positivity) (mul_le_mul_of_nonneg_left hu (by norm_num)) hd hg

theorem split_particle_power (n : ℕ) (l : ℂ) :
    exp ((n:ℂ)^2*l/2)=exp ((n:ℂ)*l/2)*(exp l)^(n.choose 2) := by
  have hc : 2*(n.choose 2:ℂ)+(n:ℂ)=(n:ℂ)^2 := by exact_mod_cast twice_pairs_add n
  rw [←Complex.exp_nat_mul,←Complex.exp_add]
  congr 1
  linear_combination (l/2)*hc.symm

theorem actual_weight_pair_split {n : ℕ} (φ : ℝ) (t B l : ℂ) (hl : exp l=B) (q : Fin n→ℝ)
    (hg : ∀ i j,1-negativeAngularRoot φ t B (q i)*negativeAngularRoot φ t B (q j)≠0) :
    edgeWeight φ (fun _ => B) l t (fun i => (q i:ℂ))=
      (exp ((n:ℂ)*l/2)/((n.factorial:ℂ)*(2*(Real.pi:ℂ))^(n-1)))*
       (∏ i,ISO.oneBody (negativeAngularRoot φ t B (q i)))*
       ManuscriptCauchy.unordered (fun i j => negativeFermionPair φ t B (q i) (q j)) := by
  let g i := edgeDispersion φ (fun _ => B) t (q i:ℂ)
  let u i := negativeAngularRoot φ t B (q i)
  let S i j := sin (((q i:ℂ)-(q j:ℂ))/2)^2/sinh ((g i+g j)/2)^2
  have hr (i) : exp (-(g i))=u i := exp_neg_arcoshLift _
  have ho (i) : (sinh (g i))⁻¹=ISO.oneBody (u i) := by
    rw [←hr]
    exact ISO.oneBody_exp_neg _ (by rw [hr,pow_two];exact hg i i)
  have hp (i j) : negativeFermionPair φ t B (q i) (q j)=B*S i j := by
    let qi : ℂ := (Real.pi:ℂ)+(q i:ℂ)
    let qj : ℂ := (Real.pi:ℂ)+(q j:ℂ)
    have h := ISO.raw_pair_squared qi qj (g i) (g j) (by rw [hr,hr];exact hg i j)
    have he : qi-qj=(q i:ℂ)-(q j:ℂ) := by dsimp only [qi,qj];ring
    rw [div_pow,he,hr,hr] at h
    change B*ISO.pairSquared (u i) (u j) (ISO.anglePoint qi) (ISO.anglePoint qj)=B*S i j
    exact congrArg (B*·) h.symm
  have hpr := InteriorSite.pair_order (fun i j => negativeFermionPair φ t B (q i) (q j))
  rw [original_pair_order] at hpr
  rw [←hpr]
  simp_rw [hp,Finset.prod_mul_distrib,Finset.prod_const,card_indexPairs]
  unfold edgeWeight particleNormalization
  change (exp ((n:ℂ)^2*l/2)/_)*(∏ i,(sinh (g i))⁻¹)*(∏ ij∈indexPairs n,S ij.1 ij.2)=_
  simp_rw [ho]
  rw [split_particle_power,hl]
  ring

theorem gaussian_normalization {A : ℝ} {B l : ℂ} (hB : ‖B‖≤A) (hl : exp l=B) (n : ℕ) :
    ‖exp ((n:ℂ)*l/2)/((n.factorial:ℂ)*(2*(Real.pi:ℂ))^(n-1))‖≤(max 1 A)^n := by
  let z := exp (l/2)
  have hz : z^2=B := by dsimp only [z];rw [←Complex.exp_nat_mul,show ((2:ℕ):ℂ)*(l/2)=l by push_cast;ring,hl]
  have hnorm : ‖z‖^2≤A := by rwa [←norm_pow,hz]
  have h₁ : ‖z‖≤max 1 A := by
    rcases le_total ‖z‖ 1 with h|h
    · exact h.trans (le_max_left _ _)
    · exact (show ‖z‖≤A by nlinarith only [h,hnorm,mul_nonneg (norm_nonneg z) (sub_nonneg.mpr h)]).trans (le_max_right _ _)
  have he : exp ((n:ℂ)*l/2)=z^n := by rw [show (n:ℂ)*l/2=(n:ℂ)*(l/2) by ring,Complex.exp_nat_mul]
  have hf : (1:ℝ)≤n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hπ : (1:ℝ)≤2*Real.pi := by linarith only [Real.pi_gt_three]
  rw [norm_div,he,norm_pow,norm_mul,Complex.norm_natCast,norm_pow,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  exact (div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le hf (one_le_pow₀ hπ))).trans (pow_le_pow_left₀ (norm_nonneg z) h₁ n)

end
end LinIsing.UISDC.Negative
