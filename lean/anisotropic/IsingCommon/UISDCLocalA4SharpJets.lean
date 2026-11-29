import IsingCommon.UISDCLocalA4SingularModels

/-! Original-route support for the local collision period. The declaration-level source ranges and roles are recorded in a4-reuse-declarations.tsv. -/

namespace BoundaryJets.Appendix
noncomputable section
open Complex Set Filter Asymptotics
open scoped Topology
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

theorem complexLogMonomial_mul_z (m : ℕ) (A z : ℂ) :
    z*complexLogMonomial m A z=((m+1 : ℕ) : ℂ)*complexLogMonomial (m+1) A z := by
  have hm : ((m+1 : ℕ) : ℂ)≠0 := by exact_mod_cast Nat.succ_ne_zero m
  have hf : (m.factorial : ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero m
  simp only [complexLogMonomial,Nat.factorial_succ,Nat.cast_mul,pow_succ]
  field_simp

theorem log_product_split (B : ℂ → ℂ) (m : ℕ) (A z : ℂ) :
    B z*complexLogMonomial m A z=B 0*complexLogMonomial m A z+
      ((m+1 : ℕ) : ℂ)*(dslope B 0 z*complexLogMonomial (m+1) A z) := by
  have h := complexLogMonomial_mul_z m A z
  rw [scalar_dslope_decomposition B z]
  linear_combination (dslope B 0 z)*h

theorem log_product_top_log_bound {B : ℂ → ℂ} (hB : AnalyticAt ℂ B 0)
    (m : ℕ) (A : ℂ) :
    (fun z => iteratedDeriv (m+1) (fun w => B w*complexLogMonomial m A w) z-B 0*A/z)
      =O[𝓝[slitPlane] 0] logarithmicWeight := by
  have hQ := analyticAt_scalar_dslope hB
  have ht := (log_product_derivative_log_bound hQ (m+1) (m+1) le_rfl A).const_mul_left
    ((m+1 : ℕ) : ℂ)
  apply ht.congr'
  · filter_upwards [nhdsWithin_le_nhds hQ.eventually_analyticAt,
      self_mem_nhdsWithin] with z hQz hz
    have heq : (fun w => B w*complexLogMonomial m A w)=ᶠ[𝓝 z]
        (fun w => B 0*complexLogMonomial m A w+
          ((m+1 : ℕ) : ℂ)*(dslope B 0 w*complexLogMonomial (m+1) A w)) :=
      Eventually.of_forall (log_product_split B m A)
    rw [heq.iteratedDeriv_eq (m+1),iteratedDeriv_fun_add
      (f := fun w => B 0*complexLogMonomial m A w)
      (g := fun w => ((m+1 : ℕ) : ℂ)*(dslope B 0 w*complexLogMonomial (m+1) A w))
      ((analyticAt_const.mul (complexLogMonomial_analyticAt m A hz)).contDiffAt)
      ((analyticAt_const.mul (hQz.mul (complexLogMonomial_analyticAt (m+1) A hz))).contDiffAt),
      iteratedDeriv_const_mul_field,iteratedDeriv_const_mul_field,
      complexLogMonomial_pole m A hz]
    ring
  · rfl

theorem analytic_log_singularity_top_log_bound {P B : ℂ → ℂ}
    (hP : AnalyticAt ℂ P 0) (hB : AnalyticAt ℂ B 0) (m : ℕ) (A : ℂ) :
    (fun z => iteratedDeriv (m+1) (fun w => P w+B w*complexLogMonomial m A w) z-B 0*A/z)
      =O[𝓝[slitPlane] 0] logarithmicWeight := by
  have hp : (iteratedDeriv (m+1) P) =O[𝓝[slitPlane] 0] logarithmicWeight := by
    have hc : ContinuousAt (iteratedDeriv (m+1) P) 0 := by
      simpa only [iteratedDeriv_eq_iterate] using (hP.iterated_deriv (m+1)).continuousAt
    exact ((hc.isBigO (F := ℝ)).mono nhdsWithin_le_nhds).trans
      (one_isBigO_logarithmicWeight _)
  have ht := hp.add (log_product_top_log_bound hB m A)
  apply ht.congr'
  · filter_upwards [nhdsWithin_le_nhds hP.eventually_analyticAt,
      nhdsWithin_le_nhds hB.eventually_analyticAt,self_mem_nhdsWithin] with z hPz hBz hz
    rw [iteratedDeriv_fun_add (f := P) (g := fun w => B w*complexLogMonomial m A w)
      hPz.contDiffAt (hBz.mul (complexLogMonomial_analyticAt m A hz)).contDiffAt]
    ring
  · rfl

theorem ray_tendsto_slit {tau : ℂ} (htau : tau∈slitPlane) :
    Tendsto (fun e : ℝ => tau*(e : ℂ)) (𝓝[>] 0) (𝓝[slitPlane] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hc : Continuous (fun e : ℝ => tau*(e : ℂ)) := by fun_prop
    have ht : Tendsto (fun e : ℝ => tau*(e : ℂ)) (𝓝 0) (𝓝 0) := by
      simpa using hc.tendsto (0 : ℝ)
    exact ht.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with e he
    rcases mem_slitPlane_iff.mp htau with hr|hi
    · apply mem_slitPlane_iff.mpr
      left
      simpa using mul_pos hr he
    · apply mem_slitPlane_iff.mpr
      right
      simpa using mul_ne_zero hi (ne_of_gt he)

theorem analytic_log_singularity_ray_sharp {P B : ℂ → ℂ}
    (hP : AnalyticAt ℂ P 0) (hB : AnalyticAt ℂ B 0) (m : ℕ) (A : ℂ)
    {tau : ℂ} (htau : tau∈slitPlane) :
    (fun e : ℝ => iteratedDeriv (m+1) (fun w => P w+B w*complexLogMonomial m A w)
      (tau*(e : ℂ))-B 0*A/(tau*(e : ℂ)))
      =O[𝓝[>] 0] (fun e => 1+|Real.log e|) :=
  ((analytic_log_singularity_top_log_bound hP hB m A).comp_tendsto (ray_tendsto_slit htau)).trans
    (logarithmicWeight_along_ray (slitPlane_ne_zero htau))

end
end BoundaryJets.Appendix


namespace BoundaryJets.Appendix
noncomputable section
open Complex Set Filter Asymptotics
open scoped Topology
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

theorem iteratedDeriv_mul_arg (j : ℕ) (f : ℂ → ℂ) (c t : ℂ) :
    iteratedDeriv j (fun u => f (c*u)) t=c^j*iteratedDeriv j f (c*t) := by
  induction j generalizing f t with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ,show iteratedDeriv j (fun u => f (c*u))=
      (fun u => c^j*iteratedDeriv j f (c*u)) by funext u; exact ih f u,
      deriv_const_mul_field,deriv_comp_mul_left,smul_eq_mul,iteratedDeriv_succ]
    ring

theorem iteratedDeriv_rescale (F : ℂ → ℂ) (j : ℕ) {c : ℂ} (hc : c≠0) (z : ℂ) :
    iteratedDeriv j F z=(c^j)⁻¹*
      iteratedDeriv j (fun w => F (c*w)) (z/c) := by
  rw [iteratedDeriv_mul_arg]
  rw [mul_div_cancel₀ _ hc]
  field_simp

/-- Scaling the singular variable keeps the branch on z/c.  No independent
choice of a power of c or of z is introduced. -/
theorem scaled_half_singularity_ray_limit {P B : ℂ → ℂ}
    (hP : AnalyticAt ℂ P 0) (hB : AnalyticAt ℂ B 0)
    (m : ℕ) (A : ℂ) {c tau : ℂ} (hc : c≠0) (htau : tau/c∈slitPlane) :
    Tendsto (fun e : ℝ =>
      iteratedDeriv m (fun z => P z+B z*complexHalfPrimitive m A (z/c)) (tau*(e : ℂ))-
        (B 0*A/c^m)/(tau*(e : ℂ)/c)^(1/2 : ℂ))
      (𝓝[>] 0) (𝓝 (iteratedDeriv m P 0)) := by
  have hp : AnalyticAt ℂ (fun w => P (c*w)) 0 :=
    hP.comp_of_eq (analyticAt_const.mul analyticAt_id) (by simp)
  have hb : AnalyticAt ℂ (fun w => B (c*w)) 0 :=
    hB.comp_of_eq (analyticAt_const.mul analyticAt_id) (by simp)
  have ht := ((analytic_half_singularity_top_limit hp hb m A).comp
    (ray_tendsto_slit htau)).const_mul ((c^m)⁻¹)
  have heq : (fun w => P (c*w)+B (c*w)*complexHalfPrimitive m A w)=
      (fun w => (fun z => P z+B z*complexHalfPrimitive m A (z/c)) (c*w)) := by
    funext w
    simp only [mul_div_cancel_left₀ _ hc]
  have hl : (c^m)⁻¹*iteratedDeriv m (fun w => P (c*w)) 0=iteratedDeriv m P 0 := by
    simpa using (iteratedDeriv_rescale P m hc 0).symm
  rw [hl] at ht
  apply ht.congr'
  filter_upwards [] with e
  simp only [Function.comp_def]
  rw [heq,← show tau*(e : ℂ)/c=tau/c*(e : ℂ) by ring,mul_sub,
    ← iteratedDeriv_rescale (fun z => P z+B z*complexHalfPrimitive m A (z/c)) m hc
      (tau*(e : ℂ))]
  simp only [mul_zero]
  ring

theorem scaled_log_singularity_ray_sharp {P B : ℂ → ℂ}
    (hP : AnalyticAt ℂ P 0) (hB : AnalyticAt ℂ B 0)
    (m : ℕ) (A : ℂ) {c tau : ℂ} (hc : c≠0) (htau : tau/c∈slitPlane) :
    (fun e : ℝ =>
      iteratedDeriv (m+1) (fun z => P z+B z*complexLogMonomial m A (z/c)) (tau*(e : ℂ))-
        (B 0*A/c^(m+1))/(tau*(e : ℂ)/c))
      =O[𝓝[>] 0] (fun e => 1+|Real.log e|) := by
  have hp : AnalyticAt ℂ (fun w => P (c*w)) 0 :=
    hP.comp_of_eq (analyticAt_const.mul analyticAt_id) (by simp)
  have hb : AnalyticAt ℂ (fun w => B (c*w)) 0 :=
    hB.comp_of_eq (analyticAt_const.mul analyticAt_id) (by simp)
  have ht := (analytic_log_singularity_ray_sharp hp hb m A htau).const_mul_left ((c^(m+1))⁻¹)
  have heq : (fun w => P (c*w)+B (c*w)*complexLogMonomial m A w)=
      (fun w => (fun z => P z+B z*complexLogMonomial m A (z/c)) (c*w)) := by
    funext w
    simp only [mul_div_cancel_left₀ _ hc]
  apply ht.congr'
  · filter_upwards [] with e
    rw [heq,← show tau*(e : ℂ)/c=tau/c*(e : ℂ) by ring,mul_sub,
      ← iteratedDeriv_rescale (fun z => P z+B z*complexLogMonomial m A (z/c)) (m+1) hc
        (tau*(e : ℂ))]
    simp only [mul_zero]
    ring
  · rfl

end
end BoundaryJets.Appendix


namespace BoundaryJets.Appendix
noncomputable section
open Complex Set Metric Filter Asymptotics
open scoped Topology
open BoundaryJets.RadialContinuation
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

theorem halfPowerCoefficient_ne_zero (m : ℕ) : (halfPowerCoefficient m : ℂ)≠0 := by
  apply Complex.ofReal_ne_zero.mpr
  unfold halfPowerCoefficient
  exact div_ne_zero (Real.sqrt_pos.mpr Real.pi_pos).ne'
    (Real.Gamma_pos_of_pos (by positivity)).ne'

def scalarHalfSingularCoefficient (j : ℕ) (c : ℂ) : ℂ :=
  ((Real.pi : ℂ)/(Real.sin (Real.pi*((j : ℝ)+1/2)) : ℝ))/
    (c*(halfPowerCoefficient j : ℂ))

def scalarLogSingularCoefficient (j : ℕ) (c : ℂ) : ℂ :=
  (-1 : ℂ)^(j+1)*(j.factorial : ℂ)/c

end
end BoundaryJets.Appendix


namespace BoundaryJets.Appendix
noncomputable section
open Complex Set Filter Asymptotics
open scoped Topology
open BoundaryJets.RadialContinuation CommonHalfPlaneBeta
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

theorem cpow_mul_positive_real {z : ℂ} (hz : z≠0) {e : ℝ} (he : 0<e) (p : ℂ) :
    (z*(e : ℂ))^p=z^p*(e : ℂ)^p := by
  have he0 : (e : ℂ)≠0 := by exact_mod_cast he.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hz he0),
    Complex.log_mul_ofReal e he z hz,add_mul,Complex.exp_add,
    Complex.cpow_def_of_ne_zero hz,Complex.cpow_def_of_ne_zero he0,
    Complex.ofReal_log he.le]
  ring

theorem half_cpow_positive_real {z : ℂ} (hz : z≠0) {e : ℝ} (he : 0<e) :
    (z*(e : ℂ))^(1/2 : ℂ)=z^(1/2 : ℂ)*(Real.sqrt e : ℂ) := by
  rw [cpow_mul_positive_real hz he]
  have hs : (e : ℂ)^(1/2 : ℂ)=(Real.sqrt e : ℂ) := by
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow he.le]
    norm_num
  rw [hs]

theorem scalarHalfSingularCoefficient_gamma (j : ℕ) {c : ℂ} (_hc : c≠0) :
    scalarHalfSingularCoefficient j c=
      (-1 : ℂ)^j*(Real.Gamma ((j : ℝ)+1/2) : ℂ)*(Real.sqrt Real.pi : ℂ)/c := by
  have hg : (Real.Gamma ((j : ℝ)+1/2) : ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hs : (Real.sqrt Real.pi : ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hs2 : (Real.sqrt Real.pi : ℂ)^2=(Real.pi : ℂ) := by
    exact_mod_cast Real.sq_sqrt Real.pi_pos.le
  unfold scalarHalfSingularCoefficient halfPowerCoefficient
  rw [stieltjes_half_integer_sine,Complex.ofReal_pow,Complex.ofReal_div]
  norm_num only [Complex.ofReal_neg,Complex.ofReal_one]
  simp only [div_eq_mul_inv,← inv_pow,inv_neg,inv_one,mul_inv,inv_inv]
  have he : (Real.pi : ℂ)*(Real.sqrt Real.pi : ℂ)⁻¹=(Real.sqrt Real.pi : ℂ) := by
    rw [← hs2,pow_two,mul_assoc,mul_inv_cancel₀ hs,mul_one]
  calc
    _ = (-1 : ℂ)^j*(Real.Gamma ((j : ℝ)+1/2) : ℂ)*c⁻¹*
        ((Real.pi : ℂ)*(Real.sqrt Real.pi : ℂ)⁻¹) := by ring
    _ = _ := by rw [he]; ring

def scalarHalfLeading (j : ℕ) (B0 tau c : ℂ) : ℂ :=
  (-1 : ℂ)^j*B0*(Real.Gamma ((j : ℝ)+1/2) : ℂ)*(Real.sqrt Real.pi : ℂ)*
    betaBranchPower ((j : ℝ)+1/2) (j+1) tau c

def scalarLogLeading (j : ℕ) (B0 tau c : ℂ) : ℂ :=
  (-1 : ℂ)^(j+1)*B0*(j.factorial : ℂ)*
    betaBranchPower ((j : ℝ)+1) (j+2) tau c

theorem scalar_half_leading_eq (j : ℕ) (B0 : ℂ) {c tau : ℂ}
    (hc : c≠0) (htau : tau/c∈slitPlane) {e : ℝ} (he : 0<e) :
    (B0*scalarHalfSingularCoefficient j c/c^j)/(tau*(e : ℂ)/c)^(1/2 : ℂ)=
      scalarHalfLeading j B0 tau c/(Real.sqrt e : ℂ) := by
  rw [scalarHalfSingularCoefficient_gamma j hc,
    show tau*(e : ℂ)/c=tau/c*(e : ℂ) by ring,
    half_cpow_positive_real (slitPlane_ne_zero htau) he]
  unfold scalarHalfLeading betaBranchPower
  have hp : (((j : ℝ)+1/2 : ℝ) : ℂ)-((j+1 : ℕ) : ℂ)=-(1/2 : ℂ) := by
    push_cast
    ring
  rw [hp,Complex.cpow_neg]
  simp only [pow_succ,inv_pow,div_eq_mul_inv,mul_inv]
  ring

theorem scalar_log_leading_eq (j : ℕ) (B0 : ℂ) {c tau : ℂ}
    (_hc : c≠0) (_htau : tau/c∈slitPlane) (e : ℝ) :
    (B0*scalarLogSingularCoefficient j c/c^(j+1))/(tau*(e : ℂ)/c)=
      scalarLogLeading j B0 tau c/(e : ℂ) := by
  unfold scalarLogSingularCoefficient scalarLogLeading betaBranchPower
  have hp : (((j : ℝ)+1 : ℝ) : ℂ)-((j+2 : ℕ) : ℂ)=-(1 : ℂ) := by
    push_cast
    ring
  rw [hp,Complex.cpow_neg,Complex.cpow_one]
  simp only [div_eq_mul_inv,mul_inv,inv_inv,inv_pow,pow_succ]
  ring

end
end BoundaryJets.Appendix


namespace BoundaryJets.Appendix
noncomputable section
open Complex
open IsingBulk.AnisoF002.NegativeHT.Angular
open CommonHalfPlaneBeta
set_option backward.isDefEq.respectTransparency false

def collisionLeadingGamma (dim k : ℕ) (nu : ℝ) (A0 d h tau : ℂ) : ℂ :=
  (-1 : ℂ)^k*A0*d^k*(constrainedGaussianIntegral dim : ℂ)*(Real.Gamma nu : ℂ)*
    betaBranchPower (radialShape dim) (k+1) (d*tau) h

theorem collision_beta_rescale (a : ℝ) (k : ℕ) {d h tau : ℂ} (hd : d≠0) :
    betaBranchPower a (k+1) tau (h/d)/d=
      d^k*betaBranchPower a (k+1) (d*tau) h := by
  unfold betaBranchPower
  rw [show tau/(h/d)=(d*tau)/h by field_simp]
  simp only [pow_succ]
  field_simp
  simp only [div_pow,one_div]
  ring

theorem collision_half_leading_gamma {dim : ℕ} (k : ℕ)
    (hshape : radialShape dim=(k : ℝ)+1/2) (A0 : ℂ) {d h tau : ℂ} (hd : d≠0) :
    scalarHalfLeading k
      (A0*(constrainedGaussianIntegral dim : ℂ)/(d*(Real.Gamma (radialShape dim) : ℂ)))
      tau (h/d)=collisionLeadingGamma dim k (1/2) A0 d h tau := by
  have hg : (Real.Gamma ((k : ℝ)+1/2) : ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [scalarHalfLeading,collisionLeadingGamma,hshape,Real.Gamma_one_half_eq]
  generalize (Real.Gamma ((k : ℝ)+1/2) : ℂ)=gamma at hg ⊢
  calc
    _ = ((-1 : ℂ)^k*A0*(constrainedGaussianIntegral dim : ℂ)*(Real.sqrt Real.pi : ℂ))*
        (betaBranchPower ((k : ℝ)+1/2) (k+1) tau (h/d)/d) := by field_simp [hg,hd]
    _ = _ := by rw [collision_beta_rescale ((k : ℝ)+1/2) k hd];ring

theorem collision_integer_leading_gamma {dim : ℕ} (j : ℕ)
    (hshape : radialShape dim=(j : ℝ)+1) (A0 : ℂ) {d h tau : ℂ} (hd : d≠0) :
    scalarLogLeading j
      (A0*(constrainedGaussianIntegral dim : ℂ)/(d*(Real.Gamma (radialShape dim) : ℂ)))
      tau (h/d)=collisionLeadingGamma dim (j+1) 1 A0 d h tau := by
  have hf : (j.factorial : ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero j
  rw [scalarLogLeading,collisionLeadingGamma,hshape,Real.Gamma_one,
    Real.Gamma_nat_eq_factorial,Complex.ofReal_natCast,Complex.ofReal_one,mul_one]
  rw [show j+2=(j+1)+1 by omega]
  calc
    _ = ((-1 : ℂ)^(j+1)*A0*(constrainedGaussianIntegral dim : ℂ))*
        (betaBranchPower ((j : ℝ)+1) ((j+1)+1) tau (h/d)/d) := by field_simp [hf,hd]
    _ = _ := by rw [collision_beta_rescale ((j : ℝ)+1) (j+1) hd];ring

end
end BoundaryJets.Appendix


namespace BoundaryJets.Appendix
noncomputable section
open Complex Set Filter
open scoped Topology
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

theorem ray_power_log_limit (p : ℕ) (hp : 0<p) {tau : ℂ} (htau : tau≠0) (C : ℂ) :
    Tendsto (fun e : ℝ => (tau*(e : ℂ))^p*(Complex.log (tau*(e : ℂ))+C))
      (𝓝[>] 0) (𝓝 0) := by
  have hl : Tendsto (fun e : ℝ => ((Real.log e*e^p : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_log_mul_rpow_nhdsGT_zero (show 0<(p : ℝ) by exact_mod_cast hp))
    simpa only [Function.comp_def,Real.rpow_natCast,Complex.ofReal_zero] using h
  have ht : Tendsto (fun e : ℝ => (e : ℂ)^p) (𝓝[>] 0) (𝓝 0) := by
    have h := (Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).pow p
    simpa only [Complex.ofReal_zero,zero_pow (by omega : p≠0)] using
      h.mono_left nhdsWithin_le_nhds
  have hsum := (hl.const_mul (tau^p)).add (ht.const_mul (tau^p*(Complex.log tau+C)))
  simp only [mul_zero,add_zero] at hsum
  apply hsum.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  rw [Complex.log_mul_ofReal e he tau htau]
  push_cast
  ring

theorem log_product_lower_ray_limit {B : ℂ → ℂ} (hB : AnalyticAt ℂ B 0)
    (m j : ℕ) (hj : j<m) (A : ℂ) {tau : ℂ} (htau : tau∈slitPlane) :
    Tendsto (fun e : ℝ => iteratedDeriv j (fun w => B w*complexLogMonomial m A w)
      (tau*(e : ℂ))) (𝓝[>] 0) (𝓝 0) := by
  let T (i : ℕ) (e : ℝ) :=
    ((j.choose i : ℂ)*iteratedDeriv i B (tau*(e : ℂ))*
      A/((m-(j-i)).factorial : ℂ))*
      ((tau*(e : ℂ))^(m-(j-i))*(Complex.log (tau*(e : ℂ))+
        ((harmonic m : ℂ)-(harmonic (m-(j-i)) : ℂ))))
  have ht : Tendsto (fun e : ℝ => tau*(e : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    (ray_tendsto_slit htau).mono_right nhdsWithin_le_nhds
  have hT (i : ℕ) (_hi : i∈Finset.range (j+1)) : Tendsto (T i) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (iteratedDeriv i B) 0 := by
      simpa only [iteratedDeriv_eq_iterate] using (hB.iterated_deriv i).continuousAt
    have hleft := ((hc.tendsto.comp ht).const_mul (j.choose i : ℂ)).mul_const A
    have hright := ray_power_log_limit (m-(j-i)) (by omega) (slitPlane_ne_zero htau)
      ((harmonic m : ℂ)-(harmonic (m-(j-i)) : ℂ))
    simpa only [T,mul_zero,Function.comp_def] using
      (hleft.div_const ((m-(j-i)).factorial : ℂ)).mul hright
  have hs : Tendsto (fun e => ∑ i∈Finset.range (j+1),T i e) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range (j+1)) hT
  apply hs.congr'
  filter_upwards [ht.eventually hB.eventually_analyticAt,
    (ray_tendsto_slit htau).eventually self_mem_nhdsWithin] with e hBe he
  rw [iteratedDeriv_fun_mul (f := B) (g := complexLogMonomial m A) hBe.contDiffAt
    (complexLogMonomial_analyticAt m A he).contDiffAt]
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedDeriv_complexLogMonomial m (j-i) (by omega) A he]
  dsimp [T]
  ring

end
end BoundaryJets.Appendix


namespace BoundaryJets.Appendix
noncomputable section
open Complex Set Filter Asymptotics
open scoped Topology
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

theorem rescale_ray_limit (F : ℂ → ℂ) (j : ℕ) {c tau L : ℂ} (hc : c≠0)
    (h : Tendsto (fun e : ℝ => iteratedDeriv j (fun w => F (c*w)) (tau/c*(e : ℂ)))
      (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun e : ℝ => iteratedDeriv j F (tau*(e : ℂ)))
      (𝓝[>] 0) (𝓝 ((c^j)⁻¹*L)) := by
  apply (h.const_mul ((c^j)⁻¹)).congr'
  apply Eventually.of_forall
  intro e
  dsimp only
  rw [← show tau*(e : ℂ)/c=tau/c*(e : ℂ) by ring]
  exact (iteratedDeriv_rescale F j hc _).symm

theorem rescale_ray_isBigO (F : ℂ → ℂ) (j : ℕ) {c tau : ℂ} (hc : c≠0)
    (R : ℝ → ℝ)
    (h : (fun e : ℝ => iteratedDeriv j (fun w => F (c*w)) (tau/c*(e : ℂ))) =O[𝓝[>] 0] R) :
    (fun e : ℝ => iteratedDeriv j F (tau*(e : ℂ))) =O[𝓝[>] 0] R := by
  apply (h.const_mul_left ((c^j)⁻¹)).congr'
  · apply Eventually.of_forall
    intro e
    dsimp only
    rw [← show tau*(e : ℂ)/c=tau/c*(e : ℂ) by ring]
    exact (iteratedDeriv_rescale F j hc _).symm
  · rfl

theorem analytic_half_lower_limit {P B : ℂ → ℂ}
    (hP : AnalyticAt ℂ P 0) (hB : AnalyticAt ℂ B 0)
    (m j : ℕ) (hj : j<m) (A : ℂ) :
    Tendsto (fun z => iteratedDeriv j (fun w => P w+B w*complexHalfPrimitive m A w) z)
      (𝓝[slitPlane] 0) (𝓝 (iteratedDeriv j P 0)) := by
  have hp : ContinuousAt (iteratedDeriv j P) 0 := by
    simpa only [iteratedDeriv_eq_iterate] using (hP.iterated_deriv j).continuousAt
  have ht := (hp.tendsto.mono_left nhdsWithin_le_nhds).add (half_product_lower_limit hB m j hj A)
  simp only [add_zero] at ht
  apply ht.congr'
  filter_upwards [nhdsWithin_le_nhds hP.eventually_analyticAt,
    nhdsWithin_le_nhds hB.eventually_analyticAt,self_mem_nhdsWithin] with z hPz hBz hz
  rw [iteratedDeriv_fun_add (f := P) (g := fun w => B w*complexHalfPrimitive m A w)
    hPz.contDiffAt (hBz.mul (complexHalfPrimitive_analyticAt m A hz)).contDiffAt]

theorem analytic_log_lower_ray_limit {P B : ℂ → ℂ}
    (hP : AnalyticAt ℂ P 0) (hB : AnalyticAt ℂ B 0)
    (m j : ℕ) (hj : j<m) (A : ℂ) {tau : ℂ} (htau : tau∈slitPlane) :
    Tendsto (fun e : ℝ => iteratedDeriv j (fun w => P w+B w*complexLogMonomial m A w)
      (tau*(e : ℂ))) (𝓝[>] 0) (𝓝 (iteratedDeriv j P 0)) := by
  have hr := (ray_tendsto_slit htau).mono_right nhdsWithin_le_nhds
  have hp : ContinuousAt (iteratedDeriv j P) 0 := by
    simpa only [iteratedDeriv_eq_iterate] using (hP.iterated_deriv j).continuousAt
  have ht := (hp.tendsto.comp hr).add (log_product_lower_ray_limit hB m j hj A htau)
  simp only [add_zero] at ht
  apply ht.congr'
  filter_upwards [hr.eventually hP.eventually_analyticAt,hr.eventually hB.eventually_analyticAt,
    (ray_tendsto_slit htau).eventually self_mem_nhdsWithin] with e hPe hBe he
  simp only [Function.comp_def]
  rw [iteratedDeriv_fun_add (f := P) (g := fun w => B w*complexLogMonomial m A w)
    hPe.contDiffAt (hBe.mul (complexLogMonomial_analyticAt m A he)).contDiffAt]

theorem scaled_half_lower_ray_limit {P B : ℂ → ℂ}
    (hP : AnalyticAt ℂ P 0) (hB : AnalyticAt ℂ B 0)
    (m j : ℕ) (hj : j<m) (A : ℂ) {c tau : ℂ} (hc : c≠0) (htau : tau/c∈slitPlane) :
    Tendsto (fun e : ℝ =>
      iteratedDeriv j (fun z => P z+B z*complexHalfPrimitive m A (z/c)) (tau*(e : ℂ)))
      (𝓝[>] 0) (𝓝 (iteratedDeriv j P 0)) := by
  have hp : AnalyticAt ℂ (fun w => P (c*w)) 0 :=
    hP.comp_of_eq (analyticAt_const.mul analyticAt_id) (by simp)
  have hb : AnalyticAt ℂ (fun w => B (c*w)) 0 :=
    hB.comp_of_eq (analyticAt_const.mul analyticAt_id) (by simp)
  have ht := (analytic_half_lower_limit hp hb m j hj A).comp (ray_tendsto_slit htau)
  have hte : Tendsto (fun e : ℝ =>
      iteratedDeriv j (fun w => (fun z => P z+B z*complexHalfPrimitive m A (z/c)) (c*w))
        (tau/c*(e : ℂ))) (𝓝[>] 0) (𝓝 (iteratedDeriv j (fun w => P (c*w)) 0)) := by
    simpa only [Function.comp_def,mul_div_cancel_left₀ _ hc] using ht
  have hr := rescale_ray_limit (fun z => P z+B z*complexHalfPrimitive m A (z/c)) j hc hte
  have hl : (c^j)⁻¹*iteratedDeriv j (fun w => P (c*w)) 0=iteratedDeriv j P 0 := by
    simpa using (iteratedDeriv_rescale P j hc 0).symm
  rwa [hl] at hr

theorem scaled_log_lower_ray_limit {P B : ℂ → ℂ}
    (hP : AnalyticAt ℂ P 0) (hB : AnalyticAt ℂ B 0)
    (m j : ℕ) (hj : j<m) (A : ℂ) {c tau : ℂ} (hc : c≠0) (htau : tau/c∈slitPlane) :
    Tendsto (fun e : ℝ =>
      iteratedDeriv j (fun z => P z+B z*complexLogMonomial m A (z/c)) (tau*(e : ℂ)))
      (𝓝[>] 0) (𝓝 (iteratedDeriv j P 0)) := by
  have hp : AnalyticAt ℂ (fun w => P (c*w)) 0 :=
    hP.comp_of_eq (analyticAt_const.mul analyticAt_id) (by simp)
  have hb : AnalyticAt ℂ (fun w => B (c*w)) 0 :=
    hB.comp_of_eq (analyticAt_const.mul analyticAt_id) (by simp)
  have ht := analytic_log_lower_ray_limit hp hb m j hj A htau
  have hte : Tendsto (fun e : ℝ =>
      iteratedDeriv j (fun w => (fun z => P z+B z*complexLogMonomial m A (z/c)) (c*w))
        (tau/c*(e : ℂ))) (𝓝[>] 0) (𝓝 (iteratedDeriv j (fun w => P (c*w)) 0)) := by
    simpa only [mul_div_cancel_left₀ _ hc] using ht
  have hr := rescale_ray_limit (fun z => P z+B z*complexLogMonomial m A (z/c)) j hc hte
  have hl : (c^j)⁻¹*iteratedDeriv j (fun w => P (c*w)) 0=iteratedDeriv j P 0 := by
    simpa using (iteratedDeriv_rescale P j hc 0).symm
  rwa [hl] at hr

theorem scaled_log_last_ray_bound {P B : ℂ → ℂ}
    (hP : AnalyticAt ℂ P 0) (hB : AnalyticAt ℂ B 0)
    (m : ℕ) (A : ℂ) {c tau : ℂ} (hc : c≠0) (htau : tau/c∈slitPlane) :
    (fun e : ℝ =>
      iteratedDeriv m (fun z => P z+B z*complexLogMonomial m A (z/c)) (tau*(e : ℂ)))
      =O[𝓝[>] 0] (fun e => 1+|Real.log e|) := by
  have hp : AnalyticAt ℂ (fun w => P (c*w)) 0 :=
    hP.comp_of_eq (analyticAt_const.mul analyticAt_id) (by simp)
  have hb : AnalyticAt ℂ (fun w => B (c*w)) 0 :=
    hB.comp_of_eq (analyticAt_const.mul analyticAt_id) (by simp)
  have hpc : ContinuousAt (iteratedDeriv m (fun w => P (c*w))) 0 := by
    simpa only [iteratedDeriv_eq_iterate] using (hp.iterated_deriv m).continuousAt
  have hpO : iteratedDeriv m (fun w => P (c*w)) =O[𝓝[slitPlane] 0] logarithmicWeight :=
    ((hpc.isBigO (F := ℝ)).mono nhdsWithin_le_nhds).trans (one_isBigO_logarithmicWeight _)
  have hs := hpO.add (log_product_derivative_log_bound hb m m le_rfl A)
  have hG : (fun w => iteratedDeriv m (fun z => P (c*z)+B (c*z)*complexLogMonomial m A z) w)
      =O[𝓝[slitPlane] 0] logarithmicWeight := by
    apply hs.congr'
    · filter_upwards [nhdsWithin_le_nhds hp.eventually_analyticAt,
        nhdsWithin_le_nhds hb.eventually_analyticAt,self_mem_nhdsWithin] with z hpz hbz hz
      rw [iteratedDeriv_fun_add (f := fun w => P (c*w))
        (g := fun w => B (c*w)*complexLogMonomial m A w)
        hpz.contDiffAt (hbz.mul (complexLogMonomial_analyticAt m A hz)).contDiffAt]
    · rfl
  have ht := (hG.comp_tendsto (ray_tendsto_slit htau)).trans
    (logarithmicWeight_along_ray (slitPlane_ne_zero htau))
  apply rescale_ray_isBigO (fun z => P z+B z*complexLogMonomial m A (z/c)) m hc _
  simpa only [mul_div_cancel_left₀ _ hc,Function.comp_def] using ht

end
end BoundaryJets.Appendix


namespace BoundaryJets.Appendix
noncomputable section
open Complex Set Metric Filter Asymptotics
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem local_half_plane_iteratedDeriv_eq {F G : ℂ → ℂ} {delta : ℝ} {u : ℂ}
    (heq : ∀ z : ℂ,‖z‖<delta → 0<(u*z).re → F z=G z)
    (j : ℕ) {z : ℂ} (hz : ‖z‖<delta) (hsector : 0<(u*z).re) :
    iteratedDeriv j F z=iteratedDeriv j G z := by
  have hzs : z∈ball (0 : ℂ) delta := by simpa only [mem_ball,dist_zero_right] using hz
  have ho : IsOpen {w : ℂ | 0<(u*w).re} := isOpen_lt continuous_const (by fun_prop)
  have hh : F=ᶠ[𝓝 z] G := by
    filter_upwards [isOpen_ball.mem_nhds hzs,ho.mem_nhds hsector] with w hw hs
    exact heq w (by simpa only [mem_ball,dist_zero_right] using hw) hs
  exact hh.iteratedDeriv_eq j

theorem local_half_plane_ray_jets {F G : ℂ → ℂ} {delta : ℝ} {u tau : ℂ}
    (hd : 0<delta) (htau : 0<(u*tau).re)
    (heq : ∀ z : ℂ,‖z‖<delta → 0<(u*z).re → F z=G z) (j : ℕ) :
    (fun e : ℝ => iteratedDeriv j F (tau*(e : ℂ)))=ᶠ[𝓝[>] 0]
      (fun e : ℝ => iteratedDeriv j G (tau*(e : ℂ))) := by
  have ht : Tendsto (fun e : ℝ => tau*(e : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun e : ℝ => tau*(e : ℂ)) := by fun_prop
    simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  filter_upwards [ht.eventually (ball_mem_nhds (0 : ℂ) hd),self_mem_nhdsWithin] with e he hepos
  apply local_half_plane_iteratedDeriv_eq heq j
  · simpa only [mem_ball,dist_zero_right] using he
  · simpa only [← mul_assoc,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero] using mul_pos htau hepos

end
end BoundaryJets.Appendix


namespace BoundaryJets.Appendix
noncomputable section
open Complex Filter Set Metric MeasureTheory Asymptotics
open IsingBulk.AnisoF002.NegativeHT IsingBulk.AnisoF002.NegativeHT.Angular
open CommonHalfPlaneBeta
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace CollisionPeriodDecomposition

theorem half_model {dim k : ℕ}
    {A D : ℂ × zeroSumDisplacements (dim+1) → ℂ}
    {chi : constrainedPlane dim → ℂ} {d h tau : ℂ}
    (p : CollisionPeriodDecomposition dim A D chi d h tau (halfCollisionSingularity k)) :
    ∀ z : ℂ,‖z‖<p.radius → 0<(p.direction*z).re →
      collisionCutoffIntegral dim A D chi z=p.regular z+p.amplitude z*
        complexHalfPrimitive k (scalarHalfSingularCoefficient k (h/d)) (z/(h/d)) := by
  intro z hz hs
  rw [(p.integral_eq z hz hs).2]
  unfold halfCollisionSingularity complexHalfPrimitive scalarHalfSingularCoefficient
  field_simp [halfPowerCoefficient_ne_zero k]

theorem integer_model {dim j : ℕ}
    {A D : ℂ × zeroSumDisplacements (dim+1) → ℂ}
    {chi : constrainedPlane dim → ℂ} {d h tau : ℂ}
    (p : CollisionPeriodDecomposition dim A D chi d h tau (integerCollisionSingularity j)) :
    ∀ z : ℂ,‖z‖<p.radius → 0<(p.direction*z).re →
      collisionCutoffIntegral dim A D chi z=p.regular z+p.amplitude z*
        complexLogMonomial j (scalarLogSingularCoefficient j (h/d)) (z/(h/d)) := by
  intro z hz hs
  rw [(p.integral_eq z hz hs).2]
  unfold integerCollisionSingularity complexLogMonomial scalarLogSingularCoefficient
  have hf : (j.factorial : ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero j
  field_simp

theorem half_sharp {dim k : ℕ}
    {A D : ℂ × zeroSumDisplacements (dim+1) → ℂ}
    {chi : constrainedPlane dim → ℂ} {d h tau : ℂ}
    (p : CollisionPeriodDecomposition dim A D chi d h tau (halfCollisionSingularity k))
    (hd : d≠0) (hh : h≠0) (hshape : radialShape dim=(k : ℝ)+1/2) :
    Tendsto (fun e : ℝ => iteratedDeriv k (collisionCutoffIntegral dim A D chi) (tau*(e : ℂ))-
      collisionLeadingGamma dim k (1/2) (A (0,0)) d h tau/(Real.sqrt e : ℂ))
      (𝓝[>] 0) (𝓝 (iteratedDeriv k p.regular 0)) ∧
    ((fun e : ℝ => iteratedDeriv k (collisionCutoffIntegral dim A D chi) (tau*(e : ℂ))-
      collisionLeadingGamma dim k (1/2) (A (0,0)) d h tau/(Real.sqrt e : ℂ))
      =O[𝓝[>] 0] (fun _ => (1 : ℝ))) ∧
    ∀ j : ℕ,j<k → Tendsto (fun e : ℝ =>
      iteratedDeriv j (collisionCutoffIntegral dim A D chi) (tau*(e : ℂ)))
      (𝓝[>] 0) (𝓝 (iteratedDeriv j p.regular 0)) := by
  have hc : h/d≠0 := div_ne_zero hh hd
  have hs : tau/(h/d)∈slitPlane :=
    (common_half_plane_ratio_slit ⟨p.direction,p.ray_positive,p.curvature_positive⟩).2
  have hL : scalarHalfLeading k (p.amplitude 0) tau (h/d)=
      collisionLeadingGamma dim k (1/2) (A (0,0)) d h tau := by
    rw [p.amplitude_zero]
    exact collision_half_leading_gamma k hshape _ hd
  have ht := scaled_half_singularity_ray_limit p.regular_analytic p.amplitude_analytic k
    (scalarHalfSingularCoefficient k (h/d)) hc hs
  have htop : Tendsto (fun e : ℝ =>
      iteratedDeriv k (collisionCutoffIntegral dim A D chi) (tau*(e : ℂ))-
        collisionLeadingGamma dim k (1/2) (A (0,0)) d h tau/(Real.sqrt e : ℂ))
      (𝓝[>] 0) (𝓝 (iteratedDeriv k p.regular 0)) := by
    apply ht.congr'
    filter_upwards [local_half_plane_ray_jets p.radius_pos p.ray_positive p.half_model k,
      self_mem_nhdsWithin] with e he hepos
    rw [he,← hL,← scalar_half_leading_eq k (p.amplitude 0) hc hs hepos]
  refine ⟨htop,htop.isBigO_one ℝ,?_⟩
  intro j hj
  have hlow := scaled_half_lower_ray_limit p.regular_analytic p.amplitude_analytic k j hj
    (scalarHalfSingularCoefficient k (h/d)) hc hs
  exact hlow.congr' (local_half_plane_ray_jets p.radius_pos p.ray_positive p.half_model j).symm

theorem integer_sharp {dim j : ℕ}
    {A D : ℂ × zeroSumDisplacements (dim+1) → ℂ}
    {chi : constrainedPlane dim → ℂ} {d h tau : ℂ}
    (p : CollisionPeriodDecomposition dim A D chi d h tau (integerCollisionSingularity j))
    (hd : d≠0) (hh : h≠0) (hshape : radialShape dim=(j : ℝ)+1) :
    ((fun e : ℝ => iteratedDeriv (j+1) (collisionCutoffIntegral dim A D chi) (tau*(e : ℂ))-
      collisionLeadingGamma dim (j+1) 1 (A (0,0)) d h tau/(e : ℂ))
      =O[𝓝[>] 0] (fun e => 1+|Real.log e|)) ∧
    (∀ i : ℕ,i<j → Tendsto (fun e : ℝ =>
      iteratedDeriv i (collisionCutoffIntegral dim A D chi) (tau*(e : ℂ)))
      (𝓝[>] 0) (𝓝 (iteratedDeriv i p.regular 0))) ∧
    ((fun e : ℝ => iteratedDeriv j (collisionCutoffIntegral dim A D chi) (tau*(e : ℂ)))
      =O[𝓝[>] 0] (fun e => 1+|Real.log e|)) := by
  have hc : h/d≠0 := div_ne_zero hh hd
  have hs : tau/(h/d)∈slitPlane :=
    (common_half_plane_ratio_slit ⟨p.direction,p.ray_positive,p.curvature_positive⟩).2
  have hL : scalarLogLeading j (p.amplitude 0) tau (h/d)=
      collisionLeadingGamma dim (j+1) 1 (A (0,0)) d h tau := by
    rw [p.amplitude_zero]
    exact collision_integer_leading_gamma j hshape _ hd
  have ht := scaled_log_singularity_ray_sharp p.regular_analytic p.amplitude_analytic j
    (scalarLogSingularCoefficient j (h/d)) hc hs
  refine ⟨?_,?_,?_⟩
  · apply ht.congr'
    · filter_upwards [local_half_plane_ray_jets p.radius_pos p.ray_positive p.integer_model (j+1)] with e he
      rw [he,← hL,← scalar_log_leading_eq j (p.amplitude 0) hc hs e]
    · rfl
  · intro i hi
    have hlow := scaled_log_lower_ray_limit p.regular_analytic p.amplitude_analytic j i hi
      (scalarLogSingularCoefficient j (h/d)) hc hs
    exact hlow.congr' (local_half_plane_ray_jets p.radius_pos p.ray_positive p.integer_model i).symm
  · have hlast := scaled_log_last_ray_bound p.regular_analytic p.amplitude_analytic j
      (scalarLogSingularCoefficient j (h/d)) hc hs
    exact hlast.congr' (local_half_plane_ray_jets p.radius_pos p.ray_positive p.integer_model j).symm .rfl

end CollisionPeriodDecomposition

end
end BoundaryJets.Appendix

