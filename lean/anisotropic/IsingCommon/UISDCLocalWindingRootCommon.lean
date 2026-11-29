import IsingCommon.UISDCLocalWindingIntegrals
import IsingCommon.UISDCLocalWindingIntegrability
import IsingCommon.UISDCLocalPhysicalBeta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Both first physical windings use the same canonical Rouché disk:
the sharp root on each bounded shape tends uniformly to zero as n grows. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric MeasureTheory
open IsingBulk.AnisoF002.NegativeHT.Angular
open scoped Topology BigOperators

theorem winding_radius_first (d : ℕ) (σ : ℝ) :
    realWindingRegion d σ 0=windingRegion d σ ∧ realWindingRegion d σ (-1)=windingRegion d σ := by
  simp [realWindingRegion,windingRegion,windingMass,oddLift]

theorem positive_winding_angles {d : ℕ} (v : constrainedPlane d) :
    (fun i=>(realWindingAngles 0 v i:ℂ))=shapeAngles (windingCenter (d+1)) v := by
  funext i
  change (((v:Ambient d) i+(oddLift 0:ℝ)*Real.pi/((d+1:ℕ):ℝ):ℝ):ℂ)=
    (((Real.pi/((d+1:ℕ):ℝ):ℝ):ℂ)+((v:Ambient d) i:ℂ))
  norm_num [oddLift]
  ring

theorem negative_winding_angles {d : ℕ} (v : constrainedPlane d) :
    (fun i=>(realWindingAngles (-1) v i:ℂ))= -(shapeAngles (windingCenter (d+1)) (-v)) := by
  funext i
  change (((v:Ambient d) i+(oddLift (-1):ℝ)*Real.pi/((d+1:ℕ):ℝ):ℝ):ℂ)=
    -(((Real.pi/((d+1:ℕ):ℝ):ℝ):ℂ)+((-v:Ambient d) i:ℂ))
  norm_num [oddLift]
  ring

theorem sharp_winding_in_any_disk {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ}
    (hη : η∈parameterSet F) {r D : ℝ} (hr : 0<r) (hD : 0<D) :
    ∀ᶠ d : ℕ in atTop,∀ v : constrainedPlane d,‖v‖^2<1 → ∀ t : ℂ,
      ‖t-saddlePosition F η (complexify v:Fin (d+1)→ℂ)‖≤D/((d+1:ℕ):ℝ)*shapeRemainder (complexify v:Fin (d+1)→ℂ) → t∈ball 0 r := by
  obtain ⟨K,hK,hcurv⟩ := hessian_close_uniform hF
  let L := 3*D+(K+1)
  have hL : 0<L := by dsimp only [L];positivity
  have hN : Tendsto (fun d : ℕ=>d+1) atTop atTop := tendsto_add_atTop_nat 1
  have hlim : Tendsto (fun n : ℕ=>L/(n:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hτ := hN.eventually (IsingBulk.Anisotropic.NegativeDominance.tau_complex_tendsto_zero.eventually (ball_mem_nhds (0:ℂ) (half_pos hr)))
  filter_upwards [hN.eventually hcurv,hN.eventually (hlim.eventually (Iio_mem_nhds (half_pos hr))),hτ] with d hk hb hτ
  intro v hv t ht
  let n := d+1
  have hn : (1:ℝ)≤n := by exact_mod_cast Nat.succ_pos d
  have hK' := (hk η hη).1.trans (div_le_self hK.le (by nlinarith only [hn,sq_nonneg ((n:ℝ)-1)] : 1≤(n:ℝ)^2))
  have htri := dist_triangle (modelH F η n) 1 0
  simp only [dist_eq_norm,sub_zero,norm_one] at htri
  have hH := htri.trans (add_le_add hK' (le_refl 1))
  have h := shift_from_sharp_bound F η v hD.le hH hv ht
  rw [(complexify_square v).2] at h
  have hs : ‖t-(tau n:ℂ)‖≤L/(n:ℝ) := h.trans (div_le_div_of_nonneg_right
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hv.le hL.le) (Nat.cast_nonneg _))
  have H := norm_add_le (t-(tau n:ℂ)) (tau n:ℂ)
  rw [sub_add_cancel] at H
  have b₁ : ‖t-(tau n:ℂ)‖<r/2 := hs.trans_lt hb
  have b₂ : ‖(tau n:ℂ)‖<r/2 := mem_ball_zero_iff.mp hτ
  exact mem_ball_zero_iff.mpr (H.trans_lt ((add_lt_add b₁ b₂).trans_eq (by ring)))

end
end LinIsing.UISDC.Negative

/-! The true winding set carries the manuscript's square-root count.
The estimate follows from the actual minimum mass pi² w²/n. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Real BoundaryJets.Tails
open scoped BigOperators

theorem winding_count {d : ℕ} {σ : ℝ} (hσ : 0<σ) :
    ((transferLiftIndices d).filter (fun k=>windingMass d k<σ)).card≤
      2*⌈Real.sqrt (((d+1:ℕ):ℝ)*σ/π^2)⌉₊+1 := by
  let N : ℝ := d+1
  let R := Real.sqrt (N*σ/π^2)
  let m : ℕ := ⌈R⌉₊
  have hN : 0<N := by dsimp [N];positivity
  have hπ := sq_pos_of_pos pi_pos
  have hs : 0≤N*σ/π^2 := by positivity
  have sub : (transferLiftIndices d).filter (fun k=>windingMass d k<σ)⊆Finset.Icc (-(m:ℤ)) (m:ℤ) := by
    intro k hk
    have hm := (Finset.mem_filter.mp hk).2
    change π^2*(oddLift k:ℝ)^2/((d+1:ℕ):ℝ)<σ at hm
    have hn' : ((d+1:ℕ):ℝ)=N := by simp [N]
    rw [hn'] at hm
    have hsq : (oddLift k:ℝ)^2<N*σ/π^2 := by
      apply (lt_div_iff₀ hπ).mpr
      simpa only [mul_comm] using (div_lt_iff₀ hN).mp hm
    have hab : |(oddLift k:ℝ)|<R := (sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp (by rw [sq_abs,Real.sq_sqrt hs];exact hsq)
    have hb : |k|≤|oddLift k| := by
      unfold oddLift
      rcases le_or_gt 0 k with h|h
      · rw [abs_of_nonneg h,abs_of_nonneg (show (0:ℤ)≤2*k+1 by omega)]
        omega
      · rw [abs_of_neg h,abs_of_neg (show 2*k+1<(0:ℤ) by omega)]
        omega
    have hM : (R:ℝ)≤(m:ℝ) := Nat.le_ceil R
    have hK : |k|≤(m:ℤ) := by exact_mod_cast (show |(k:ℝ)|≤(m:ℝ) from (by exact_mod_cast hb : |(k:ℝ)|≤|(oddLift k:ℝ)|).trans (hab.le.trans hM))
    exact Finset.mem_Icc.mpr (abs_le.mp hK)
  have hc := Finset.card_le_card sub
  have hcard : (Finset.Icc (-(m:ℤ)) (m:ℤ)).card=2*m+1 := by rw [Int.card_Icc];omega
  simpa only [m,R,N,Nat.cast_add,Nat.cast_one] using hc.trans_eq hcard

end
end LinIsing.UISDC.Negative

/-! Appendix A.2 on each actual winding plane, for its arbitrary
positive mass, and for a hard radial cutoff at every index. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set MeasureTheory Complex BoundaryJets.Appendix BoundaryJets.Appendix.CommonHalfPlaneBeta
open IsingBulk.AnisoF002.NegativeHT.Angular IsingBulk.AnisoF002.RegularTail
open scoped Topology BigOperators Interval

def roughBetaWeight {d : ℕ} (j : ℕ) (m : ℝ) (v : constrainedPlane d) :=
  planeVandermonde v/(m+‖v‖^2)^(j+1)

def roughBetaValue (n j : ℕ) (m : ℝ) :=
  fullGaussian n * m^(alpha n-(j:ℝ)-1)*Real.Gamma ((j:ℝ)+1-alpha n)/Real.Gamma ((j:ℝ)+1)

theorem winding_beta_moment {d : ℕ} (hd : 0<d) (j : ℕ) (hj : alpha (d+1)<(j:ℝ)+1) {m : ℝ} (hm : 0<m) :
    Integrable (roughBetaWeight (d:=d) j m) (independentMeasure d) ∧
      (∫ v : constrainedPlane d,roughBetaWeight j m v ∂independentMeasure d)=roughBetaValue (d+1) j m := by
  let n := d+1
  have hhp : InCommonOpenHalfPlane ((m:ℂ)+1*((0:ℝ)^2/(n:ℝ):ℝ)) 1 := by
    refine ⟨1,?_,?_⟩ <;> simp [hm]
  have hp : ((d:ℝ)+(n:ℝ)*((n:ℝ)-1))/2<((j+1:ℕ):ℝ) := by rw [physical_shape];simpa using hj
  let f := fun x : Fin (d+1)→ℝ => (retainedVandermonde (d+1) (d+1) le_rfl x:ℂ) /
    ((m:ℂ)+1*((∑ i,x i^2:ℝ):ℂ))^(j+1)
  have hI := Periods.affine_beta_integrable hd (d+1) le_rfl (j+1) hp (m:ℂ) 1 0 hhp
  have H := Periods.manuscript_beta_period hd (d+1) le_rfl (j+1) hp (m:ℂ) 1 0 hhp
  rw [Periods.independent_affine_integral d 0 f] at H
  have he (v : constrainedPlane d) : f (fun i=>(v:Ambient d) i+0/((d+1:ℕ):ℝ))=(roughBetaWeight j m v:ℂ) := by
    simp only [f,zero_div,add_zero,one_mul,←constrained_norm_sq]
    unfold roughBetaWeight planeVandermonde retainedVandermonde
    push_cast
    rfl
  have hi : Integrable (fun v : constrainedPlane d=>f (fun i=>(v:Ambient d) i+0/((d+1:ℕ):ℝ))) (independentMeasure d) := hI
  simp_rw [he] at hi H
  refine ⟨by simpa only [RCLike.re_eq_complex_re,Complex.ofReal_re] using hi.re,?_⟩
  rw [physical_shape,full_gaussian_from_period] at H
  simp only [zero_pow (by decide : 2≠0),zero_div,Complex.ofReal_zero,mul_zero,add_zero,Nat.cast_succ] at H
  have hre : (∫ v : constrainedPlane d,(roughBetaWeight j m v:ℂ) ∂independentMeasure d)=
      Complex.ofReal (∫ v : constrainedPlane d,roughBetaWeight j m v ∂independentMeasure d) := integral_ofReal
  rw [beta_branch_positive_scale hm (by norm_num:0<(1:ℂ).re),Complex.one_cpow,one_mul,hre] at H
  have hpow : alpha (d+1)-((j+1:ℕ):ℝ)=alpha (d+1)-(j:ℝ)-1 := by push_cast;ring
  rw [hpow] at H
  apply Complex.ofReal_injective
  unfold roughBetaValue
  rw [H]
  push_cast
  ring

theorem full_radial_constant (d : ℕ) : partialGaussianConstant d (d+1)=fullGaussian (d+1) := by
  unfold partialGaussianConstant
  rw [sqrt_power_as_rpow Real.pi_pos.le]
  rw [←full_gaussian_from_period]
  ring

theorem winding_ball_moment {d : ℕ} (hd : 0<d) {σ : ℝ} (hs : 0<σ) :
    (∫ v in {v : constrainedPlane d|‖v‖^2<σ},planeVandermonde v ∂independentMeasure d)=
      fullGaussian (d+1)*σ^(alpha (d+1))/Real.Gamma (alpha (d+1)+1) := by
  let α := alpha (d+1)
  have ha : 0<α := by
    change 0<(((d+1:ℕ):ℝ)^2-1)/2
    push_cast
    have h : (0:ℝ)<d := by exact_mod_cast hd
    nlinarith only [h,sq_nonneg (d:ℝ)]
  let f := (Iio σ).indicator (fun _ : ℝ=>(1:ℂ))
  let U := {v : constrainedPlane d|‖v‖^2<σ}
  have hU : MeasurableSet U := measurableSet_lt (continuous_norm.pow 2).measurable measurable_const
  have hs' : partialRadialShape d (d+1)=α := (partialRadialShape_eq hd (d+1)).trans (physical_shape d)
  have H := Periods.affine_radial_density hd (d+1) le_rfl f
  have hl (v : constrainedPlane d) : (partialPlaneVandermonde d (d+1) le_rfl v:ℂ)*f (‖v‖^2)=U.indicator (fun y=>(planeVandermonde y:ℂ)) v := by
    by_cases h : v∈U
    · have hq : ‖v‖^2∈Iio σ := h
      rw [indicator_of_mem h,show f (‖v‖^2)=1 from indicator_of_mem hq _,mul_one]
      rfl
    · have hq : ‖v‖^2∉Iio σ := h
      rw [indicator_of_notMem h,show f (‖v‖^2)=0 from indicator_of_notMem hq _,mul_zero]
  have hr (u : ℝ) : ((u^(α-1):ℝ):ℂ)*f u=(Iio σ).indicator (fun y=>((y^(α-1):ℝ):ℂ)) u := by
    by_cases hu : u∈Iio σ
    · rw [show f u=1 from indicator_of_mem hu _,indicator_of_mem hu,mul_one]
    · rw [show f u=0 from indicator_of_notMem hu _,indicator_of_notMem hu,mul_zero]
  simp_rw [hl] at H
  have hva : (∫ v in U,(planeVandermonde v:ℂ) ∂independentMeasure d)=
      Complex.ofReal (∫ v in U,planeVandermonde v ∂independentMeasure d) := integral_ofReal
  have hub : (∫ u in Ioo (0:ℝ) σ,((u^(α-1):ℝ):ℂ))=
      Complex.ofReal (∫ u in Ioo (0:ℝ) σ,u^(α-1)) := integral_ofReal
  rw [integral_indicator hU,hva,hs',full_radial_constant] at H
  simp_rw [hr] at H
  rw [setIntegral_indicator measurableSet_Iio,Ioi_inter_Iio,hub] at H
  have M : (∫ u in Ioo (0:ℝ) σ,u^(α-1))=σ^α/α := by
    rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hs.le,integral_rpow (Or.inl (by linarith : -1<α-1)),sub_add_cancel,
      Real.zero_rpow ha.ne',sub_zero]
  apply Complex.ofReal_injective
  change Complex.ofReal (∫ v in U,planeVandermonde v ∂independentMeasure d)=_
  rw [H,M]
  change _=((fullGaussian (d+1)*σ^α/Real.Gamma (α+1):ℝ):ℂ)
  rw [Real.Gamma_add_one ha.ne']
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end
end LinIsing.UISDC.Negative
