import IsingCommon.UISDCLocalWindingComparison

/-! Manuscript 2463–2510: the exact oriented first winding differs
from the full complex beta period by the physical positive period times
O(n/√j + exp(−n²)). Each integral in the conclusion is absolutely
convergent for the same selected root and parameter. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex MeasureTheory Metric
open IsingBulk.AnisoF002.NegativeHT.Angular
open scoped Topology BigOperators

theorem polar_shape {d : ℕ} {v : constrainedPlane d} (hv : v≠0) : ∃ θ : AngularSphere d,‖v‖ • θ.val=v := by
  have h : 0<‖v‖ := norm_pos_iff.mpr hv
  refine ⟨⟨‖v‖⁻¹ • v,?_⟩,?_⟩
  · rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),inv_mul_cancel₀ h.ne']
  · change ‖v‖ • (‖v‖⁻¹ • v)=v
    rw [smul_smul,mul_inv_cancel₀ h.ne',one_smul]

theorem physical_first_winding_beta_cutoff {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ} (hη : η∈parameterSet F) :
    ∃ σ₀>0,∃ κ>0,∃ A>0,∃ D>0,∀ σ∈Ioc (0:ℝ) σ₀,∀ᶠ d : ℕ in atTop, Odd (d+1) → ∃ T : complexPlane (d+1)→ℂ,
      AnalyticOnNhd ℂ T (shapeBall (d+1) σ) ∧
      (∀ v∈windingRegion d σ,windingField F η (complexify v:Fin (d+1)→ℂ) (T (complexify v))=0 ∧ 0<(T (complexify v)).re ∧
       ‖T (complexify v)-saddlePosition F η (complexify v:Fin (d+1)→ℂ)‖≤
         D/((d+1:ℕ):ℝ)*shapeRemainder (complexify v:Fin (d+1)→ℂ)) ∧
      ∀ j : ℕ,1≤j → let n := d+1
        let N : ℝ := n
        let δ := N/Real.sqrt j
        let h := modelH F η n
        let ρ := residueConstant F η n
        let p := windingDensity F η j (windingCenter n) T
        let m := windingDensity F η j (-windingCenter n) (fun w => T (-w))
        let U := windingRegion d σ
        let ν := independentMeasure d
        (IntegrableOn p U ν ∧ IntegrableOn m U ν ∧ (∫ v in U,m v ∂ν)=∫ v in U,p v ∂ν) ∧
        (δ≤κ → ‖(∫ v in U,p v ∂ν)-ρ*physicalBetaPeriod d j h‖≤
          ‖ρ‖*(physicalBetaPeriod d j (h.re:ℂ)).re*(A*δ+2*Real.exp (-N^2))) := by
  obtain ⟨S,hS,C,hC,K,hK,A,hA,H,hH,hE⟩ := physical_radial_error hF hη
  obtain ⟨R,hR,hReg⟩ := selected_winding_regular hF hη hC
  let σ₀ := min R S/2
  have hσ₀ : 0<σ₀ := half_pos (lt_min hR hS)
  let κ := min (1/4) (1/H)
  have hκ : 0<κ := lt_min (by norm_num) (one_div_pos.mpr hH)
  obtain ⟨G,hG,hAng⟩ := angular_exp_perturbation
  refine ⟨σ₀,hσ₀,κ,hκ,G*H,mul_pos hG hH,C,hC,?_⟩
  intro σ hcut
  have hσ := hcut.1
  have hσ' : σ<min R S := hcut.2.trans_lt (half_lt_self (lt_min hR hS))
  obtain ⟨k,hk⟩ := exists_nat_ge (K*S)
  have hs : Tendsto (fun d : ℕ => d+1) atTop atTop := tendsto_add_atTop_nat 1
  filter_upwards [hE,hReg,central_shapes_inside hF hσ,hs.eventually (hessian_real_bounds hF),hs.eventually (eventually_ge_atTop k),eventually_ge_atTop (2:ℕ)] with d hE hReg hinside hHess hBig hd
  intro ho
  let n := d+1
  let N : ℝ := n
  let h := modelH F η n
  let a := h.re
  let ρ := residueConstant F η n
  let U := windingRegion d σ
  let ν := independentMeasure d
  obtain ⟨T,hT,hroot,hE⟩ := hE ho
  have hR₀ := hReg ho S T hT hroot
  have hS₀ := hσ'.trans_le (min_le_right _ _)
  have hvU {v : constrainedPlane d} (hv : v∈U) : ‖v‖^2<S := by
    change ‖v‖^2<σ-Real.pi^2/N at hv
    exact (hv.trans_le (sub_le_self σ (by positivity))).trans hS₀
  refine ⟨T,hT.mono (fun w hw => (show displacementSquare n w<σ from hw).trans hS₀),fun v hv => hroot v (hvU hv),?_⟩
  intro j hj
  let δ := N/Real.sqrt j
  let u := H*δ
  let p := windingDensity F η j (windingCenter n) T
  let b := Real.exp (K*N*S)
  let P := (physicalBetaPeriod d j (a:ℂ)).re
  let V := shapeTail d a (32*δ^2)
  let tail := ∫ v in V,betaRealKernel d j (a/2) v ∂ν
  have hn : 0<N := by dsimp [N,n];positivity
  have hj' : 0<(j:ℝ) := by exact_mod_cast hj
  have hδ : 0<δ := div_pos hn (Real.sqrt_pos.mpr hj')
  have hu : 0<u := mul_pos hH hδ
  obtain ⟨⟨hit,him⟩,hiref⟩ := winding_integrable_on_smaller F η j T hσ hσ' (fun v hv => hR₀ v hv j)
  refine ⟨⟨hit,him,hiref⟩,?_⟩
  intro hsmall
  have hδ₁ : δ≤1/4 := hsmall.trans (min_le_left _ _)
  have hus : u≤1 := by
    have he := (le_div_iff₀ hH).mp (hsmall.trans (min_le_right _ _))
    change H*δ≤1
    linarith only [he]
  have hδs : δ≤1 := hδ₁.trans (by norm_num)
  have hscale : δ^2=N^2/(j:ℝ) := by dsimp only [δ];rw [div_pow,Real.sq_sqrt hj'.le]
  have hε : N^2/(j:ℝ)≤1/16 := by rw [←hscale];exact (pow_le_pow_left₀ hδ.le hδ₁ 2).trans_eq (by norm_num)
  have hconv : alpha n<(j:ℝ)+1 := by have hh := (div_le_iff₀ hj').mp hε;change (N^2-1)/2<(j:ℝ)+1;linarith
  have ha : 0<a := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (hHess η hη).1
  have hP : 0<P := (positive_beta_real_mass (d:=d) (by omega) j hconv ha).2
  have hb : 1≤b := Real.one_le_exp (by dsimp only [N,n];positivity)
  have hc : K*N*S≤N^2 := by
    have hN : (k:ℝ)≤N := by dsimp only [N,n];exact_mod_cast hBig
    have hh := mul_le_mul_of_nonneg_right (hk.trans hN) hn.le
    linarith only [hh]
  have htrue {v : constrainedPlane d} (hv : v≠0) (hvU' : v∈U) :
      (shapeX a v≤32*δ^2 → ‖p v-ρ*physicalBetaKernel d j h v‖≤‖ρ‖*(betaRealKernel d j a v*Fourth.angularLift (angularError u) v)) ∧
      ‖p v‖≤‖ρ‖*b*betaRealKernel d j (a/2) v := by
    obtain ⟨θ,hθ⟩ := polar_shape hv
    let r := ‖v‖
    have hr : 0<r := norm_pos_iff.mpr hv
    have he := hE r hr.le (hvU hvU') θ j hj
    have hx : radiusX F η n r=shapeX a v := rfl
    have hφ : Fourth.angularLift (angularError u) v=angularError u θ := by
      calc _=Fourth.angularLift (angularError u) (r • θ.val) := congrArg _ hθ.symm
           _=_ := Fourth.angularLift_on_ray (angularError u) θ (⟨r,hr⟩ : Ioi (0:ℝ))
    obtain ⟨_,hec,het⟩ := he
    rw [show r • θ.val=v from hθ] at hec het
    constructor
    · intro hvx
      have he := hec hδs (hx ▸ hvx)
      rw [hφ]
      exact he.trans_eq (by dsimp only [angularError,u];ring)
    · rw [kernel_shapeX,half_shapeX]
      exact het.trans_eq (by rw [hx];ring)
  have hcent (v : constrainedPlane d) (hv : v≠0) (hc : v∉V) : v∈U ∧ ‖p v-ρ*physicalBetaKernel d j h v‖≤‖ρ‖*(betaRealKernel d j a v*Fourth.angularLift (angularError u) v) := by
    have hx : shapeX a v≤32*δ^2 := le_of_not_gt hc
    have hU := hinside η hη v δ hδ.le hδs hx
    exact ⟨hU,(htrue hv hU).1 hx⟩
  have htail (v : constrainedPlane d) (hv : v∈U) (ht : v∈V) : ‖p v‖≤‖ρ‖*b*betaRealKernel d j (a/2) v := by
    have hne : v≠0 := by
      intro e
      change 32*δ^2<shapeX a v at ht
      rw [e,show shapeX a (0:constrainedPlane d)=0 by simp [shapeX]] at ht
      linarith only [ht,sq_nonneg δ]
    exact (htrue hne hv).2
  have bound := integral_central_tail_error (d:=d) (by omega) j hconv ha hu (zero_le_one.trans hb) p hit hcent htail
  have hsphere : (∫ θ : AngularSphere d,angularError u θ ∂angularLaw d)≤G*u := hAng d hd u hu.le hus
  have hβ := physical_half_scale_tail hd ho ha j hj hε hc
  change b*((∫ v in shapeTail d a (32*(N^2/(j:ℝ))),betaRealKernel d j (a/2) v ∂ν)/P)≤Real.exp (-N^2) at hβ
  rw [←hscale] at hβ
  change b*(tail/P)≤Real.exp (-N^2) at hβ
  have hτβ : b*tail≤Real.exp (-N^2)*P := (div_le_iff₀ hP).mp (by simpa only [mul_div_assoc] using hβ)
  have htail₀ : 0≤tail := integral_nonneg (fun _ => beta_real_kernel_nonneg j (half_pos ha) _)
  have htwice : (b+1)*tail≤2*(Real.exp (-N^2)*P) := by
    have hb₁ := mul_le_mul_of_nonneg_right hb htail₀
    linarith only [hb₁,hτβ]
  refine bound.trans ?_
  change ‖ρ‖*(P*(∫ θ : AngularSphere d,angularError u θ ∂angularLaw d)+(b+1)*tail)≤_
  exact (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hsphere hP.le) htwice) (norm_nonneg ρ)).trans_eq (by dsimp only [u];ring)

theorem physical_first_winding_beta {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ} (hη : η∈parameterSet F) :
    ∃ σ>0,∃ κ>0,∃ A>0,∀ᶠ d : ℕ in atTop, Odd (d+1) → ∃ T : complexPlane (d+1)→ℂ,
      AnalyticOnNhd ℂ T (shapeBall (d+1) σ) ∧
      (∀ v∈windingRegion d σ,windingField F η (complexify v:Fin (d+1)→ℂ) (T (complexify v))=0) ∧
      ∀ j : ℕ,1≤j → let n := d+1
        let N : ℝ := n
        let δ := N/Real.sqrt j
        let h := modelH F η n
        let ρ := residueConstant F η n
        let p := windingDensity F η j (windingCenter n) T
        let m := windingDensity F η j (-windingCenter n) (fun w => T (-w))
        let U := windingRegion d σ
        let ν := independentMeasure d
        (IntegrableOn p U ν ∧ IntegrableOn m U ν ∧ (∫ v in U,m v ∂ν)=∫ v in U,p v ∂ν) ∧
        (δ≤κ → ‖(∫ v in U,p v ∂ν)-ρ*physicalBetaPeriod d j h‖≤
          ‖ρ‖*(physicalBetaPeriod d j (h.re:ℂ)).re*(A*δ+2*Real.exp (-N^2))) := by
  obtain ⟨σ,hσ,κ,hκ,A,hA,D,hD,h⟩ := physical_first_winding_beta_cutoff hF hη
  refine ⟨σ,hσ,κ,hκ,A,hA,?_⟩
  filter_upwards [h σ ⟨hσ,le_rfl⟩] with d hd
  intro ho
  obtain ⟨T,hT,hr,hβ⟩ := hd ho
  exact ⟨T,hT,fun v hv => (hr v hv).1,hβ⟩

end
end LinIsing.UISDC.Negative
