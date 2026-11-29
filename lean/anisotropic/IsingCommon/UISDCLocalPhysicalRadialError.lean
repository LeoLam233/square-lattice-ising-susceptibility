import IsingCommon.UISDCLocalPerturbationProfile

/-! The true winding integral has the paper's pointwise radial error.
For x≤32 n²/j its whole exponential profile costs at most a constant
times n/√j (1+W). The remaining shapes have the doubled-scale
positive beta majorant. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric MeasureTheory
open IsingBulk.AnisoF002.NegativeHT.Angular
open scoped Topology BigOperators

def radiusX {s : ℕ} (F : Family s) (η : Fin s→ℂ) (n : ℕ) (r : ℝ) := betaRadialScale n (modelH F η n).re*r^2

theorem real_den_by_radius {s d : ℕ} (F : Family s) (η : Fin s→ℂ) (r : ℝ) (hr : 0≤r) (θ : AngularSphere d) :
    positiveDen F η (r • θ.val)=tau (d+1)*(1+radiusX F η (d+1) r) := by
  have q : ‖r • θ.val‖=r := by simp [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
  unfold positiveDen radiusX betaRadialScale
  rw [q]
  have hτ : 0<tau (d+1) := IsingBulk.Anisotropic.NegativeDominance.tau_pos (d+1) (Nat.succ_pos _)
  field_simp [hτ.ne']

theorem beta_kernel_positive_den {s d : ℕ} (F : Family s) (η : Fin s→ℂ) (j : ℕ) (v : constrainedPlane d) :
    betaRealKernel d j (modelH F η (d+1)).re v=planeVandermonde v/(positiveDen F η v)^(j+1) := by
  unfold betaRealKernel positiveDen
  congr 3
  ring

def windingDifference {s d : ℕ} (F : Family s) (η : Fin s→ℂ) (j : ℕ) (T : complexPlane (d+1)→ℂ) (v : constrainedPlane d) :=
  windingDensity F η j (windingCenter (d+1)) T v-residueConstant F η (d+1)*physicalBetaKernel d j (modelH F η (d+1)) v

theorem physical_radial_error {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ} (hη : η∈parameterSet F) :
    ∃ σ>0,∃ C>0,∃ K>0,∃ A>0,∃ H>0,∀ᶠ d : ℕ in atTop,Odd (d+1) → ∃ T : complexPlane (d+1)→ℂ,
      AnalyticOnNhd ℂ T (shapeBall (d+1) σ) ∧
      (∀ v : constrainedPlane d,‖v‖^2<σ →
        let w := complexify v
        let t := T w
        windingField F η (w:Fin (d+1)→ℂ) t=0 ∧ 0<t.re ∧
        ‖t-saddlePosition F η (w:Fin (d+1)→ℂ)‖≤C/((d+1:ℕ):ℝ)*shapeRemainder (w:Fin (d+1)→ℂ)) ∧
      ∀ r : ℝ,0≤r → r^2<σ → ∀ θ : AngularSphere d,∀ j : ℕ,1≤j →
        let n := d+1
        let N : ℝ := n
        let J : ℝ := j
        let x := radiusX F η n r
        let δ := N/Real.sqrt J
        let w := r • θ.val
        let ρ := residueConstant F η n
        let a := (modelH F η n).re
        let β := betaRealKernel d j a w
        let R := windingDifference F η j T w
        ‖R‖≤‖ρ‖*β*(Real.exp (K*N*r^2+A*J/N^2*radialNumerator x (Fourth.W θ)/(1+x))-1) ∧
        (δ≤1 → x≤32*δ^2 → ‖R‖≤‖ρ‖*β*(Real.exp (H*δ*(1+Fourth.W θ))-1)) ∧
        ‖windingDensity F η j (windingCenter n) T w‖≤‖ρ‖*planeVandermonde w*Real.exp (K*N*σ)/(tau n*(1+x/2))^(j+1) := by
  obtain ⟨σ,hσ,C,hC,K,hK,h⟩ := real_density_error hF hη
  let B := 2*Real.pi^2+1
  have hB : 1≤B := by dsimp only [B];linarith only [sq_nonneg Real.pi]
  have hB₀ : 0<B := lt_of_lt_of_le zero_lt_one hB
  let A := 2*C*B^4
  have hA : 0<A := by dsimp [A];positivity
  let H := 32*K*B+1240*A
  have hH : 0<H := by dsimp [H];positivity
  refine ⟨σ,hσ,C,hC,K,hK,A,hA,H,hH,?_⟩
  have hs : Tendsto (fun d : ℕ => d+1) atTop atTop := tendsto_add_atTop_nat 1
  filter_upwards [h,hs.eventually (physical_radial_size hF),hs.eventually (hessian_real_bounds hF)] with d h hsize hcurv
  intro ho
  obtain ⟨T,hT,hh⟩ := h ho
  refine ⟨T,hT,?_,?_⟩
  · intro v hv
    obtain ⟨hZ,_,hsharp,_,_,_,_,ht,_,_⟩ := hh v hv
    exact ⟨hZ,ht,hsharp⟩
  intro r hr hσr θ j hj
  let n := d+1
  let N : ℝ := n
  let J : ℝ := j
  let x := radiusX F η n r
  let δ := N/Real.sqrt J
  let w := r • θ.val
  let wc := complexify w
  let t := T wc
  let t₀ := saddlePosition F η (wc:Fin n→ℂ)
  let D := positiveDen F η w
  let ρ := residueConstant F η n
  let a := (modelH F η n).re
  let β := betaRealKernel d j a w
  let E := residueLog F η t (wc:Fin n→ℂ)
  let W := Fourth.W θ
  have hτ : 0<tau n := IsingBulk.Anisotropic.NegativeDominance.tau_pos n (Nat.succ_pos _)
  have hn : 0<N := by dsimp [N,n];positivity
  have hjr : 1≤J := by dsimp only [J];exact_mod_cast hj
  have hj0 : 0<J := zero_lt_one.trans_le hjr
  have hw : ‖w‖=r := by simp [w,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
  have hwr : ‖w‖^2<σ := by rwa [hw]
  have ha : 0<a := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (hcurv η hη).1
  have hx : 0≤x := mul_nonneg (beta_scale_pos (Nat.succ_pos _) ha).le (sq_nonneg r)
  have hhx : r^2≤B*x/N := by
    have hsize' := (hsize η hη (r^2) (sq_nonneg r)).2
    apply hsize'.trans
    apply div_le_div_of_nonneg_right _ hn.le
    exact mul_le_mul_of_nonneg_right (by dsimp only [B];linarith) hx
  have hQ := (le_div_iff₀ hn).mp hhx
  obtain ⟨_,_,hR,hD,_,_,hRe,_,hE,hjR⟩ := hh w hwr
  have hp := shape_polar_profile r hr θ
  have hrr : ‖t-t₀‖≤C*(r^3*Real.sqrt (W/N)+r^4*(W+1))/N^2 := by
    apply (hR.trans (mul_le_mul_of_nonneg_left hp (div_nonneg hC.le hn.le))).trans_eq
    ring
  have hD' : D=tau n*(1+x) := real_den_by_radius F η r hr θ
  have hDlower : 2*(1+x)/N^2≤D := by
    rw [hD']
    have hh := mul_le_mul_of_nonneg_right (IsingBulk.Anisotropic.NegativeDominance.tau_bounds n (Nat.succ_pos _)).1 (show 0≤1+x by positivity)
    change 2/N^2*(1+x)≤tau n*(1+x) at hh
    exact (show 2*(1+x)/N^2=2/N^2*(1+x) by ring).le.trans hh
  have hcost := positive_radial_error_cost hn hjr hx hB hr (Fourth.W_nonneg θ) hC.le hhx hDlower hrr
  obtain ⟨heq,hbound⟩ := hjR j
  have hβ : β=planeVandermonde w/D^(j+1) := beta_kernel_positive_den F η j w
  have hn₀ : 0≤β := by rw [hβ];exact div_nonneg (planeVandermonde_nonneg w) (pow_nonneg hD.le _)
  let P := K*N*r^2+A*J/N^2*radialNumerator x W/(1+x)
  have hpoint : ‖windingDifference F η j T w‖≤‖ρ‖*β*(Real.exp P-1) := by
    apply hbound.trans
    rw [hw]
    change ‖ρ‖*planeVandermonde w*((Real.exp (K*N*r^2+2*((j+1:ℕ):ℝ)*‖t-t₀‖/D)-1)/D^(j+1))≤_
    rw [hβ]
    have hj₁ : ((j+1:ℕ):ℝ)=J+1 := by dsimp only [J];push_cast;rfl
    rw [hj₁]
    have hab := sub_le_sub_right (Real.exp_le_exp.mpr (add_le_add (le_refl (K*N*r^2)) hcost)) 1
    calc _≤‖ρ‖*planeVandermonde w*((Real.exp P-1)/D^(j+1)) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hab (pow_nonneg hD.le _)) (mul_nonneg (norm_nonneg _) (planeVandermonde_nonneg _))
         _=_ := by ring
  refine ⟨hpoint,?_,?_⟩
  · intro hδ hc
    have hd : 0<δ := div_pos hn (Real.sqrt_pos.mpr hj0)
    have hscale : δ^2=N^2/J := by dsimp only [δ];rw [div_pow,Real.sq_sqrt hj0.le]
    have hcen := central_root_exponent hn hj0 hx (Fourth.W_nonneg θ) hd hδ hc hscale hK.le hB₀.le hA.le (show N*r^2≤B*x by simpa only [mul_comm N (r^2)] using hQ)
    exact hpoint.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right (Real.exp_le_exp.mpr hcen) 1) (mul_nonneg (norm_nonneg _) hn₀))
  · have hbase : tau n*(1+x/2)≤‖t‖ := by
      have h' : tau n+a*r^2/(4*N)≤t.re := by simpa only [hw] using hRe
      have eqv : tau n*(1+x/2)=tau n+a*r^2/(4*N) := by
        dsimp only [x,radiusX,betaRadialScale,a,N]
        field_simp [hτ.ne',show (n:ℝ)≠0 from hn.ne']
        ring
      exact eqv ▸ h'.trans (Complex.re_le_norm t)
    have hpos : 0<tau n*(1+x/2) := by positivity
    rw [heq,norm_div,norm_pow,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (planeVandermonde_nonneg w),Complex.norm_exp]
    have hpow := pow_le_pow_left₀ hpos.le hbase (j+1)
    have hx' : E.re≤K*N*σ := (Complex.re_le_norm _).trans ((hE.trans_eq (by rw [hw])).trans (mul_le_mul_of_nonneg_left hσr.le (by positivity)))
    exact div_le_div₀ (mul_nonneg (mul_nonneg (norm_nonneg _) (planeVandermonde_nonneg _)) (Real.exp_nonneg _)) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx') (mul_nonneg (norm_nonneg _) (planeVandermonde_nonneg w))) (pow_pos hpos _) hpow

end
end LinIsing.UISDC.Negative
