import IsingCommon.UISDCLocalPhysicalSheet

/-! Raw and Vandermonde-divided full negative-edge density, retaining
all signed one-body and two-body factors even at coincident coordinates. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex IsingBulk.AnisoF002.Isotropic
open scoped BigOperators Topology

def particleNormalization (n : ℕ) (logB : ℂ) : ℂ :=
  exp ((n:ℂ)^2*logB/2)/((n.factorial:ℂ)*(2*(Real.pi:ℂ))^(n-1))

def edgeGamma {n : ℕ} (φ : ℝ) (B : ℂ→ℂ) (t : ℂ) (δ : Fin n→ℂ) : ℂ :=
  ∑ i,edgeDispersion φ B t (δ i)

def sineHalfDiv : ℂ→ℂ := dslope (fun z : ℂ => sin (z/2)) 0

theorem sineHalfDiv_zero : sineHalfDiv 0=1/2 := by
  rw [sineHalfDiv,dslope_same]
  exact (((hasDerivAt_id (0:ℂ)).div_const (2:ℂ)).csin.deriv).trans (by simp)

theorem sineHalfDiv_mul (z : ℂ) : z*sineHalfDiv z=sin (z/2) := by
  simpa only [sineHalfDiv,sub_zero,smul_eq_mul,zero_div,Complex.sin_zero] using sub_smul_dslope (fun w : ℂ => sin (w/2)) 0 z

theorem sineHalfDiv_analytic : AnalyticOnNhd ℂ sineHalfDiv univ := by
  have h : DifferentiableOn ℂ (fun w : ℂ => sin (w/2)) (univ : Set ℂ) := fun w _ => by fun_prop
  exact (differentiableOn_dslope (univ_mem (α:=ℂ))).mpr h |>.analyticOnNhd isOpen_univ

def edgeWeight {n : ℕ} (φ : ℝ) (B : ℂ→ℂ) (logB t : ℂ) (δ : Fin n→ℂ) : ℂ :=
  let g := fun i => edgeDispersion φ B t (δ i)
  particleNormalization n logB*(∏ i,(sinh (g i))⁻¹)*
    ∏ e∈indexPairs n,sin ((δ e.1-δ e.2)/2)^2/(sinh ((g e.1+g e.2)/2))^2

def edgeDividedWeight {n : ℕ} (φ : ℝ) (B : ℂ→ℂ) (logB t : ℂ) (δ : Fin n→ℂ) : ℂ :=
  let g := fun i => edgeDispersion φ B t (δ i)
  particleNormalization n logB*(∏ i,(sinh (g i))⁻¹)*
    ∏ e∈indexPairs n,(sineHalfDiv (δ e.1-δ e.2))^2/(sinh ((g e.1+g e.2)/2))^2

def edgeVandermonde {n : ℕ} (δ : Fin n→ℂ) : ℂ :=
  ∏ e∈indexPairs n,(δ e.1-δ e.2)^2

theorem raw_weight_factor {n : ℕ} (φ : ℝ) (B : ℂ→ℂ) (l t : ℂ) (δ : Fin n→ℂ) :
    edgeWeight φ B l t δ=edgeVandermonde δ*edgeDividedWeight φ B l t δ := by
  unfold edgeWeight edgeVandermonde edgeDividedWeight
  simp_rw [←sineHalfDiv_mul (δ _-δ _),mul_pow,mul_div_assoc,Finset.prod_mul_distrib]
  ring

theorem physical_vandermonde {d : ℕ} (v : IsingBulk.AnisoF002.NegativeHT.Angular.constrainedPlane d) (q : ℂ) :
    edgeVandermonde (fun i => q+(((v:IsingBulk.AnisoF002.NegativeHT.Angular.Ambient d) i:ℝ):ℂ))=
      (IsingBulk.AnisoF002.NegativeHT.Angular.planeVandermonde v:ℂ) := by
  unfold edgeVandermonde IsingBulk.AnisoF002.NegativeHT.Angular.planeVandermonde IsingBulk.AnisoF002.RegularTail.vandermondeSquared
  push_cast
  simp

theorem sinh_nonzero_right {u : ℂ} (hu : 0<u.re) : sinh u≠0 := by
  intro h
  have he : exp u=exp (-u) := sub_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right (by norm_num))
  have ht := congrArg norm he
  rw [norm_exp,norm_exp,neg_re] at ht
  linarith only [Real.exp_injective ht,hu]

theorem original_pair_order {n : ℕ} (P : Fin n→Fin n→ℂ) :
    (∏ i,∏ j∈Finset.univ.filter (i<·),P i j)=∏ e∈indexPairs n,P e.1 e.2 := by
  simp only [indexPairs,Finset.prod_filter,Finset.prod_product]

/-- The actual reduced particle integrand, for every real constrained angle
on the entire inward side on which the chart has negative imaginary part. -/
theorem complete_integrand_eq_weight (m : ℕ) (φ : ℝ) (B : ℂ→ℂ) (l : ℂ) {t : ℂ}
    (hin : 0<(B t*t).im) (hB : (B t).im<0) (x : Fin m→ℝ) :
    let q := Angular.constrainedAngles 0 x
    let δ := fun i : Fin (m+1) => ((q i-Real.pi:ℝ):ℂ)
    particleNormalization (m+1) l*Angular.coefficientIntegrand m false
      (fun r => ((Real.cos φ:ℂ)+B t*t)+B t*(Angular.kernelSign true-(Real.cos r:ℂ))) x=
    ((1+exp (-edgeGamma φ B t δ))/(1-exp (-edgeGamma φ B t δ)))*edgeWeight φ B l t δ := by
  let q := Angular.constrainedAngles 0 x
  let δ := fun i : Fin (m+1) => ((q i-Real.pi:ℝ):ℂ)
  let g := fun i => edgeDispersion φ B t (δ i)
  let e := fun r : ℝ => ((Real.cos φ:ℂ)+B t*t)+B t*(Angular.kernelSign true-(Real.cos r:ℂ))
  have hu (i) : Angular.root (e (q i))=exp (-(g i)) := by
    have h := (all_inward_angular_roots φ B hin hB (q i-Real.pi)).1
    rw [show Real.pi+(q i-Real.pi)=q i by ring] at h
    exact h.symm
  have hreal (i) : 0<(g i).re := (all_inward_angular_roots φ B hin hB _).2
  have hone (i) : Angular.oneBody (Angular.root (e (q i)))=(sinh (g i))⁻¹ := by
    rw [hu,Angular.oneBody_eq_sinh _ (sinh_nonzero_right (hreal i)),one_div]
  have hpair (i j) : Angular.pair (q i) (q j) (Angular.root (e (q i))) (Angular.root (e (q j)))=
      sin ((δ i-δ j)/2)^2/(sinh ((g i+g j)/2))^2 := by
    have hpos : 0<((g i+g j)/2).re := by rw [Complex.div_ofNat_re,add_re];exact div_pos (add_pos (hreal i) (hreal j)) (by norm_num)
    rw [hu,hu,Angular.pair_eq_sinh _ _ _ _ (sinh_nonzero_right hpos)]
    congr 2
    rw [ofReal_sin]
    congr 1
    dsimp [δ];push_cast;ring
  have hZ : (∏ i,Angular.root (e (q i)))=exp (-edgeGamma φ B t δ) := by
    simp_rw [hu]
    rw [←Complex.exp_sum,Finset.sum_neg_distrib];rfl
  change particleNormalization (m+1) l*(((1+1*(∏ i,Angular.root (e (q i))))/(1-1*(∏ i,Angular.root (e (q i)))))*
    (∏ i,Angular.oneBody (Angular.root (e (q i))))*(∏ i,∏ j∈Finset.univ.filter (i<·),Angular.pair (q i) (q j) (Angular.root (e (q i))) (Angular.root (e (q j)))))=_
  simp_rw [hZ,one_mul,hone,hpair,original_pair_order]
  unfold edgeWeight
  ring

end
end LinIsing.UISDC.Negative
