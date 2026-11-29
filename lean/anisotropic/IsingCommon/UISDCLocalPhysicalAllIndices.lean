import IsingCommon.UISDCLocalCoefficientStirling
import IsingCommon.UISDCLocalRoughDensity
import IsingCommon.UISDCLocalPhysicalBeta
import IsingCommon.UISDCLocalPhysicalWindingBounds

/-! Cancellation of the factorial in the actual rough density against the
full Gaussian mass. Both quantities here retain all manuscript constants. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Complex Filter
open scoped BigOperators Topology

theorem density_gaussian_log {B : ℂ} (hB : B≠0) {u : ℝ} (hu : 0<u) {n : ℕ} (hn : 0<n) :
    Real.log (roughDensityConstant n B u*fullGaussian n)=Real.log (factorialProduct n)+
      (n:ℝ)^2/2*Real.log ‖B‖-((n-1:ℕ):ℝ)*Real.log (2*Real.pi)-
      ((n*(n-1):ℕ):ℝ)*Real.log 2-(n:ℝ)^2*Real.log u+
      ((n:ℝ)-1)/2*Real.log Real.pi-Real.log n/2 := by
  have hN : 0<(n:ℝ) := by exact_mod_cast hn
  have hP : 0<factorialProduct n := Finset.prod_pos (fun i _=>div_pos (by positivity) (by positivity))
  have hBN := norm_pos_iff.mpr hB
  unfold roughDensityConstant fullGaussian
  simp (disch := positivity) only [Real.log_mul,Real.log_div,Real.log_rpow,Real.log_pow,Real.log_sqrt]
  push_cast
  ring

theorem density_gaussian_upper {B : ℂ} (hB : B≠0) {u : ℝ} (hu : 0<u) :
    ∃ D>0,∀ n : ℕ,2≤n → Real.log (roughDensityConstant n B u*fullGaussian n)≤
      (n:ℝ)^2/2*Real.log n+D*(n:ℝ)^2 := by
  obtain ⟨C,hC,he⟩ := factorial_product_stirling
  let D := 3*C+|Real.log ‖B‖|+|Real.log u|+Real.log Real.pi+1
  have hπ : 0≤Real.log Real.pi := Real.log_nonneg (by linarith only [Real.pi_gt_three])
  have h2π : 0≤Real.log (2*Real.pi) := Real.log_nonneg (by linarith only [Real.pi_gt_three])
  have hl2 : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  have hD : 0<D := by dsimp only [D];positivity
  refine ⟨D,hD,?_⟩
  intro n hn
  let N : ℝ := n
  have hN : 2≤N := by dsimp only [N];exact_mod_cast hn
  have hsq : N≤N^2 := by nlinarith only [hN,sq_nonneg (N-1)]
  have hs : 0≤N^2 := sq_nonneg _
  have hlN : 0≤Real.log N := Real.log_nonneg (by linarith)
  have hCb := mul_le_mul_of_nonneg_left (show N+2≤3*N^2 by linarith only [hsq,hN]) hC.le
  have hPc := (abs_le.mp (he n hn)).2
  have hPc' : Real.log (factorialProduct n)≤N^2/2*Real.log N+3*C*N^2 := by
    change Real.log (factorialProduct n)-N^2/2*Real.log N+(3/4+Real.log 2/2)*N^2≤C*(N+2) at hPc
    nlinarith only [hPc,hCb,mul_nonneg (show (0:ℝ)≤3/4+Real.log 2/2 by linarith only [hl2]) hs]
  rw [density_gaussian_log hB hu (by omega)]
  have h₁ := mul_le_mul_of_nonneg_left (le_abs_self (Real.log ‖B‖)) (div_nonneg hs (by norm_num : (0:ℝ)≤2))
  have h₂ := mul_le_mul_of_nonneg_left (neg_le_abs (Real.log u)) hs
  have h₃ := mul_le_mul_of_nonneg_right (show (N-1)/2≤N^2 by linarith only [hsq,hN]) hπ
  have h₄ : 0≤((n-1:ℕ):ℝ)*Real.log (2*Real.pi) := mul_nonneg (Nat.cast_nonneg _) h2π
  have h₅ : 0≤((n*(n-1):ℕ):ℝ)*Real.log 2 := mul_nonneg (Nat.cast_nonneg _) hl2
  change Real.log (factorialProduct n)+N^2/2*Real.log ‖B‖-_-_-N^2*Real.log u+
    (N-1)/2*Real.log Real.pi-Real.log N/2≤N^2/2*Real.log N+D*N^2
  dsimp only [D]
  nlinarith only [hPc',h₁,h₂,h₃,h₄,h₅,hs,hlN,mul_nonneg hs (abs_nonneg (Real.log ‖B‖))]

def allIndexMajorant (B : ℂ) (u σ k c C : ℝ) (n j : ℕ) : ℝ :=
  (2*(n:ℝ)+3)*(2/c)*(roughDensityConstant n B u*fullGaussian n)/(n:ℝ)*
    Real.exp (C*(n:ℝ)*σ)*((2/((1-k*σ)*Real.pi^2))*(n:ℝ)^2)^(j+1)*
      σ^(alpha n)/Real.Gamma (alpha n+1)

theorem all_index_majorant_log {B : ℂ} (hB : B≠0) {u σ k c C : ℝ} (hu : 0<u)
    (hσ : 0<σ) (hkσ : 0<1-k*σ) (hc : 0<c) (hC : 0<C) :
    ∃ D>0,∀ n : ℕ,2≤n → Odd n → ∀ j : ℕ,
      Real.log (allIndexMajorant B u σ k c C n j)≤
        2*(j:ℝ)*Real.log n-(n:ℝ)^2*Real.log n/2+D*(n:ℝ)^2+D*(j:ℝ)+D := by
  obtain ⟨A,hA,hg⟩ := density_gaussian_upper hB hu
  obtain ⟨G,hG,hΓ⟩ := shape_gamma_stirling
  let L := 2/((1-k*σ)*Real.pi^2)
  have hL : 0<L := by dsimp only [L];positivity
  let D := A+G+C*σ+|Real.log σ|+|Real.log L|+|Real.log (2/c)|+10
  have hD : 0<D := by dsimp only [D];positivity
  refine ⟨D,hD,?_⟩
  intro n hn ho j
  let N : ℝ := n
  let J : ℝ := j
  have hJ : 0≤J := Nat.cast_nonneg _
  have hN : 2≤N := by dsimp only [N];exact_mod_cast hn
  have hN' : 0<N := by linarith
  have hsq : N≤N^2 := by nlinarith only [hN,sq_nonneg (N-1)]
  have ha : 0<alpha n := by change 0<(N^2-1)/2;linarith only [hN,hsq]
  have hPP : 0<roughDensityConstant n B u*fullGaussian n := by
    have hp := gaussian_constant_positive (show 0<n by omega)
    have hb := norm_pos_iff.mpr hB
    unfold roughDensityConstant
    positivity
  have hΓp : 0<Real.Gamma (alpha n+1) := Real.Gamma_pos_of_pos (by linarith)
  have hid : Real.log (allIndexMajorant B u σ k c C n j)=
      Real.log (2*N+3)+Real.log (2/c)+Real.log (roughDensityConstant n B u*fullGaussian n)-Real.log N+
        C*N*σ+(J+1)*(Real.log L+2*Real.log N)+alpha n*Real.log σ-Real.log (Real.Gamma (alpha n+1)) := by
    change Real.log ((2*N+3)*(2/c)*(roughDensityConstant n B u*fullGaussian n)/N*
      Real.exp (C*N*σ)*(L*N^2)^(j+1)*σ^(alpha n)/Real.Gamma (alpha n+1))=_
    rw [Real.log_div (by positivity) hΓp.ne',Real.log_mul (by positivity) (by positivity),Real.log_rpow hσ,
      Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_mul hL.ne' (pow_ne_zero _ hN'.ne'),Real.log_pow,
      Real.log_mul (by positivity) (Real.exp_ne_zero _),Real.log_exp,
      Real.log_div (by positivity) hN'.ne', Real.log_mul (by positivity) hPP.ne',
      Real.log_mul (by positivity) (by positivity)]
    push_cast
    ring
  have hlN : Real.log N≤N := (Real.log_le_sub_one_of_pos hN').trans (sub_le_self _ zero_le_one)
  have hcN : Real.log (2*N+3)≤2*N+3 := (Real.log_le_sub_one_of_pos (by linarith)).trans (sub_le_self _ zero_le_one)
  have hg' := hg n hn
  have hΓ' := (abs_le.mp (hΓ n hn ho)).1
  have hCσ := mul_le_mul_of_nonneg_left hsq (mul_nonneg hC.le hσ.le)
  have hασ := (mul_le_mul_of_nonneg_left (le_abs_self (Real.log σ)) ha.le).trans
    (mul_le_mul_of_nonneg_right (show alpha n≤N^2 by change (N^2-1)/2≤N^2;linarith only [sq_nonneg N]) (abs_nonneg _))
  have hLJ := mul_le_mul_of_nonneg_left (le_abs_self (Real.log L)) (by linarith only [hJ] : 0≤J+1)
  have h2c := le_abs_self (Real.log (2/c))
  have hSigma : 0≤A+G+C*σ+|Real.log σ| := by positivity
  have hSigma' : 0≤|Real.log L|+|Real.log (2/c)| := by positivity
  change Real.log (allIndexMajorant B u σ k c C n j)≤2*J*Real.log N-N^2*Real.log N/2+D*N^2+D*J+D
  rw [hid]
  change Real.log (roughDensityConstant n B u*fullGaussian n)≤N^2/2*Real.log N+A*N^2 at hg'
  change -(G*N^2)≤Real.log (Real.Gamma (alpha n+1))-N^2*Real.log N at hΓ'
  dsimp only [D]
  nlinarith only [hg',hΓ',hCσ,hασ,hLJ,h2c,hcN,hlN,hsq,hN,hJ,
    mul_nonneg hSigma hJ,mul_nonneg hSigma' (sq_nonneg N),mul_nonneg (abs_nonneg (Real.log (2/c))) hJ,hSigma]

end
end LinIsing.UISDC.Negative

/-! The all-index bound on the sum of the absolute values of every
allowed physical winding, including orders where the beta moment diverges. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric MeasureTheory BoundaryJets.Tails
open scoped Topology BigOperators

def windingModuli {s : ℕ} (F : Family s) (η : Fin s→ℂ) (r σ : ℝ) (j d : ℕ) :=
  ∑ k∈(transferLiftIndices d).filter (fun k=>windingMass d k<σ),‖physicalWindingPole F η r σ j d k‖

theorem all_index_physical_bound {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ}
    (hη : η∈parameterSet F) {K : ℝ} (hK : 0<K) :
    ∃ S>0,∀ σ∈Ioc (0:ℝ) S,∃ D>0,∀ r : ℝ,selectedPoleOn F η r σ K →
      ∀ d : ℕ,Odd (d+1) → F.denominator∣d+1 → ∀ j : ℕ,let N : ℝ := d+1
      windingModuli F η r σ j d≤Real.exp (2*(j:ℝ)*Real.log N-N^2*Real.log N/2+
        D*N^2+D*(j:ℝ)+D) := by
  obtain ⟨S₀,hS₀,c,hc,C,hC,hb⟩ := physical_winding_bounds hF hη hK
  let S := min S₀ (1/(2*K))
  refine ⟨S,lt_min hS₀ (by positivity),?_⟩
  intro σ hσ
  have hkσ : 0<1-K*σ := by
    have h := (le_div_iff₀ (by positivity : 0<2*K)).mp (hσ.2.trans (min_le_right _ _))
    nlinarith only [h]
  let B := F.chart 0 η
  let u := Real.sin (phase F)
  have hu : 0<u := admissible_sine_pos hF
  have hB : B≠0 := Complex.slitPlane_ne_zero (admissible_chart_slit hF hη)
  obtain ⟨D,hD,hL⟩ := all_index_majorant_log hB hu hσ.1 hkσ hc hC
  refine ⟨D,hD,?_⟩
  intro r hsel d ho hd j
  let n := d+1
  let N : ℝ := n
  let H := roughWindingScale F η n j σ K c C
  let P := H*(N/Real.pi^2)^(j+1)*(fullGaussian n*σ^(alpha n)/Real.Gamma (alpha n+1))
  let V := (transferLiftIndices d).filter (fun k=>windingMass d k<σ)
  have hnmin : F.denominator≤n := Nat.le_of_dvd (Nat.succ_pos d) hd
  have hn : 2≤n := by have := hF.1;omega
  have hN : 0<N := by dsimp only [N,n];exact_mod_cast Nat.succ_pos d
  have ha : 0<alpha n := by
    have hh : (2:ℝ)≤n := by exact_mod_cast hn
    change 0<((n:ℝ)^2-1)/2
    nlinarith only [hh,sq_nonneg ((n:ℝ)-2)]
  have hΓ := Real.Gamma_pos_of_pos (by linarith only [ha] : 0<alpha n+1)
  have hG := gaussian_constant_positive (Nat.succ_pos d)
  have hσp := hσ.1
  have hBN := norm_pos_iff.mpr hB
  have hH₀ : 0<roughDensityConstant n B u := by unfold roughDensityConstant;positivity
  have hP : 0<P := by
    dsimp only [P,H,roughWindingScale]
    change 0<(2/c*roughDensityConstant n B u/(n:ℝ)*Real.exp (C*(n:ℝ)*σ)*(2*(n:ℝ)/(1-K*σ))^(j+1))*
      (N/Real.pi^2)^(j+1)*(fullGaussian n*σ^(alpha n)/Real.Gamma (alpha n+1))
    positivity
  have hcV : (V.card:ℝ)≤2*N+3 := by
    have hsub := Finset.card_le_card (Finset.filter_subset (fun k=>windingMass d k<σ) (transferLiftIndices d))
    have hcard : (transferLiftIndices d).card=2*d+5 := by rw [transferLiftIndices,Int.card_Icc];omega
    rw [hcard] at hsub
    have he : ((2*d+5:ℕ):ℝ)=2*N+3 := by dsimp only [N,n];push_cast;ring
    exact (Nat.cast_le.mpr hsub).trans_eq he
  have hcst : (2*N+3)*P=allIndexMajorant B u σ K c C n j := by
    dsimp only [P,H,roughWindingScale,allIndexMajorant,B,u,N]
    simp only [div_eq_mul_inv,mul_inv_rev,mul_pow,inv_pow]
    ring
  have hmaj : 0<allIndexMajorant B u σ K c C n j := hcst ▸ mul_pos (by linarith only [hN]) hP
  have hupp (k : ℤ) : ‖physicalWindingPole F η r σ j d k‖≤P :=
    (hb σ ⟨hσ.1,hσ.2.trans (min_le_left _ _)⟩ r hsel d ho hd j k).2
  change (∑ k∈V,‖physicalWindingPole F η r σ j d k‖)≤_
  calc
    _≤∑ _k∈V,P := Finset.sum_le_sum (fun k _=>hupp k)
    _=V.card*P := by simp only [Finset.sum_const,nsmul_eq_mul]
    _≤(2*N+3)*P := mul_le_mul_of_nonneg_right hcV hP.le
    _=allIndexMajorant B u σ K c C n j := hcst
    _≤_ := by
      rw [←Real.exp_log hmaj]
      exact Real.exp_le_exp.mpr (by simpa only [N,n,Nat.cast_add,Nat.cast_one] using hL n hn ho j)

end
end LinIsing.UISDC.Negative
