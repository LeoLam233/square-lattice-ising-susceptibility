import IsingCommon.UISDCLocalPhysicalTransport
import IsingCommon.UISDCBranches
import IsingCommon.UISDCEdgeFrontier
import IsingCommon.ISOArithmetic

/-! UISDC 985–993, 1109–1119 and 2665–2678. Recover the compatible
physical square root on a regular high-temperature edge. The same chosen
logarithm appears in the odd angular particle and the physical prefactor. -/
namespace LinIsing.UISDC.Negative.Transport
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators

def highAngularFactor (sheet : ℤ) (K : Coupling) :=
  globalPrefix .high K/(S K*chartRoot sheet (Frontier.ratioB K))

theorem physical_coordinate_analytics (K : Coupling) :
    AnalyticAt ℂ S K ∧ AnalyticAt ℂ T K ∧ AnalyticAt ℂ A K := by
  have hx : AnalyticAt ℂ z K := (analyticAt_const (v:=(2:ℂ))).mul analyticAt_fst
  have hy : AnalyticAt ℂ w K := (analyticAt_const (v:=(2:ℂ))).mul analyticAt_snd
  exact ⟨Complex.analyticAt_sinh.comp_of_eq hx rfl,Complex.analyticAt_sinh.comp_of_eq hy rfl,
    (Complex.analyticAt_cosh.comp_of_eq hx rfl).mul (Complex.analyticAt_cosh.comp_of_eq hy rfl)⟩

theorem high_radicand_regular {K : Coupling} (hK : K∈frontier domainH) (hp : p K^2≠1) :
    1-p K^2∈Complex.slitPlane := by
  have hcont : Continuous p := continuous_iff_continuousAt.mpr (fun x=>(Branches.product_analytic x).continuousAt)
  have hclosed : IsClosed {x : Coupling | ‖p x‖≤1} := isClosed_le hcont.norm continuous_const
  have hnorm : ‖p K‖≤1 := closure_minimal (fun x hx=>(physical_moduli.1 x hx).le) hclosed (frontier_subset_closure hK)
  have hsq : (p K^2).re≤1 := (Complex.re_le_norm _).trans (by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) hnorm)
  rw [Complex.mem_slitPlane_iff]
  by_cases hI : (1-p K^2).im=0
  · left
    have hdiff : 0≤(1-p K^2).re := by simpa only [Complex.sub_re,Complex.one_re,sub_nonneg] using hsq
    apply lt_of_le_of_ne hdiff
    intro hzero
    have hvan : 1-p K^2=0 := Complex.ext (by simpa only [Complex.zero_re] using hzero.symm) (by simpa only [Complex.zero_im] using hI)
    exact hp (sub_eq_zero.mp hvan).symm
  · exact Or.inr hI

theorem physical_high_unit {K : Coupling} (hK : K∈frontier domainH) (hS : S K≠0)
    (hp : p K^2≠1) (hB : Frontier.ratioB K∈Complex.slitPlane) (sheet : ℤ) :
    AnalyticAt ℂ (highAngularFactor sheet) K ∧ highAngularFactor sheet K≠0 ∧
      (S K*chartRoot sheet (Frontier.ratioB K))^2=p K := by
  obtain ⟨hs,ht,_⟩ := physical_coordinate_analytics K
  have hpre : AnalyticAt ℂ (globalPrefix .high) K :=
    (analyticAt_const.sub ((Branches.product_analytic K).pow 2)).cpow (analyticAt_const (v:=(1/4:ℂ))) (high_radicand_regular hK hp)
  have hp₀ : globalPrefix .high K≠0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero (high_radicand_regular hK hp)))
  have hb : AnalyticAt ℂ Frontier.ratioB K := ht.div hs hS
  have hl : AnalyticAt ℂ (fun x=>chosenLog sheet (Frontier.ratioB x)) K := (hb.clog hB).add analyticAt_const
  have hu : AnalyticAt ℂ (fun x=>chartRoot sheet (Frontier.ratioB x)) K := hl.div_const.cexp
  have hne := mul_ne_zero hS (chartRoot_ne sheet (Frontier.ratioB K))
  refine ⟨hpre.div (hs.mul hu) hne,div_ne_zero hp₀ hne,?_⟩
  rw [mul_pow,chartRoot_sq sheet (Complex.slitPlane_ne_zero hB)]
  unfold Frontier.ratioB p
  field_simp

theorem logarithm_in_angular_coefficient (n : ℕ) (sheet : ℤ) (b : ℂ) (W : ℝ→ℂ) :
    Angular.coefficient n false (chosenLog sheet b) W=
      chartRoot sheet b^(n^2)*Angular.coefficient n false 0 W := by
  cases n with
  | zero => simp [Angular.coefficient]
  | succ d =>
    have hx : Complex.exp (((d+1:ℕ):ℂ)^2*chosenLog sheet b/2)=(chartRoot sheet b)^((d+1)^2) := by
      rw [chartRoot,←Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    simp only [Angular.coefficient]
    rw [hx]
    simp only [mul_zero,zero_div,Complex.exp_zero]
    ring

theorem odd_normalization_powers {S₀ B U : ℂ} (hs : S₀≠0) (hu : U≠0) (hu₂ : U^2=B) (k : ℕ) :
    (S₀^2*B)^k*B^(ISO.pairCount (2*k+1))/S₀^(2*k+1)=
      U^((2*k+1)^2)/(S₀*U) := by
  let n:=2*k+1
  have hpow : 2*(k+ISO.pairCount n)+1=n^2 := by
    have H:=ISO.twice_pairCount_add n
    rw [←pow_two] at H
    dsimp only [n] at H ⊢
    omega
  have leftpow : (S₀^2)^k=S₀^(2*k) := (pow_mul S₀ 2 k).symm
  have hU : U^(n^2)=B^(k+ISO.pairCount n)*U := by rw [←hpow,pow_succ,pow_mul,hu₂]
  change (S₀^2*B)^k*B^(ISO.pairCount n)/S₀^(2*k+1)=U^(n^2)/(S₀*U)
  rw [hU,mul_pow,leftpow,pow_succ S₀,pow_add B]
  field_simp

theorem global_odd_from_angular_site {K : Coupling} (hS : S K≠0) (hT : T K≠0) (k : ℕ) (sheet : ℤ)
    (hsite : S K^(2*k+1)*fullSiteSum K (2*k+1)=
      Frontier.ratioB K^(ISO.pairCount (2*k+1))*Angular.coefficient (2*k+1) false 0 (angularEnergy K)) :
    globalParticle .high k K=highAngularFactor sheet K *
      Angular.coefficient (2*k+1) false (chosenLog sheet (Frontier.ratioB K)) (angularEnergy K) := by
  let b:=Frontier.ratioB K
  let U:=chartRoot sheet b
  let n:=2*k+1
  let W:=Angular.coefficient n false 0 (angularEnergy K)
  have hb : b≠0 := div_ne_zero hT hS
  have hU : U≠0 := chartRoot_ne _ _
  have hp : p K=(S K)^2*b := by unfold p b Frontier.ratioB;field_simp
  have hvol : fullSiteSum K n=b^(ISO.pairCount n)*W/S K^n := by
    apply (eq_div_iff (pow_ne_zero _ hS)).mpr
    exact (mul_comm _ _).trans hsite
  have hscalar:=odd_normalization_powers hS hU (chartRoot_sq sheet hb) k
  rw [logarithm_in_angular_coefficient]
  change globalPrefix .high K*p K^k*fullSiteSum K n=globalPrefix .high K/(S K*U)*(U^(n^2)*W)
  rw [hp,hvol]
  calc _=globalPrefix .high K*((S K^2*b)^k*b^(ISO.pairCount n)/S K^n)*W := by ring
       _=_ := by rw [hscalar];ring

end
end LinIsing.UISDC.Negative.Transport
