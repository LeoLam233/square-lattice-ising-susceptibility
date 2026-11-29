import IsingCommon.UISDCLocalRadialErrorAlgebra
import IsingCommon.UISDCLocalFourthRadialLaw

/-! The pole-error profile, its central x ≤ 32ε range, and the genuine
Vandermonde-angular expectation supplied by the quartic moment. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric MeasureTheory
open IsingBulk.AnisoF002.NegativeHT.Angular
open scoped Topology BigOperators

theorem positive_radial_error_cost {N J X B r W C R D : ℝ} (hN : 0<N) (hJ : 1≤J) (hX : 0≤X)
    (hB : 1≤B) (hr : 0≤r) (hW : 0≤W) (hC : 0≤C)
    (hq : r^2≤B*X/N) (hD : 2*(1+X)/N^2≤D)
    (he : R≤C*(r^3*Real.sqrt (W/N)+r^4*(W+1))/N^2) :
    2*(J+1)*R/D≤2*C*B^4*J/N^2*radialNumerator X W/(1+X) := by
  let P := r^3*Real.sqrt (W/N)+r^4*(W+1)
  have hP : 0≤P := by dsimp [P];positivity
  have hnum : 0≤radialNumerator X W := by unfold radialNumerator;positivity
  have h' := scaled_radial_profile hN hX hB hr hW hq
  have hp : P≤B^4*radialNumerator X W/N^2 := (le_div_iff₀ (sq_pos_of_pos hN)).mpr (by linarith only [h'])
  have hden : 0<2*(1+X)/N^2 := by positivity
  have hd' : 0<1+X := by positivity
  have hb : J+1≤2*J := by linarith
  have jpos : 0<J := by linarith
  calc 2*(J+1)*R/D≤2*(J+1)*(C*P/N^2)/(2*(1+X)/N^2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left he (by positivity)) hden hD
       _=(J+1)*C*P/(1+X) := by field_simp
       _≤(2*J)*C*(B^4*radialNumerator X W/N^2)/(1+X) := by gcongr
       _=_ := by ring

theorem central_profile {X W δ : ℝ} (hx : 0≤X) (hw : 0≤W) (hd : 0≤δ) (hle : δ≤1) (hc : X≤32*δ^2) :
    radialNumerator X W≤1240*δ^3*(1+W) := by
  have hs : Real.sqrt X≤6*δ := by
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith only [hc,sq_nonneg δ]⟩
  have h₃ := pow_le_pow_left₀ (Real.sqrt_nonneg X) hs 3
  have h₄ := pow_le_pow_left₀ hx hc 2
  have hδ₄ : δ^4≤δ^3 := by simpa only [show 4=3+1 from rfl,pow_succ,←mul_assoc,mul_one] using mul_le_mul_of_nonneg_left hle (show 0≤δ^3 by positivity)
  have hsW : Real.sqrt W≤1+W := by
    have hn := Real.sq_sqrt hw
    nlinarith only [sq_nonneg (Real.sqrt W-1),hn,hw]
  have hcos : (Real.sqrt X)^3≤216*δ^3 := h₃.trans_eq (by ring)
  have hsq : X^2≤1024*δ^3 := h₄.trans ((show (32*δ^2)^2=1024*δ^4 by ring).le.trans (mul_le_mul_of_nonneg_left hδ₄ (by norm_num)))
  have h1 := mul_le_mul hcos hsW (Real.sqrt_nonneg W) (by positivity : 0≤216*δ^3)
  have h2 := mul_le_mul_of_nonneg_right hsq (add_nonneg hw zero_le_one)
  unfold radialNumerator
  linarith only [h1,h2]

theorem central_root_exponent {N J X Q W δ K B A : ℝ} (hN : 0<N) (hJ : 0<J)
    (hx : 0≤X) (hw : 0≤W) (hd : 0<δ) (hle : δ≤1) (hc : X≤32*δ^2)
    (hscale : δ^2=N^2/J) (hK : 0≤K) (hB : 0≤B) (hA : 0≤A) (hQ : N*Q≤B*X) :
    K*N*Q+A*J/N^2*radialNumerator X W/(1+X)≤(32*K*B+1240*A)*δ*(1+W) := by
  have hs := central_profile hx hw hd.le hle hc
  have hδ₂ : δ^2≤δ := by nlinarith only [mul_nonneg hd.le (sub_nonneg.mpr hle)]
  have hcoef : J/N^2=1/δ^2 := by rw [hscale];field_simp
  have hnum : 0≤radialNumerator X W := by unfold radialNumerator;positivity
  have hbound := (div_le_self (mul_nonneg (by positivity : 0≤A*J/N^2) hnum) (by linarith : 1≤1+X)).trans
    (mul_le_mul_of_nonneg_left hs (by positivity : 0≤A*J/N^2))
  have he : A*J/N^2*(1240*δ^3*(1+W))=1240*A*δ*(1+W) := by rw [mul_div_assoc A,hcoef];field_simp
  rw [he] at hbound
  have hrad := hQ.trans ((mul_le_mul_of_nonneg_left hc hB).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ₂ (by norm_num : (0:ℝ)≤32)) hB))
  have hm := mul_le_mul_of_nonneg_left hrad hK
  have hW := mul_nonneg (show 0≤K*B*δ by positivity) hw
  linarith only [hm,hbound,hW]

theorem angular_exp_perturbation :
    ∃ C>0,∀ d : ℕ,2≤d → ∀ a : ℝ,0≤a → a≤1 →
      (∫ θ : AngularSphere d,Real.exp (a*(1+Fourth.W θ))-1 ∂angularLaw d)≤C*a := by
  obtain ⟨C,hC,hm⟩ := (Fourth.manuscript_fourth_moment (δ:=1) zero_lt_one).1
  refine ⟨Real.exp 1*C,mul_pos (Real.exp_pos _) hC,?_⟩
  intro d hd a ha hsmall
  let : IsProbabilityMeasure (angularLaw d) := angularLaw_isProbability (by omega)
  have hw : Continuous (fun θ : AngularSphere d => Fourth.W θ) := by unfold Fourth.W Fourth.P4;fun_prop
  have h₁ : Integrable (fun θ : AngularSphere d => Real.exp (a*(1+Fourth.W θ))-1) (angularLaw d) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  have h₂ : Integrable (fun θ : AngularSphere d => a*Real.exp 1*((1+Fourth.W θ)*Real.exp (1*Fourth.W θ))) (angularLaw d) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  have hpt (θ : AngularSphere d) : Real.exp (a*(1+Fourth.W θ))-1≤a*Real.exp 1*((1+Fourth.W θ)*Real.exp (1*Fourth.W θ)) := by
    let w := Fourth.W θ
    let v := a*(1+w)
    have hw0 : 0≤w := Fourth.W_nonneg θ
    have hv : 0≤v := by dsimp [v];positivity
    have h₀ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-v)) (Real.exp_nonneg v)
    rw [Real.exp_neg,inv_mul_cancel₀ (Real.exp_ne_zero _)] at h₀
    have hstep : Real.exp v-1≤v*Real.exp v := by linarith only [h₀]
    have hsmall' : v≤1+w := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hsmall (by positivity : 0≤1+w)
    have hh := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsmall') hv
    rw [Real.exp_add] at hh
    change Real.exp v-1≤a*Real.exp 1*((1+w)*Real.exp (1*w))
    rw [one_mul]
    exact hstep.trans (hh.trans_eq (by dsimp only [v];ring))
  have hi := integral_mono h₁ h₂ hpt
  rw [integral_const_mul] at hi
  exact hi.trans ((mul_le_mul_of_nonneg_left (hm d hd) (by positivity : 0≤a*Real.exp 1)).trans_eq (by ring))

end
end LinIsing.UISDC.Negative
