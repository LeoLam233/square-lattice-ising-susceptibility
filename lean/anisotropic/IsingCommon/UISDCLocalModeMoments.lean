import IsingCommon.UISDCLocalDensityControls
import IsingCommon.UISDCLocalSharpPole

/-! True zero-sum phase deviations and their refined square sum on the
first winding. The temperature shift, winding angle and quartic angular
moment retain the three different scales in manuscript 2393–2399. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators

def modeError {s n : ℕ} (F : Family s) (η : Fin s→ℂ) (t : ℂ) (v : Fin n→ℂ) (i : Fin n) : ℂ :=
  physicalScalar F η (t,windingCenter n+v i)-(phase F:ℂ)*I

theorem summed_mode_error {s n : ℕ} (F : Family s) (η : Fin s→ℂ) (v : Fin n→ℂ) (t : ℂ)
    (hn : 0<n) (hr : windingField F η v t=0) : (∑ i,modeError F η t v i)=0 := by
  have h := (windingField_zero_iff F η v t hn).mp hr
  change (∑ i,(physicalScalar F η (t,windingCenter n+v i)-(phase F:ℂ)*I))=0
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact sub_eq_zero.mpr h

theorem sum_mode_squares {n : ℕ} (v e : Fin n→ℂ) (u d : ℂ) {K : ℝ}
    (h : ∀ i,‖e i‖≤K*(‖u‖+‖d‖*‖v i‖+‖v i‖^2)) :
    (∑ i,‖e i‖^2)≤3*K^2*((n:ℝ)*‖u‖^2+‖d‖^2*displacementSquare n v+∑ i,‖v i‖^4) := by
  have hsum (i : Fin n) : ‖e i‖^2≤3*K^2*(‖u‖^2+‖d‖^2*‖v i‖^2+‖v i‖^4) := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (h i) 2
    have hp : (‖u‖+‖d‖*‖v i‖+‖v i‖^2)^2 ≤ 3*(‖u‖^2+‖d‖^2*‖v i‖^2+‖v i‖^4) := by
      nlinarith only [sq_nonneg (‖u‖-‖d‖*‖v i‖),sq_nonneg (‖u‖-‖v i‖^2),sq_nonneg (‖d‖*‖v i‖-‖v i‖^2)]
    rw [mul_pow] at hsq
    exact hsq.trans ((mul_le_mul_of_nonneg_left hp (sq_nonneg K)).trans_eq (by ring))
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hsum i)).trans_eq
  simp only [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,displacementSquare]

theorem scaled_mode_squares {n : ℕ} (hn : 0<n) {K L Q U V E : ℝ}
    (hQ : 0≤Q) (hU : 0≤U) (hV : 0≤V)
    (hu : U≤L*Q/(n:ℝ))
    (hE : E≤3*K^2*((n:ℝ)*U^2+(Real.pi/(n:ℝ))^2*Q+V)) :
    E≤3*K^2*(L^2+Real.pi^2+1)*(Q^2/(n:ℝ)+Q/(n:ℝ)^2+V) := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hup := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hU hu 2) hn'.le
  have hid : (n:ℝ)*(L*Q/(n:ℝ))^2=L^2*(Q^2/(n:ℝ)) := by field_simp
  rw [hid] at hup
  have hid' : (Real.pi/(n:ℝ))^2*Q=Real.pi^2*(Q/(n:ℝ)^2) := by ring
  rw [hid'] at hE
  apply hE.trans
  rw [mul_assoc (3*K^2) (L^2+Real.pi^2+1)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h₁ : 0≤Q^2/(n:ℝ) := by positivity
  have h₂ : 0≤Q/(n:ℝ)^2 := by positivity
  linarith only [hup,show 0≤L^2*(Q/(n:ℝ)^2) by positivity,show 0≤L^2*V by positivity,
    show 0≤Real.pi^2*(Q^2/(n:ℝ)) by positivity,show 0≤Real.pi^2*V by positivity,h₁,h₂]

theorem small_shape_control {n : ℕ} (hn : 0<n) (v : Fin n→ℂ) (hQ : displacementSquare n v≤1) :
    (displacementSquare n v)^2/(n:ℝ)+displacementSquare n v/(n:ℝ)^2+(∑ i,‖v i‖^4)≤3*displacementSquare n v := by
  let Q := displacementSquare n v
  have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
  have hzero : 0≤Q := displacementSquare_nonneg n v
  have qsmall : Q≤1 := hQ
  have h₂ := (div_le_self (sq_nonneg Q) hn').trans (show Q^2≤Q by nlinarith only [mul_nonneg hzero (sub_nonneg.mpr qsmall)])
  have h₁ := div_le_self hzero (show 1≤(n:ℝ)^2 by nlinarith only [hn',sq_nonneg ((n:ℝ)-1)])
  have h₄ : (∑ i,‖v i‖^4)≤Q := by
    apply Finset.sum_le_sum
    intro i _
    have h : ‖v i‖^2≤Q := Finset.single_le_sum (fun j (_:j∈Finset.univ) => sq_nonneg ‖v j‖) (Finset.mem_univ i)
    have h' := mul_le_mul_of_nonneg_left (h.trans qsmall) (sq_nonneg ‖v i‖)
    simpa only [show 4=2+2 from rfl,pow_add,mul_one] using h'
  change Q^2/(n:ℝ)+Q/(n:ℝ)^2+(∑ i,‖v i‖^4)≤3*Q
  linarith

/-- A single small shape ball makes all evaluations legitimate in any
prescribed common polydisc, for every root with the proved O(Q/n) shift. -/
theorem pole_chart_neighborhood {R L : ℝ} (hR : 0<R) (hL : 0<L) :
    ∃ σ>0, σ≤1 ∧ ∀ᶠ n : ℕ in atTop,∀ v : Fin n→ℂ,∀ t : ℂ,
      displacementSquare n v<σ → ‖t-(tau n:ℂ)‖≤L*displacementSquare n v/(n:ℝ) →
      ((tau n:ℂ),windingCenter n)∈ball ((0:ℂ),(0:ℂ)) R ∧
      (t,windingCenter n)∈ball ((0:ℂ),(0:ℂ)) R ∧
      (∀ i,(t,windingCenter n+v i)∈ball ((0:ℂ),(0:ℂ)) R) ∧ ‖t-(tau n:ℂ)‖≤1 := by
  let σ := min 1 (min ((R/4)^2) (min (R/(4*L)) (1/L)))
  refine ⟨σ,lt_min zero_lt_one (lt_min (by positivity) (lt_min (by positivity) (by positivity))),min_le_left _ _,?_⟩
  have ht := IsingBulk.Anisotropic.NegativeDominance.tau_complex_tendsto_zero.eventually (ball_mem_nhds (0:ℂ) (show 0<R/4 by positivity))
  have hd := IsingBulk.Anisotropic.NegativeDominance.winding_angle_complex_tendsto_zero.eventually (ball_mem_nhds (0:ℂ) (show 0<R/4 by positivity))
  filter_upwards [ht,hd,eventually_ge_atTop (1:ℕ)] with n ht hd hn
  intro v t hQ hU
  let Q := displacementSquare n v
  have qnon := displacementSquare_nonneg n v
  have hsmall := (lt_min_iff.mp (lt_min_iff.mp hQ).2)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hsmall.2
  have hnr : 1≤(n:ℝ) := by exact_mod_cast hn
  have hu := hU.trans (div_le_self (mul_nonneg hL.le qnon) hnr)
  have h₁' := (lt_div_iff₀ (by positivity : 0<4*L)).mp h₁
  have h₂' := (lt_div_iff₀ hL).mp h₂
  have ht' : ‖(tau n:ℂ)‖<R/4 := mem_ball_zero_iff.mp ht
  have hd' : ‖windingCenter n‖<R/4 := mem_ball_zero_iff.mp hd
  have htn : ‖t‖<R := by
    have htri : ‖t‖≤‖t-(tau n:ℂ)‖+‖(tau n:ℂ)‖ := by simpa using norm_add_le (t-(tau n:ℂ)) (tau n:ℂ)
    linarith
  have hball {x y : ℂ} (hx : ‖x‖<R) (hy : ‖y‖<R) : (x,y)∈ball ((0:ℂ),(0:ℂ)) R := by
    rwa [mem_ball,Prod.dist_eq,max_lt_iff,dist_zero_right,dist_zero_right,and_iff_right hx]
  refine ⟨hball (by linarith) (by linarith),hball htn (by linarith),?_,by linarith⟩
  intro i
  have hi : ‖v i‖^2≤Q := Finset.single_le_sum (fun j (_:j∈Finset.univ) => sq_nonneg ‖v j‖) (Finset.mem_univ i)
  have hs : ‖v i‖<R/4 := by nlinarith only [hsmall.1,hi,hR,norm_nonneg (v i)]
  exact hball htn ((norm_add_le _ _).trans_lt (by linarith))

end
end LinIsing.UISDC.Negative
