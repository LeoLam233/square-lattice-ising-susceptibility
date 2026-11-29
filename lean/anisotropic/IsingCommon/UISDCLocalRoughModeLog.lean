import IsingCommon.UISDCLocalSelectedKernel
import IsingCommon.UISDCLocalPhysicalAngularLogs

/-! At an arbitrary small real configuration use the true dispersion
and the unshifted endpoint phase. Its one-body deviations have total
absolute mass O(S), uniformly in the order and in the winding. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators

def roughErrors {s n : ℕ} (F : Family s) (η : Fin s→ℂ) (t : ℂ) (q : Fin n→ℝ) (i : Fin n) :=
  physicalScalar F η (t,(q i:ℂ))-(phase F:ℂ)*I

theorem rough_error_mass {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ} (hη : η∈parameterSet F) {K : ℝ} (hK : 0<K) :
    ∃ σ₀>0,∃ L>0,∀ n : ℕ,0<n → ∀ q : Fin n→ℝ,∀ t : ℂ,let S := ∑ i,q i^2
      S<σ₀ → ‖t‖≤K*S/(n:ℝ) →
      (∀ i,‖roughErrors F η t q i‖≤L*(‖t‖+(q i)^2)) ∧
      (∑ i,‖roughErrors F η t q i‖)≤L*(K+1)*S := by
  let g := physicalScalar F η
  have heven (t q : ℂ) : g (t,-q)=g (t,q) := edge_dispersion_even _ _ _ _
  obtain ⟨R,L,hR,hR₁,hL,_,h⟩ := exists_uniform_even_phase_variation (physical_scalar_origin hF hη).1 (physical_origin_slope_ne hF hη) heven
  let S₀ := min (R^2) (R/K)
  have hS₀ : 0<S₀ := lt_min (sq_pos_of_pos hR) (div_pos hR hK)
  refine ⟨S₀,hS₀,L,hL,?_⟩
  intro n hn q t
  let S := ∑ i,q i^2
  dsimp only
  intro hsmall ht
  have hN : 1≤(n:ℝ) := by exact_mod_cast hn
  have hN' := zero_lt_one.trans_le hN
  have hS : 0≤S := Finset.sum_nonneg (fun i _=>sq_nonneg _)
  have ht' : ‖t‖<R := ht.trans_lt ((div_le_self (mul_nonneg hK.le hS) hN).trans_lt (by
    rw [mul_comm];exact (lt_div_iff₀ hK).mp (hsmall.trans_le (min_le_right _ _))))
  have his (i : Fin n) : |q i|<R := by
    have hh := Finset.single_le_sum (f:=fun i=>q i^2) (fun i _=>sq_nonneg (q i)) (Finset.mem_univ i)
    exact (sq_lt_sq₀ (abs_nonneg _) hR.le).mp (by rw [sq_abs];exact hh.trans_lt (hsmall.trans_le (min_le_left _ _)))
  have hc : g (0,0)=(phase F:ℂ)*I := by
    change physicalScalar F η (0,0)=_
    have hev := rough_spectral_value F η 0 0
    simp only [angleLoss,Real.cos_zero,sub_self,ofReal_zero] at hev
    exact hev.symm.trans (rough_scalar_diagonal hF η 0)
  have hi (i : Fin n) : ‖roughErrors F η t q i‖≤L*(‖t‖+(q i)^2) := by
    have hpt : (t,(0:ℂ)+(q i:ℂ))∈ball ((0:ℂ),(0:ℂ)) R := by
      rw [zero_add,mem_ball,Prod.dist_eq,max_lt_iff,dist_zero_right,dist_zero_right,Complex.norm_real,Real.norm_eq_abs]
      exact ⟨ht',his i⟩
    have hi := h 0 0 t (q i:ℂ) (mem_ball_self hR) hpt (by simpa only [sub_zero] using ht'.le.trans hR₁)
    change physicalScalar F η (0,0)=(phase F:ℂ)*I at hc
    simpa only [roughErrors,zero_add,sub_zero,norm_zero,zero_mul,add_zero,Complex.norm_real,Real.norm_eq_abs,sq_abs,hc] using hi
  refine ⟨hi,?_⟩
  have H := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hi i)
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at H
  have ht'' := (le_div_iff₀ hN').mp ht
  exact H.trans (by nlinarith only [mul_le_mul_of_nonneg_left ht'' hL.le,mul_comm (‖t‖) (n:ℝ)])

theorem rough_log_at_root {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ} (hη : η∈parameterSet F) {K : ℝ} (hK : 0<K) :
    ∃ σ₀>0,∃ C>0,∀ n : ℕ,0<n → ∀ q : Fin n→ℝ,∀ t : ℂ,let S := ∑ i,q i^2
      S<σ₀ → ‖t‖≤K*S/(n:ℝ) → chartGamma F η q t=(n:ℂ)*((phase F:ℂ)*I) →
      let γ := (phase F:ℂ)*I
      let v := fun i=>(q i:ℂ)
      let e := roughErrors F η t q
      angularProduct γ v e=(sinh γ)⁻¹^n*(((1/2:ℂ)^2/(sinh γ)^2)^(n.choose 2))*exp (angularLog γ v e) ∧
      ‖angularLog γ v e‖≤C*(n:ℝ)*S := by
  let γ := (phase F:ℂ)*I
  have hγ : sinh γ≠0 := by dsimp only [γ];rw [sinh_mul_I,←Complex.ofReal_sin];exact mul_ne_zero (ofReal_ne_zero.mpr (admissible_sine_pos hF).ne') I_ne_zero
  obtain ⟨r,hr,C,hC,hlog⟩ := scalar_factor_logs hγ
  obtain ⟨S₁,hS₁,L,hL,hm⟩ := rough_error_mass hF hη hK
  let D := L*(K+1)
  have hD : 0<D := mul_pos hL (by linarith)
  let σ₀ := min S₁ (min ((r/4)^2) ((min (r/4) 1)/D))
  have hσ₀ : 0<σ₀ := lt_min hS₁ (lt_min (by positivity) (div_pos (lt_min (by positivity) zero_lt_one) hD))
  refine ⟨σ₀,hσ₀,C*(3*D+4),by positivity,?_⟩
  intro n hn q t
  let v := fun i=>(q i:ℂ)
  let e := roughErrors F η t q
  let S := ∑ i,q i^2
  dsimp only
  intro hS ht hroot
  have hN : 1≤(n:ℝ) := by exact_mod_cast hn
  obtain ⟨_,hsum⟩ := hm n hn q t (hS.trans_le (min_le_left _ _)) ht
  have hz : (∑ i,e i)=0 := by
    dsimp only [e,roughErrors]
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact sub_eq_zero.mpr hroot
  have hDcut : D*S<min (r/4) 1 := by rw [mul_comm];exact (lt_div_iff₀ hD).mp (hS.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hi (i : Fin n) : ‖e i‖≤D*S := (Finset.single_le_sum (fun i (_:i∈Finset.univ)=>norm_nonneg (e i)) (Finset.mem_univ i)).trans hsum
  have hsq_i (i : Fin n) : ‖e i‖^2≤‖e i‖ := by
    have h₀ := (hi i).trans (hDcut.le.trans (min_le_right _ _))
    nlinarith only [mul_nonneg (norm_nonneg (e i)) (sub_nonneg.mpr h₀)]
  have hsq : (∑ i,‖e i‖^2)≤D*S := (Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hsq_i i)).trans hsum
  have hvi (i : Fin n) : ‖v i‖<r/4 := by
    rw [show ‖v i‖=|q i| from by simp [v]]
    have hh := Finset.single_le_sum (f:=fun i=>q i^2) (fun i _=>sq_nonneg (q i)) (Finset.mem_univ i)
    exact (sq_lt_sq₀ (abs_nonneg _) (by positivity : (0:ℝ)≤r/4)).mp (by rw [sq_abs];exact hh.trans_lt (hS.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
  have hei (i : Fin n) : ‖e i‖<r/4 := (hi i).trans_lt (hDcut.trans_le (min_le_left _ _))
  have h₁ (i : Fin n) := hlog (e i) (mem_ball_zero_iff.mpr (show ‖e i‖<r by linarith only [hei i,hr]))
  have h₂ (p : Fin n×Fin n) := hlog (v p.1-v p.2) (mem_ball_zero_iff.mpr ((norm_sub_le _ _).trans_lt (by linarith only [hvi p.1,hvi p.2,hr])))
  have h₃ (p : Fin n×Fin n) := hlog ((e p.1+e p.2)/2) (mem_ball_zero_iff.mpr (by
    rw [norm_div,Complex.norm_two,div_lt_iff₀ (by norm_num : (0:ℝ)<2)]
    exact (norm_add_le _ _).trans_lt (by linarith only [hei p.1,hei p.2,hr])))
  refine ⟨angular_product_logs γ v e hγ (fun i=>(h₁ i).1) (fun p _=>(h₂ p).2.2.1) (fun p _=>(h₃ p).1),?_⟩
  have h := angular_log_estimate γ v e hC.le hz (fun i=>(h₁ i).2.1) (fun p _=>(h₂ p).2.2.2) (fun p _=>(h₃ p).2.1)
  have hh : ∑ i,‖v i‖^2=S := by simp only [v,S,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [hh] at h
  have hS₀ : 0≤S := Finset.sum_nonneg (fun i _=>sq_nonneg _)
  have hND : D*S≤(n:ℝ)*(D*S) := by simpa using mul_le_mul_of_nonneg_right hN (mul_nonneg hD.le hS₀)
  exact h.trans (by nlinarith only [mul_le_mul_of_nonneg_left (hsq.trans hND) hC.le,
    mul_le_mul_of_nonneg_left hsq (show 0≤2*C*(n:ℝ) by positivity)])

end
end LinIsing.UISDC.Negative
