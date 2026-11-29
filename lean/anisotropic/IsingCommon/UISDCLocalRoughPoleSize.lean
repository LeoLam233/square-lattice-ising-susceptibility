import IsingCommon.UISDCLocalRoughPole

/-! The sharp lower modulus bound at every physical winding comes from
the empirical cosine loss and the variance correction at that same root. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators

theorem rough_root_size {N S σ m C : ℝ} {T : ℂ} (hN : 0<N) (hS : 0≤S) (hσ : S≤σ) (h₁ : σ≤1)
    (hC : 0<C) (hm : 0≤m) (hm₁ : m≤S/(2*N)) (hm₂ : S/(2*N)-S^2/(24*N)≤m)
    (hT : ‖T-(m:ℂ)‖≤C*(S^2/4)/N) :
    (1-(1+C)*σ)*S/(2*N)≤‖T‖ ∧ ‖T‖≤(1+C)*S/N := by
  have hmnorm : ‖(m:ℂ)‖=m := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hm]
  have hu : ‖T‖≤‖T-(m:ℂ)‖+m := by simpa only [sub_add_cancel,hmnorm] using norm_add_le (T-(m:ℂ)) (m:ℂ)
  have hl : m≤‖T-(m:ℂ)‖+‖T‖ := by simpa only [norm_sub_rev (m:ℂ) T,sub_add_cancel,hmnorm] using norm_add_le ((m:ℂ)-T) T
  have hcost := (le_div_iff₀ hN).mp hT
  have hn₂ : 0<2*N := by positivity
  have hU := (le_div_iff₀ hn₂).mp hm₁
  have hm' : (S/2-S^2/24)/N≤m := by
    convert hm₂ using 1
    field_simp
  have hL := (div_le_iff₀ hN).mp hm'
  have hSσ := mul_le_mul_of_nonneg_right hσ hS
  have hS₁ := mul_le_mul_of_nonneg_right (hσ.trans h₁) hS
  have ht := mul_le_mul_of_nonneg_right hu hN.le
  have hl' := mul_le_mul_of_nonneg_right hl hN.le
  have hσpos := hS.trans hσ
  constructor
  · apply (div_le_iff₀ hn₂).mpr
    nlinarith only [hcost,hL,hl',hSσ,mul_le_mul_of_nonneg_left hSσ hC.le,mul_nonneg hσpos hS,mul_nonneg hC.le (sq_nonneg S)]
  · apply (le_div_iff₀ hN).mpr
    nlinarith only [hcost,hU,ht,mul_le_mul_of_nonneg_left hS₁ hC.le,hS,mul_nonneg hC.le hS]

theorem physical_rough_pole_size {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ} (hη : η∈parameterSet F) :
    ∃ r>0,∃ σ₀>0,∃ K>0,∃ c>0,∀ σ : ℝ,σ≤σ₀ → ∀ n : ℕ,0<n → ∀ q : Fin n→ℝ,
      let S := ∑ i,q i^2
      let G := fun z : ℂ => edgeGamma (phase F) (fun t => F.chart t η) z (fun i => (q i:ℂ))
      S<σ → ∃ T∈ball (meanLoss q:ℂ) r,G T=(n:ℂ)*((phase F:ℂ)*I) ∧
        (1-K*σ)*S/(2*(n:ℝ))≤‖T‖ ∧ ‖T‖≤K*S/(n:ℝ) ∧
        c*(n:ℝ)≤‖deriv G T‖ ∧ (0<S → T≠0) ∧
        ∀ z∈closedBall (meanLoss q:ℂ) r,G z=(n:ℂ)*((phase F:ℂ)*I) → z=T := by
  obtain ⟨r,hr,a,ha,C,hC,c,hc,h⟩ := rough_loss_pole hF hη
  let K := 1+C
  have hK : 0<K := by dsimp [K];linarith
  let σ₀ := min 1 (min a (1/(2*K)))
  have hσ₀ : 0<σ₀ := lt_min zero_lt_one (lt_min ha (by positivity))
  refine ⟨r,hr,σ₀,hσ₀,K,hK,c,hc,?_⟩
  intro σ hσ n hn q
  let S := ∑ i,q i^2
  dsimp only
  intro hs
  have hmin := hσ.trans (min_le_right 1 (min a (1/(2*K))))
  obtain ⟨_,_,T,hT,he,hshift,hder,huniq⟩ := h n hn q (hs.trans_le (hmin.trans (min_le_left _ _)))
  obtain ⟨_,hm,hu,hl,hvar,_⟩ := loss_moment_bounds hn q
  have hN : 0<(n:ℝ) := by exact_mod_cast hn
  have hs₀ : 0≤S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have h := rough_root_size hN hs₀ hs.le (hσ.trans (min_le_left _ _)) hC hm hu hl
    (hshift.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hvar hC.le) hN.le))
  refine ⟨T,hT,he,h.1,h.2,hder,?_,huniq⟩
  intro hpos
  have hb := (le_div_iff₀ (by positivity : 0<2*K)).mp (hmin.trans (min_le_right _ _))
  exact norm_pos_iff.mp ((div_pos (mul_pos (by linarith only [hb,mul_comm σ K] : 0<1-K*σ) hpos) (by positivity)).trans_le h.1)

end
end LinIsing.UISDC.Negative
