import IsingCommon.UISDCLocalRoughDivision

/-! The zero-centered Rouché pole and the physical mean-centered pole
are the same root, for a common small cutoff. Their two independent
estimates therefore apply to one actual configuration-dependent pole. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators

theorem canonical_rough_pole {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ} (hη : η∈parameterSet F) :
    ∃ r>0,∃ σ₀>0,∃ K>0,∃ c>0,∀ σ : ℝ,σ≤σ₀ → ∀ n : ℕ,0<n → ∀ q : Fin n→ℝ,
      let S := ∑ i,q i^2
      let G := fun t : ℂ => edgeGamma (phase F) (fun z => F.chart z η) t (fun i => (q i:ℂ))
      let b := (n:ℂ)*((phase F:ℂ)*I)
      0<S → S<σ → ∃ T∈ball (0:ℂ) r,G T=b ∧ T≠0 ∧
        (1-K*σ)*S/(2*(n:ℝ))≤‖T‖ ∧ ‖T‖≤K*S/(n:ℝ) ∧
        (∀ z∈closedBall 0 r,G z=b → z=T) ∧
        ∃ A : ℂ→ℂ,AnalyticOnNhd ℂ A (ball 0 r) ∧ (∀ z∈closedBall 0 r,c≤‖A z‖) ∧
          (∀ z,G z-b=(n:ℂ)*(z-T)*A z) ∧ deriv G T=(n:ℂ)*A T := by
  obtain ⟨r,hr,σ₁,hσ₁,_,_,c,hc,hZ⟩ := physical_rough_factor hF hη
  obtain ⟨_,_,σ₂,hσ₂,K,hK,_,_,hP⟩ := physical_rough_pole_size hF hη
  let σ₀ := min σ₁ (min σ₂ (r/K))
  have hσ₀ : 0<σ₀ := lt_min hσ₁ (lt_min hσ₂ (div_pos hr hK))
  refine ⟨r,hr,σ₀,hσ₀,K,hK,c,hc,?_⟩
  intro σ hcut n hn q
  let S := ∑ i,q i^2
  have hN : (1:ℝ)≤n := by exact_mod_cast hn
  dsimp only
  intro hS hsmall
  obtain ⟨T,_,hT,hunique,A,ha,hb,he,hd⟩ := hZ n hn q hS (hsmall.trans_le (hcut.trans (min_le_left _ _)))
  obtain ⟨U,_,hU,hu₁,hu₂,_,hu₃,_⟩ := hP σ (hcut.trans ((min_le_right _ _).trans (min_le_left _ _))) n hn q hsmall
  have hKu : K*S<r := by
    rw [mul_comm]
    exact (lt_div_iff₀ hK).mp (hsmall.trans_le (hcut.trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hUf : U∈ball (0:ℂ) r := by
    rw [mem_ball,dist_zero_right]
    exact hu₂.trans_lt ((div_le_self (mul_nonneg hK.le hS.le) hN).trans_lt hKu)
  obtain rfl := hunique U (ball_subset_closedBall hUf) hU
  exact ⟨U,hT,hU,hu₃ hS,hu₁,hu₂,hunique,A,ha,hb,he,hd⟩

end
end LinIsing.UISDC.Negative
