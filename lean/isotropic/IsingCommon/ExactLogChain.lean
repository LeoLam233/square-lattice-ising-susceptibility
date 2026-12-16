import IsingCommon.ExactLogTransfer

/-! Full chain rule, keeping the finite limits of all lower jets. -/
namespace LinIsing.ISO.Sharp
noncomputable section
open Complex Filter Set MeasureTheory Metric Asymptotics
open BoundaryJets.Appendix BoundaryJets.RadialContinuation
open IsingBulk.AnisoF002.NegativeHT.Angular
open LinIsing.UISDC.Radial.Chart
open scoped BigOperators Topology Real
variable {n m : ℕ} {x q : ℝ} {σ : Sign}
set_option maxHeartbeats 1000000
variable {S U : Set ℂ} {F G α φ : ℂ → ℂ} {A : ℂ} {k j : ℕ}
set_option backward.isDefEq.respectTransparency false


theorem finite_chain_limits (hg : LogGerm U F k A)
    (ha : AnalyticAt ℂ α 0) (hφ : AnalyticAt ℂ φ 0)
    (ht : Tendsto φ (𝓝[S] 0) (𝓝[U] 0)) (r l : ℕ) (hl : l≤k) :
    ∃ v : ℂ,Tendsto (fun z=>∑ j∈Finset.range l,
      chainCoefficient α φ r j z*iteratedDeriv j F (φ z)) (𝓝[S] 0) (𝓝 v) := by
  have hv (j : ℕ) (_h : j<k) : ∃ v : ℂ,Tendsto (iteratedDeriv j F) (𝓝[U] 0) (𝓝 v) :=
    hg.lower j _h
  choose! b hb using hv
  refine ⟨∑ j∈Finset.range l,chainCoefficient α φ r j 0*b j,tendsto_finsetSum _ ?_⟩
  intro j hj
  have h := hb j ((Finset.mem_range.mp hj).trans_le hl)
  exact ((chain_coefficient_analytic ha hφ r j).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).mul (h.comp ht)

theorem LogGerm.transform (hg : LogGerm U F k A) (hs : S⊆slitPlane)
    (ha : AnalyticAt ℂ α 0) (hφ : AnalyticAt ℂ φ 0) (h0 : φ 0=0) (h1 : deriv φ 0≠0)
    (ht : Tendsto φ (𝓝[S] 0) (𝓝[U] 0)) :
    LogGerm S (fun z=>α z*F (φ z)) k (α 0*(deriv φ 0)^k*A) := by
  have h : ∀ᶠ z in 𝓝[S] 0,AnalyticAt ℂ α z ∧ AnalyticAt ℂ φ z ∧ AnalyticAt ℂ F (φ z) :=
    by
      filter_upwards [nhdsWithin_le_nhds ha.eventually_analyticAt,
        nhdsWithin_le_nhds hφ.eventually_analyticAt,ht.eventually hg.analytic]
        with z hz hw hu using ⟨hz,hw,hu⟩
  constructor
  · filter_upwards [h] with z hz
    exact hz.1.mul (hz.2.2.comp hz.2.1)
  · intro j hj
    obtain ⟨v,hv⟩ := finite_chain_limits hg ha hφ ht j (j+1) hj
    refine ⟨v,hv.congr' ?_⟩
    filter_upwards [h] with z hz
    exact (analytic_product_chain_jet α φ F j hz.1 hz.2.1 hz.2.2).symm
  · obtain ⟨v,hv⟩ := finite_chain_limits hg ha hφ ht k k le_rfl
    obtain ⟨K,hK⟩ := limit_bound hv
    obtain ⟨D,hD⟩ := top_transfer hg hs (chain_coefficient_analytic ha hφ k k) hφ h0 h1 ht
    refine ⟨K+D,?_⟩
    filter_upwards [h,hK,hD] with z hz hKz hDz
    rw [chain_coefficient_leading α φ k 0] at hDz
    rw [analytic_product_chain_jet α φ F k hz.1 hz.2.1 hz.2.2,Finset.sum_range_succ,add_sub_assoc]
    exact (norm_add_le _ _).trans (add_le_add hKz hDz)

end
end LinIsing.ISO.Sharp

