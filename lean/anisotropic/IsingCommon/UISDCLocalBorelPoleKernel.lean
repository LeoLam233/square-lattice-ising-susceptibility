import IsingCommon.UISDCLocalResidueBorel

/-! The actual selected angular pole has a Borel Taylor coefficient on all
winding sectors and on the original independent Haar coordinates. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric MeasureTheory BoundaryJets.Tails
open scoped Topology BigOperators

theorem physical_borel_pole_kernel {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ} (hη : η∈parameterSet F) :
    ∃ σ₀>0,∃ a>0,∃ r>0,∃ K>0,∃ A>0,∃ κ>0,∃ C>0,∀ σ∈Ioc (0:ℝ) σ₀,∀ k : ℕ,
      let n := resonantParticle F.denominator k
      let T := selectedPole (n:=n) F η r
      let U := smallConfigurations n σ
      ContinuousOn T U ∧ (∀ j : ℕ,ContinuousOn (poleTaylorDensity F η r j) U ∧
        Measurable (U.indicator (poleTaylorDensity F η r j))) ∧
      ∀ q∈U,let G := chartGamma F η q
        let H := chartWeight F η q
        let S := ∑ i,q i^2
        T q∈ball (0:ℂ) r ∧ G (T q)=(n:ℂ)*((phase F:ℂ)*I) ∧ T q≠0 ∧ deriv G (T q)≠0 ∧
          (1-K*σ)*S/(2*(n:ℝ))≤‖T q‖ ∧ ‖T q‖≤K*S/(n:ℝ) ∧
          (∀ z∈closedBall (0:ℂ) r,G z=(n:ℂ)*((phase F:ℂ)*I) → z=T q) ∧
          kernelSplitAt G H (T q) (a/(n:ℝ)) (C*(A^n*Real.exp (-κ*(n:ℝ)^2))) := by
  obtain ⟨S,hS,a,ha,r,hr,K,hK,A,hA,κ,hκ,C,hC,h⟩ := physical_selected_kernel hF hη
  obtain ⟨e,he,hbox⟩ := oriented_density_local_box hF hη
  let σ₀ := min S (min (e/K) (e^2))
  have hσ₀ : 0<σ₀ := lt_min hS (lt_min (div_pos he hK) (sq_pos_of_pos he))
  refine ⟨σ₀,hσ₀,a,ha,r,hr,K,hK,A,hA,κ,hκ,C,hC,?_⟩
  intro σ hσ k
  let n := resonantParticle F.denominator k
  let T := selectedPole (n:=n) F η r
  let U := smallConfigurations n σ
  have hp := hF.1
  have hn : 0<n := by dsimp [n,resonantParticle];exact Nat.mul_pos (by omega) (by omega)
  have hN : (1:ℝ)≤n := by exact_mod_cast hn
  obtain ⟨ht,hp⟩ := h σ ⟨hσ.1,hσ.2.trans (min_le_left _ _)⟩ k
  refine ⟨ht,?_,hp⟩
  intro j
  have hc : ContinuousOn (poleTaylorDensity F η r j) U := by
    intro q hq
    let Q := fun u : Fin n→ℝ => fun i => (u i:ℂ)
    have hs : 0<(∑ i,q i^2) ∧ (∑ i,q i^2)<σ := hq
    obtain ⟨_,_,ht₀,hD,_,hhi,_⟩ := hp q hq
    have hKt : (∑ i,q i^2)*K<e := (lt_div_iff₀ hK).mp (hq.2.trans_le (hσ.2.trans ((min_le_right _ _).trans (min_le_left _ _))))
    have htemp : ‖T q‖<e := hhi.trans_lt ((div_le_self (mul_nonneg hK.le hs.1.le) hN).trans_lt (by linarith only [hKt,mul_comm K (∑ i,q i^2)]))
    have hsmall (i : Fin n) : |q i|<e := by
      have hv := Finset.single_le_sum (f:=fun i=>q i^2) (fun i _=>sq_nonneg (q i)) (Finset.mem_univ i)
      have hh : (∑ i,q i^2)<e^2 := hq.2.trans_le (hσ.2.trans ((min_le_right _ _).trans (min_le_right _ _)))
      exact (sq_lt_sq₀ (abs_nonneg _) he.le).mp (by rw [sq_abs];exact hv.trans_lt hh)
    obtain ⟨hl,hg,hw⟩ := hbox n q (T q) htemp hsmall
    have htq : ContinuousAt T q := ht.continuousAt ((smallConfigurations_open _ _).mem_nhds hq)
    exact (raw_oriented_density_continuousAt (t:=T) (q:=Q) (j:=j) (phase F) (fun z=>F.chart z η)
      (fun z=>chosenLog F.logSheet (F.chart z η)) htq hl (fun i=>Complex.continuous_ofReal.continuousAt.comp (continuous_apply i).continuousAt) hg hw hD ht₀).continuousWithinAt
  exact ⟨hc,torus_pole_measurable F η r σ j hc⟩

theorem chart_pole_torus_measurable {s d : ℕ} (F : Family s) (η : Fin s→ℂ) (r σ : ℝ) (j : ℕ)
    (hC : ContinuousOn (poleTaylorDensity F η r j) (smallConfigurations (d+1) σ)) :
    Measurable (fun x : Fin d→ℝ => (smallConfigurations (d+1) σ).indicator (poleTaylorDensity F η r j) (physicalShortDisplacements x)) :=
  (torus_pole_measurable F η r σ j hC).comp (physical_displacements_measurable d)

end
end LinIsing.UISDC.Negative
