import IsingCommon.UISDCManuscriptCollarJets

/-! A single analytic integral gives each lower-particle trace, on both the
interior and every allowed real subarc. The finitely many such terms add
back to the same physical parity tail with its original normalization. -/
namespace LinIsing.UISDC.Noncollinear
noncomputable section
open Set Filter Metric MeasureTheory Complex Negative BoundaryJets.Tails
open scoped Topology BigOperators

def headIntegral {d : ℕ} (F : Collar.Family d) (η : Fin d→ℂ) : ℕ→ℂ→ℂ
  | 0 => 0
  | k+1 => extendedHead k F.negativeEndpoint F.logSheet (fun t=>F.chart t η)

theorem physical_head_regular_region {d : ℕ} (F : Collar.Family d) (hF : Collar.Admissible F) :
    ∃ y>0,∀ η∈Collar.parameterSet F,∀ z∈Collar.strip F.a F.b y,∀ n : ℕ,
      (0<z.im ∨ ¬Collar.exceptional z.re n) →
      AnalyticAt ℂ (headIntegral F η n) z ∧
      (0<z.im → 0<n → (headIntegral F η n)=ᶠ[𝓝 z] fun w=>Collar.coeff F n w η) := by
  obtain ⟨U,hU,hbase,β,hβ,_,_,_,_,hchart,hγ,hpair,_⟩:=physical_transfer_family F hF
  obtain ⟨r,hr,_,hsub⟩:=common_thermal_rectangle hF hU hbase
  refine ⟨r,hr,?_⟩
  intro η hη z hz n hreg
  have hp : (z,η)∈U := hsub η (subset_closure hη) z
    ⟨⟨by linarith only [hz.1.1,hr],by linarith only [hz.1.2,hr]⟩,hz.2⟩ z (mem_closedBall_self hr.le)
  let f : ℂ→ParameterPoint d:=fun w=>(w,η)
  have hf : Differentiable ℂ f:=differentiable_id.prodMk (differentiable_const η)
  have hv := hU.preimage hf.continuous
  have hB : AnalyticAt ℂ (fun w=>F.chart w η) z := by
    have ha : DifferentiableOn ℂ (fun w=>F.chart w η) (f ⁻¹' U) := fun w hw=>
      (((hchart (f w) hw).1).comp w (hf w)).differentiableWithinAt
    exact ha.analyticOnNhd hv z hp
  have hb := hβ.trans_le (hchart (z,η) hp).2.2
  cases n with
  | zero => exact ⟨analyticAt_const, fun _ hn=>by omega⟩
  | succ k =>
    constructor
    · change AnalyticAt ℂ (extendedHead k _ _ _) z
      by_cases hy : 0<z.im
      · apply AnalyticAt.mul analyticAt_const
        apply compact_integral_analyticAt (ISO.cube_compact k) (real_section_continuous k)
        intro x _
        apply finite_kernel_regular k F.negativeEndpoint F.logSheet hB (hchart (z,η) hp).2.1
          (fun x=>(hγ (z,η) hp x).1) (hpair (z,η) hp) x
        let u:=fun i=>rho F.negativeEndpoint z (F.chart z η) (realSection k x i)
        have h₁ (i : Fin (k+1)) : ‖u i‖<1 :=
          (physical_upper_root (upper_real_W hy hb (Angular.constrainedAngles 0 x i))).2.1
        have hp' : ‖∏ i,u i‖<1 := by
          rw [norm_prod,Fin.prod_univ_castSucc]
          have b:=Finset.prod_le_one₀ (s:=Finset.univ (α:=Fin k)) (fun i _=>norm_nonneg (u i.castSucc)) (fun i _=>(h₁ i.castSucc).le)
          exact (mul_le_mul_of_nonneg_right b (norm_nonneg _)).trans_lt (by simpa using h₁ (Fin.last k))
        change 1-(∏ i,u i)≠0
        intro he
        rw [←sub_eq_zero.mp he,norm_one] at hp'
        exact lt_irrefl _ hp'
      · have hz₀ : z.im=0:=le_antisymm (not_lt.mp hy) hz.2.1
        have hreal : (z.re:ℂ)=z:=by apply Complex.ext <;> simp [hz₀]
        rw [←hreal]
        apply extended_head_analytic k F.negativeEndpoint F.logSheet
          ⟨hF.1.trans_le hz.1.1,hz.1.2.trans_lt hF.2.2.1⟩
          (hreal.symm ▸ hB) (hreal.symm ▸ hb)
        exact Or.inr (hreg.resolve_left hy)
    · intro hy _
      have hw : ∀ᶠ w : ℂ in 𝓝 z,0<w.im :=
        continuous_im.continuousAt.eventually (Ioi_mem_nhds hy)
      filter_upwards [hw,hv.mem_nhds hp] with w hwy hwu
      exact extended_head_physical k _ _ _ hwy (hβ.trans_le (hchart (w,η) hwu).2.2)

def firstParity (m : ℕ) : ℕ := if m%2=1 then 1 else 2

theorem parity_ids (m : ℕ) : 0<firstParity m ∧ firstParity m≤m+2 ∧
    Collar.physicalParity (firstParity m)=Collar.physicalParity m := by
  by_cases h : m%2=1
  · simp [firstParity,h,Collar.physicalParity]
  · simp [firstParity,h,Collar.physicalParity]

theorem finite_trace_sum {d : ℕ} (F : Collar.Family d) (η : Fin d→ℂ) (m j : ℕ) (z : ℂ)
    (H : HasSum (fun N=>if Collar.keep (Collar.physicalParity m) (m+2) N then particleTrace F N [] j (z,η) else 0)
      (retainedTrace F (m+2) [] j (z,η))) :
    retainedTrace F (firstParity m) [] j (z,η)=
      (∑ N ∈ Finset.range (m+2),if Collar.keep (Collar.physicalParity m) (firstParity m) N then particleTrace F N [] j (z,η) else 0)+
        retainedTrace F (m+2) [] j (z,η) := by
  classical
  let u := fun N=>if N∈Finset.range (m+2) then
    (if Collar.keep (Collar.physicalParity m) (firstParity m) N then particleTrace F N [] j (z,η) else 0) else 0
  have hu : HasSum u (∑ N ∈ Finset.range (m+2),u N):=
    hasSum_sum_of_ne_finset_zero (fun N hn=>by simp only [u,ite_eq_right hn])
  have he (N : ℕ) : u N+(if Collar.keep (Collar.physicalParity m) (m+2) N then particleTrace F N [] j (z,η) else 0)=
      (if Collar.keep (Collar.physicalParity (firstParity m)) (firstParity m) N then particleTrace F N [] j (z,η) else 0) := by
    rw [(parity_ids m).2.2]
    by_cases hn : N<m+2
    · simp [u,hn,Collar.keep,not_le_of_gt hn]
    · have hge : m+2≤N:=by omega
      simp [u,hn,Collar.keep,hge,(parity_ids m).2.1.trans hge]
  calc
    retainedTrace F (firstParity m) [] j (z,η) =
        ∑' N,(u N+(if Collar.keep (Collar.physicalParity m) (m+2) N then particleTrace F N [] j (z,η) else 0)) :=
      tsum_congr fun N=>(he N).symm
    _ = (∑ N ∈ Finset.range (m+2),u N)+retainedTrace F (m+2) [] j (z,η) := (hu.add H).tsum_eq
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro N hn
      simp only [u,ite_eq_left hn]

end
end LinIsing.UISDC.Noncollinear
