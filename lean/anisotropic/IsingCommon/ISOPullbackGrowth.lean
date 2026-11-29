import IsingCommon.ISOJetProductChain

/-! Along an actual approaching curve, an analytic unit and an analytic
coordinate with nonzero derivative preserve the first divergent jet. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators

theorem jetGrowth_congr_path {f : ℂ → ℂ} {γ η : ℝ → ℂ} {k : ℕ} (h : γ=ᶠ[𝓝[>] (0:ℝ)] η)
    (g : jetGrowth f γ k) : jetGrowth f η k := by
  have he (j : ℕ) := h.fun_comp (fun z => ‖iteratedDeriv j f z‖)
  refine ⟨g.1.congr' (he k),?_⟩
  intro j hj
  obtain ⟨A,hA⟩ := g.2 j hj
  exact ⟨A,(he j).symm.le.trans hA⟩

theorem jetGrowth_congr_germs {f g : ℂ → ℂ} {γ : ℝ → ℂ} {k : ℕ}
    (he : ∀ᶠ t in 𝓝[>] (0:ℝ),f=ᶠ[𝓝 (γ t)] g) (hf : jetGrowth f γ k) : jetGrowth g γ k := by
  have h (j : ℕ) : (fun t => ‖iteratedDeriv j f (γ t)‖)=ᶠ[𝓝[>] (0:ℝ)] (fun t => ‖iteratedDeriv j g (γ t)‖) :=
    he.mono (fun _ hh => congrArg norm (hh.iteratedDeriv_eq j))
  refine ⟨hf.1.congr' (h k),?_⟩
  intro j hj
  obtain ⟨C,hC⟩ := hf.2 j hj
  exact ⟨C,(h j).symm.le.trans hC⟩

theorem unit_pullback_growth {a φ f : ℂ → ℂ} {z : ℂ} {γ : ℝ → ℂ} {k : ℕ}
    (ha : AnalyticAt ℂ a z) (hφ : AnalyticAt ℂ φ z) (ha₀ : a z≠0) (hφ' : deriv φ z≠0)
    (hγ : Tendsto γ (𝓝[>] (0:ℝ)) (𝓝 z)) (hf : ∀ᶠ t in 𝓝[>] (0:ℝ),AnalyticAt ℂ f (φ (γ t)))
    (g : jetGrowth f (fun t => φ (γ t)) k) : jetGrowth (fun s => a s*f (φ s)) γ k := by
  let c := chainCoefficient a φ
  let F := fun j t => iteratedDeriv j f (φ (γ t))
  let P := fun j i t => c j i (γ t)*F i t
  have he (j : ℕ) : ∀ᶠ t in 𝓝[>] (0:ℝ),iteratedDeriv j (fun s => a s*f (φ s)) (γ t)=∑ i∈Finset.range (j+1),P j i t := by
    filter_upwards [hγ.eventually ha.eventually_analyticAt,hγ.eventually hφ.eventually_analyticAt,hf] with t ht hu hv
    exact analytic_product_chain_jet a φ f j ht hu hv
  have hbound (j m : ℕ) (hm : m≤k) : ∃ A : ℝ,∀ᶠ t in 𝓝[>] (0:ℝ),‖∑ i∈Finset.range m,P j i t‖≤A := by
    apply finite_sum_norm_bounded
    intro i hi
    obtain ⟨B,hB⟩ := g.2 i ((Finset.mem_range.mp hi).trans_le hm)
    have hc : Tendsto (fun t => ‖c j i (γ t)‖) (𝓝[>] (0:ℝ)) (𝓝 ‖c j i z‖) :=
      ((chain_coefficient_analytic ha hφ j i).continuousAt.tendsto.comp hγ).norm
    let C := ‖c j i z‖+1
    have hC : 0≤C := by dsimp [C]; positivity
    refine ⟨C*B,?_⟩
    filter_upwards [hc.eventually_lt_const (show ‖c j i z‖<C by dsimp [C]; linarith),hB] with t ht hu
    change ‖c j i (γ t)*F i t‖≤C*B
    rw [norm_mul]; exact mul_le_mul ht.le hu (norm_nonneg _) hC
  have hc : c k k z≠0 := by rw [show c k k z=a z*(deriv φ z)^k from chain_coefficient_leading a φ k z]; exact mul_ne_zero ha₀ (pow_ne_zero _ hφ')
  let C := ‖c k k z‖/2
  have hC : 0<C := half_pos (norm_pos_iff.mpr hc)
  have hlow : ∀ᶠ t in 𝓝[>] (0:ℝ),C<‖c k k (γ t)‖ := by
    have hh := ((chain_coefficient_analytic ha hφ k k).continuousAt.tendsto.comp hγ).norm
    exact hh.eventually_const_lt (half_lt_self (norm_pos_iff.mpr hc))
  have htop : Tendsto (fun t => ‖P k k t‖) (𝓝[>] (0:ℝ)) atTop := by
    apply tendsto_atTop_mono' _ _ (g.1.const_mul_atTop hC)
    filter_upwards [hlow] with t ht
    change C*‖F k t‖≤‖c k k (γ t)*F k t‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ht.le (norm_nonneg _)
  have hsplit : ∀ᶠ t in 𝓝[>] (0:ℝ),iteratedDeriv k (fun s => a s*f (φ s)) (γ t)=
      P k k t+∑ i∈Finset.range k,P k i t := by
    filter_upwards [he k] with t ht
    rw [ht,Finset.sum_range_succ,add_comm]
  refine ⟨divergent_norm_add_bounded hsplit htop (hbound k k le_rfl),?_⟩
  intro j hj
  obtain ⟨B,hB⟩ := hbound j (j+1) hj
  refine ⟨B,?_⟩
  filter_upwards [he j,hB] with t ht hb
  rw [ht]; exact hb

theorem jetGrowth_obstructs_extension {D : Set ℂ} (hD : IsOpen D) {f : ℂ → ℂ} {z : ℂ} {γ : ℝ → ℂ} {k : ℕ}
    (hγ : Tendsto γ (𝓝[>] (0:ℝ)) (𝓝[D] z)) (g : jetGrowth f γ k) : ¬extendsThrough D f z := by
  rintro ⟨F,hF,hEq⟩
  obtain ⟨r,hr,hEq⟩ := Metric.mem_nhdsWithin_iff.mp hEq
  have U : IsOpen (ball z r ∩ D) := isOpen_ball.inter hD
  have hm : ball z r ∩ D∈𝓝[D] z := inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hr)) self_mem_nhdsWithin
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ),f=ᶠ[𝓝 (γ t)] F := (hγ.eventually hm).mono (fun t ht =>
    Filter.eventually_of_mem (U.mem_nhds ht) (fun _ hz => (hEq hz).symm))
  have h := (jetGrowth_congr_germs he g).1
  have hb := ((analytic_energy_derivative hF k).continuousAt.tendsto.comp (hγ.mono_right nhdsWithin_le_nhds)).norm
  have hlt := hb.eventually_lt_const (show ‖iteratedDeriv k F z‖<‖iteratedDeriv k F z‖+1 by linarith)
  exact ((h.eventually_ge_atTop (‖iteratedDeriv k F z‖+1)).and hlt).exists.elim (fun _ hh => (not_lt_of_ge hh.1) hh.2)

end
end LinIsing.ISO
