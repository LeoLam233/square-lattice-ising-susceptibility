import IsingCommon.ISOLeastOrderHead
import IsingCommon.ISOPhysicalCenterPhase

/-! Proposition 3 (388–395, 438–472). The same tilt, the same energy
ray and the same physical sum are used by all finite orders and by the
whole infinite tail. No collision phase or remainder estimate occurs as
a hypothesis of the final statement. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators

theorem norm_diverges_of_rotated_real {f : ℝ → ℂ} (ω : ℂ)
    (h : Tendsto (fun t => (ω*f t).re) (𝓝[>] (0:ℝ)) atTop) :
    Tendsto (fun t => ‖f t‖) (𝓝[>] (0:ℝ)) atTop := by
  apply Filter.tendsto_atTop.2
  intro M
  let A := max 1 ‖ω‖
  have hA : 0<A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  filter_upwards [h.eventually_ge_atTop (A*M)] with t ht
  have hb := (le_abs_self (ω*f t).re).trans (Complex.abs_re_le_norm _)
  rw [norm_mul] at hb
  have hc := ht.trans (hb.trans (mul_le_mul_of_nonneg_right (le_max_right 1 ‖ω‖) (norm_nonneg (f t))))
  exact le_of_mul_le_mul_left hc hA

theorem divergent_norm_add_bounded {f g u : ℝ → ℂ}
    (he : ∀ᶠ (t : ℝ) in 𝓝[>] (0:ℝ),u t=f t+g t)
    (hf : Tendsto (fun t => ‖f t‖) (𝓝[>] (0:ℝ)) atTop)
    (hg : ∃ C : ℝ,∀ᶠ (t : ℝ) in 𝓝[>] (0:ℝ),‖g t‖≤C) :
    Tendsto (fun t => ‖u t‖) (𝓝[>] (0:ℝ)) atTop := by
  obtain ⟨C,hC⟩ := hg
  apply Filter.tendsto_atTop.2
  intro M
  filter_upwards [he,hC,hf.eventually_ge_atTop (M+C)] with t ht hct hft
  have hh : f t=u t-g t := by rw [ht]; abel
  have hb := norm_sub_le (u t) (g t)
  rw [←hh] at hb
  linarith

theorem physical_first_resonance : FirstResonanceContract := by
  classical
  intro p σ x hx n hn
  obtain ⟨h₀,h₂⟩ := admitted_energy_interval hx
  have hn₂ := least_order_at_least_two hx hn
  let k := criticalOrder n
  let K := 2*k+4
  obtain ⟨i,hi,hn'⟩ := head_index_of_order hn.1.1 (first_order_is_in_finite_head hn₂)
  let S := (headIndices p K).erase i
  let J := Finset.range (k+1)
  have ho (l : ℕ) (hl : l∈S) (j : ℕ) (hj : j∈J) :=
    other_particle_bound hx hn (particleNumber_is_physical p l)
      (fun hh => (Finset.mem_erase.mp hl).1 (physical_phase_order_injective p (hh.trans hn'.symm)))
      (j:=j) (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  have hbound (l : ℕ) (hl : l∈S) := (Filter.eventually_all_finset J).mpr (ho l hl)
  have hpos : ∀ᶠ (ε : ℝ) in 𝓝[>] (0:ℝ),0<ε := self_mem_nhdsWithin
  have hC := hpos.and (least_particle_bounds hx hn)
  have hR := (Filter.eventually_all_finset S).mpr hbound
  obtain ⟨ε,⟨he,hcrit⟩,hrest⟩ := (hC.and hR).exists
  have hep : 0<ε := he
  let c := fun (j : ℕ) (t : ℝ) => iteratedDeriv j (particleCoefficient σ n) (ray x ε t)
  let r := fun (j : ℕ) (t : ℝ) => (∑ l∈S,iteratedDeriv j (particleCoefficient σ (particleNumber p l)) (ray x ε t))+
    iteratedDeriv j (tailEnergy p σ K) (ray x ε t)
  let u := fun (j : ℕ) (t : ℝ) => iteratedDeriv j (fullEnergy p σ) (ray x ε t)
  have hsum (j : ℕ) : ∀ᶠ (t : ℝ) in 𝓝[>] (0:ℝ),u j t=c j t+r j t := by
    filter_upwards [(tilted_ray_upper (x:=x) hep).eventually (self_mem_nhdsWithin : openUpper∈𝓝[openUpper] (x:ℂ))] with t ht
    have hE : ray x ε t∈slitEnergySet := Or.inl (show 0<(ray x ε t).im from ht).ne'
    have hs := full_jet_at_one_head_index p σ hi j hE
    rw [hn',add_assoc] at hs
    exact hs
  have hB (j : ℕ) (hj : j≤k) : ∃ C : ℝ,∀ᶠ (t : ℝ) in 𝓝[>] (0:ℝ),‖r j t‖≤C := by
    have hj' : j∈J := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    obtain ⟨B,hB⟩ := finite_sum_norm_bounded S
      (g:=fun l t => iteratedDeriv j (particleCoefficient σ (particleNumber p l)) (ray x ε t))
      (fun l hl => hrest l hl j hj')
    obtain ⟨D,hD⟩ := (physical_tail_same_ray h₀ h₂ hep p σ k j hj).2
    refine ⟨B+D,?_⟩
    filter_upwards [hB,hD] with t ht hu
    exact (norm_add_le _ _).trans (add_le_add ht hu)
  refine ⟨ε,hep,divergent_norm_add_bounded (hsum k) (norm_diverges_of_rotated_real _ hcrit.1) (hB k le_rfl),?_⟩
  intro j hj
  obtain ⟨B,hB'⟩ := hB j hj.le
  obtain ⟨D,hD⟩ := hcrit.2 j hj
  refine ⟨D+B,?_⟩
  filter_upwards [hsum j,hB',hD] with t ht hbt hdt
  change ‖u j t‖≤D+B
  rw [ht]
  exact (norm_add_le _ _).trans (add_le_add hdt hbt)

end
end LinIsing.ISO
