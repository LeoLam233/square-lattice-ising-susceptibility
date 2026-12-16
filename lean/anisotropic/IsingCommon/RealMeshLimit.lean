import IsingCommon.RealMeshBound

/-! Uniform and two-variable convergence of the mesh corrections. -/
namespace LinIsing.UISDC.RealSpin.Mesh
noncomputable section
open Filter Set
open scoped BigOperators Real Topology

theorem delta_uniform {K : Set ℝ} (hK : IsCompact K) {f d : ℝ → ℝ → ℝ}
    (hd : ∀ t ∈ K,∀ x,HasDerivAt (f t) (d t x) x)
    (he : ∀ t ∈ K,f t (-π)=f t π)
    (hc : ContinuousOn (fun p : ℝ × ℝ => d p.1 p.2) (K ×ˢ box)) :
    TendstoUniformlyOn (fun n t => delta n (f t)) (fun _ => 0) atTop K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,H⟩ := Metric.uniformContinuousOn_iff.mp
    ((hK.prod (show IsCompact box from isCompact_Icc)).uniformContinuousOn_of_continuous hc)
    (ε/π) (div_pos hε Real.pi_pos)
  filter_upwards [eventually_gt_atTop 0,mesh_zero.eventually (gt_mem_nhds hδ)] with n hn h
  let _ : NeZero n := ⟨hn.ne'⟩
  intro t ht
  have a : |delta n (f t)| ≤ π * (ε/π)/2 := by
    apply centered_bound (hd t ht) (he t ht)
    intro r hr p hp hdist
    have b := H (t,r) ⟨ht,hr⟩ (t,p) ⟨ht,hp⟩ (by
      rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
      exact hdist.trans_lt h)
    exact le_of_lt (by simpa only [Real.dist_eq] using b)
  rw [dist_zero_left,Real.norm_eq_abs]
  rw [mul_div_cancel₀ _ Real.pi_ne_zero] at a
  linarith

theorem delta_zero {f d : ℝ → ℝ}
    (hd : ∀ x,HasDerivAt f (d x) x)
    (he : f (-π)=f π) (hc : Continuous d) :
    Tendsto (fun n => delta n f) atTop (𝓝 0) := by
  have t := delta_uniform (f:=fun _ => f) (d:=fun _ => d)
    (isCompact_singleton (x:=(0:ℝ))) (fun _ _ => hd) (fun _ _ => he) (hc.comp continuous_snd).continuousOn
  exact t.tendsto_at (mem_singleton 0)

theorem double_zero {L P M : ℝ → ℝ → ℝ}
    (hP : ∀ x y,HasDerivAt (fun z => L z y) (P x y) x)
    (hM : ∀ x y,HasDerivAt (P x) (M x y) y)
    (he : L (-π)=L π)
    (hc : Continuous (fun p : ℝ × ℝ => M p.1 p.2)) :
    Tendsto (fun n => delta n (fun x => delta n (L x))) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hbox : IsCompact box := isCompact_Icc
  obtain ⟨δ,hδ,H⟩ := Metric.uniformContinuousOn_iff.mp
    ((hbox.prod hbox).uniformContinuousOn_of_continuous hc.continuousOn)
    (ε/π/π) (by positivity)
  filter_upwards [eventually_gt_atTop 0,mesh_zero.eventually (gt_mem_nhds hδ)] with n hn h
  let _ : NeZero n := ⟨hn.ne'⟩
  have a : |delta n (fun x => delta n (L x))| ≤ π*(π*(ε/π/π))/2 := by
    apply double_bound hP hM he
    intro r hr p hp hd y hy
    have b := H (r,y) ⟨hr,hy⟩ (p,y) ⟨hp,hy⟩ (by
      rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg]
      exact hd.trans_lt h)
    exact le_of_lt (by simpa only [Real.dist_eq] using b)
  rw [dist_zero_right,Real.norm_eq_abs]
  rw [mul_div_cancel₀ _ Real.pi_ne_zero,mul_div_cancel₀ _ Real.pi_ne_zero] at a
  linarith

theorem len_top : Tendsto Spin.len atTop atTop := by simpa using Spin.len_limit 0
theorem len_step : Tendsto (fun w => 2*step (Spin.len w)) atTop (𝓝 0) := mesh_zero.comp len_top

end
end LinIsing.UISDC.RealSpin.Mesh
