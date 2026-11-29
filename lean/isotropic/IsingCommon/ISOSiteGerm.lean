import IsingCommon.ISOGraphAnalytic

/-! Identify the full upper-side germ of the physical site integral
with the analytic fixed-graph disk. This includes unrestricted upper
approaches and all derivative orders at each real energy. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric
open scoped Topology

def energyHeight (x y : ℝ) : ℂ := (x:ℂ)+(y:ℂ)*I
theorem energyHeight_zero (x : ℝ) : energyHeight x 0=(x:ℂ) := by simp [energyHeight]
theorem energyHeight_im (x y : ℝ) : (energyHeight x y).im=y := by simp [energyHeight,Complex.mul_im]
theorem dist_energyHeight (x a b : ℝ) : dist (energyHeight x a) (energyHeight x b)=|a-b| := by
  rw [dist_eq_norm,show energyHeight x a-energyHeight x b=((a-b:ℝ):ℂ)*I by unfold energyHeight; push_cast; ring,
    norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]

theorem upper_disk_identification {f g : ℂ → ℂ} {x R : ℝ} (hR : 0<R)
    (hf : AnalyticOnNhd ℂ f slitEnergySet) (hg : AnalyticOnNhd ℂ g (ball (x:ℂ) R))
    (hline : ∀ t∈Ioo 0 R, g (energyHeight x t)=f (energyHeight x t)) :
    EqOn g f (ball (x:ℂ) R ∩ openUpper) := by
  let U := ball (x:ℂ) R ∩ openUpper
  let m := R/2
  let z := energyHeight x m
  have hm : 0<m := half_pos hR
  have hmR : m<R := half_lt_self hR
  have hu : U⊆slitEnergySet := fun E hE => Or.inl (show 0<E.im from hE.2).ne'
  have hU : IsPreconnected U := ((convex_ball (x:ℂ) R).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hZ : z∈U := by
    refine ⟨?_,?_⟩
    · change dist (energyHeight x m) (x:ℂ)<R
      rw [←energyHeight_zero x,dist_energyHeight,sub_zero,abs_of_pos hm]; exact hmR
    · change 0<(energyHeight x m).im; rwa [energyHeight_im]
  apply (hg.mono (show U⊆ball (x:ℂ) R from inter_subset_left)).eqOn_of_preconnected_of_mem_closure (hf.mono hu) hU hZ
  rw [Metric.mem_closure_iff]
  intro δ hδ
  let s := min δ m/2
  have hs : 0<s := half_pos (lt_min hδ hm)
  have hsδ : s<δ := (half_lt_self (lt_min hδ hm)).trans_le (min_le_left _ _)
  have hsm : s<m := (half_lt_self (lt_min hδ hm)).trans_le (min_le_right _ _)
  refine ⟨energyHeight x (m+s),⟨hline _ ⟨by linarith,by dsimp [m] at hsm ⊢; linarith⟩,?_⟩,?_⟩
  · intro he
    have hi := congrArg Complex.im (mem_singleton_iff.mp he)
    change (energyHeight x (m+s)).im=(energyHeight x m).im at hi
    simp only [energyHeight_im] at hi; linarith
  · change dist (energyHeight x m) (energyHeight x (m+s))<δ
    rw [dist_energyHeight,show m-(m+s)= -s by ring,abs_neg,abs_of_pos hs]; exact hsδ

theorem upper_disk_siteJets {n A B : ℕ} {x R : ℝ} (hR : 0<R) {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (ball (x:ℂ) R))
    (he : EqOn g (siteCoefficient n A (B:ℤ)) (ball (x:ℂ) R ∩ openUpper)) (j : ℕ) {y : ℝ} (hy : y∈Ico 0 R) :
    siteJetValue n A B j x y (iteratedDeriv j g (energyHeight x y)) := by
  have hu : IsOpen (ball (x:ℂ) R ∩ openUpper) := isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  have hj : EqOn (iteratedDeriv j g) (iteratedDeriv j (siteCoefficient n A (B:ℤ))) (ball (x:ℂ) R ∩ openUpper) := by
    intro W hW
    have hw : g =ᶠ[𝓝 W] siteCoefficient n A (B:ℤ) := Filter.eventually_of_mem (hu.mem_nhds hW) (fun z hz => he hz)
    exact hw.iteratedDeriv_eq j
  unfold siteJetValue
  split_ifs with h
  · subst y; rw [energyHeight_zero]
    have hT : Tendsto (iteratedDeriv j g) (𝓝[openUpper] (x:ℂ)) (𝓝 (iteratedDeriv j g (x:ℂ))) := by
      rw [iteratedDeriv_eq_iterate]
      exact ((hg _ (mem_ball_self hR)).iterated_deriv j).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    apply hT.congr'
    filter_upwards [self_mem_nhdsWithin (s:=openUpper),mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (x:ℂ) hR)] with z hz hb
    exact hj ⟨hb,hz⟩
  · apply hj
    refine ⟨?_,?_⟩
    · change dist (energyHeight x y) (x:ℂ)<R; rw [←energyHeight_zero x,dist_energyHeight,sub_zero,abs_of_nonneg hy.1]; exact hy.2
    · change 0<(energyHeight x y).im; rw [energyHeight_im]; exact lt_of_le_of_ne hy.1 (Ne.symm h)

theorem physical_site_disk_germs {a b : ℝ} (ha : 0<a) (hb : b<2) :
    ∃ ε>0, ∀ v : ℝ, 0<v → v≤ε → ∃ R>0, ∀ x∈Icc a b, ∀ c∈Icc (-Real.arccos (x/2)) 0, ∀ n A B : ℕ,
      AnalyticOnNhd ℂ (siteGraphCoefficient n A B x c v) (ball (x:ℂ) R) ∧
      EqOn (siteGraphCoefficient n A B x c v) (siteCoefficient n A (B:ℤ)) (ball (x:ℂ) R ∩ openUpper) ∧
      ∀ j : ℕ, ∀ y∈Ico 0 R, siteJetValue n A B j x y (iteratedDeriv j (siteGraphCoefficient n A B x c v) (energyHeight x y)) := by
  obtain ⟨ε,hε,_,hG⟩ := physical_contour_gaps (siteGraphFamily_compact a b) (fun _ h => siteGraphFamily_admitted ha hb h)
  obtain ⟨s,hs,hSt⟩ := site_graph_physical ha hb
  refine ⟨min ε s,lt_min hε hs,?_⟩
  intro v hv hvs
  obtain ⟨ρ,hρ,d,hd,hU⟩ := hG v hv (hvs.trans (min_le_left _ _))
  let R := min ρ s
  have hR : 0<R := lt_min hρ hs
  refine ⟨R,hR,?_⟩
  intro x hx c hc n A B
  have hA := (fixed_site_disk_from_gap ha hb hx hc hd hU n A B).mono (ball_subset_ball (show R≤ρ from min_le_left _ _))
  have hline (t : ℝ) (ht : t∈Ioo 0 R) := hSt x hx c hc v ⟨hv.le,hvs.trans (min_le_right _ _)⟩ t
    ⟨ht.1,ht.2.le.trans (show R≤s from min_le_right _ _)⟩ n A B
  have hident := upper_disk_identification hR (physical_site_analytic n A B) hA hline
  exact ⟨hA,hident,fun j _ hy => upper_disk_siteJets hR hA hident j hy⟩

end
end LinIsing.ISO
