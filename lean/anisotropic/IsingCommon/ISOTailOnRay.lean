import IsingCommon.ISOTailTrace

/-! The high-particle tail, on the identical tilted ray used by every
collision chart, has an actual limit at every derivative order up to k.
The finite head and tail add to the physical energy function and its jets. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators

theorem tilted_ray_upper {x ε : ℝ} (hε : 0<ε) :
    Tendsto (ray x ε) (𝓝[>] (0:ℝ)) (𝓝[openUpper] (x:ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hc : Continuous (ray x ε) := by unfold ray; fun_prop
    simpa [ray] using (hc.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht
    change 0<(ray x ε t).im
    have hi : (ray x ε t).im=2*ε*t := by simp only [ray,pow_two,Complex.add_im,Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.one_im,Complex.one_re,Complex.I_re,Complex.I_im]; ring
    rw [hi]; exact mul_pos (mul_pos (by norm_num) hε) ht

theorem physical_tail_same_ray {x ε : ℝ} (hx : 0<x) (h₂ : x<2) (hε : 0<ε)
    (p : Phase) (σ : Sign) (k m : ℕ) (hm : m≤k) :
    (∃ w : ℂ, Tendsto (fun t => iteratedDeriv m (tailEnergy p σ (2*k+4)) (ray x ε t)) (𝓝[>] (0:ℝ)) (𝓝 w)) ∧
    boundedOnRay (iteratedDeriv m (tailEnergy p σ (2*k+4))) x ε := by
  obtain ⟨H,_,_,_,_,hT⟩ := physical_site_tail x x hx le_rfl h₂ k
  obtain ⟨g,_,_,htrace⟩ := hT p σ m hm
  have h := (htrace x ⟨le_rfl,le_rfl⟩).comp (tilted_ray_upper hε)
  refine ⟨⟨g (x:ℂ),h⟩,‖g (x:ℂ)‖+1,?_⟩
  exact (h.norm.eventually_lt_const (by linarith : ‖g (x:ℂ)‖<‖g (x:ℂ)‖+1)).mono (fun _ ht => ht.le)

def finiteParticleHead (p : Phase) (σ : Sign) (K : ℕ) (E : ℂ) : ℂ :=
  ∑ k∈Finset.range (K+1), if K<particleNumber p k then 0 else particleCoefficient σ (particleNumber p k) E

theorem physical_particle_series_summable (p : Phase) (σ : Sign) {E : ℂ} (hE : E∈slitEnergySet) :
    Summable (fun k => particleCoefficient σ (particleNumber p k) E) := by
  have hraw := physical_order_site_absolute (particleNumber p) (physical_phase_order_positive p) (physical_phase_order_injective p) hE
  have hs : Summable (fun i : ℕ × Site => signedSite p σ i E) := hraw.of_norm_bounded
    (fun i => (norm_signedSite p σ i E).le)
  have hseries : HasSum (fun k => particleCoefficient σ (particleNumber p k) E) (∑' i,signedSite p σ i E) :=
    hs.hasSum.prod_fiberwise (fun k => actual_particle_site_sum (particleNumber p k) (physical_phase_order_positive p k) σ hE)
  exact hseries.summable

theorem physical_head_tail_split (p : Phase) (σ : Sign) (K : ℕ) {E : ℂ} (hE : E∈slitEnergySet) :
    fullEnergy p σ E=finiteParticleHead p σ K E+tailEnergy p σ K E := by
  let f := fun k => particleCoefficient σ (particleNumber p k) E
  let P := fun k => if K<particleNumber p k then 0 else f k
  let T := fun k => if K<particleNumber p k then f k else 0
  have hsum : HasSum P (∑ k∈Finset.range (K+1),P k) := by
    apply hasSum_sum_of_ne_finset_zero
    intro k hk
    have h : K<k := by simpa [Finset.mem_range] using hk
    have hn : k≤particleNumber p k := by cases p <;> simp [particleNumber] <;> omega
    simp [P,h.trans_le hn]
  have he (k : ℕ) : f k-P k=T k := by dsimp [P,T]; split_ifs <;> simp
  have htail : Summable T := ((physical_particle_series_summable p σ hE).sub hsum.summable).congr he
  change (∑' k,f k)=(∑ k∈Finset.range (K+1),P k)+∑' k,T k
  rw [←hsum.tsum_eq,←hsum.summable.tsum_add htail]
  exact tsum_congr (fun k => by dsimp [P,T]; split_ifs <;> simp)

theorem physical_head_analytic (p : Phase) (σ : Sign) (K : ℕ) :
    AnalyticOnNhd ℂ (finiteParticleHead p σ K) slitEnergySet := by
  intro E hE
  have h := (fullEnergy_analytic p σ E hE).sub (tailEnergy_analytic p σ K E hE)
  apply h.congr
  filter_upwards [slitEnergySet_open.mem_nhds hE] with z hz
  change fullEnergy p σ z-tailEnergy p σ K z=finiteParticleHead p σ K z
  rw [physical_head_tail_split p σ K hz]; abel

theorem physical_jet_head_tail_split (p : Phase) (σ : Sign) (K m : ℕ) {E : ℂ} (hE : E∈slitEnergySet) :
    iteratedDeriv m (fullEnergy p σ) E=iteratedDeriv m (finiteParticleHead p σ K) E+iteratedDeriv m (tailEnergy p σ K) E := by
  have he : fullEnergy p σ =ᶠ[𝓝 E] finiteParticleHead p σ K+tailEnergy p σ K := Filter.eventually_of_mem
    (slitEnergySet_open.mem_nhds hE) (fun _ hz => physical_head_tail_split p σ K hz)
  exact (he.iteratedDeriv_eq m).trans (iteratedDeriv_add (physical_head_analytic p σ K E hE).contDiffAt (tailEnergy_analytic p σ K E hE).contDiffAt)

end
end LinIsing.ISO
