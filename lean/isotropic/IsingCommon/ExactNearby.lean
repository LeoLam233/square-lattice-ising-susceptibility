import IsingCommon.ExactFull
import IsingCommon.ISORegularEnergyTrace

/-! Existence of the actual one-sided jet traces at *every* nearby real
energy except the selected center. We also exclude the finite head's
endpoints here, including those not in the pair-sum collision list. -/
namespace LinIsing.ISO.Sharp
noncomputable section
open Complex Filter Set MeasureTheory Metric Asymptotics
open BoundaryJets.Appendix BoundaryJets.RadialContinuation
open IsingBulk.AnisoF002.NegativeHT.Angular
open LinIsing.UISDC.Radial.Chart
open scoped BigOperators Topology Real
variable {n m : ℕ} {x q : ℝ} {σ : Sign}
set_option maxHeartbeats 1000000
variable {p : Phase} {j N : ℕ}
set_option backward.isDefEq.respectTransparency false


def HasTrace (f : ℂ → ℂ) (z : ℂ) := ∃ v : ℂ,Tendsto f (𝓝[openUpper] z) (𝓝 v)

theorem HasTrace.sum {ι : Type*} {f : ι → ℂ → ℂ} {z : ℂ} (S : Finset ι)
    (h : ∀ i∈S,HasTrace (f i) z) : HasTrace (fun u=>∑ i∈S,f i u) z := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨0,by simp only [Finset.sum_empty];exact tendsto_const_nhds⟩
  | @insert a S ha ih =>
    obtain ⟨v,hv⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨w,hw⟩ := ih (fun i hi=>h i (Finset.mem_insert_of_mem hi))
    exact ⟨v+w,by simpa only [Finset.sum_insert ha] using hv.add hw⟩

theorem skip_finite (x : ℝ) (S : Finset ℝ) : ∀ᶠ y : ℝ in 𝓝[≠] x,y ∉ S := by
  have h : (↑(S.erase x) : Set ℝ)ᶜ ∈ 𝓝 x :=
    ((S.erase x).finite_toSet.isClosed.isOpen_compl).mem_nhds (by simp)
  filter_upwards [mem_nhdsWithin_of_mem_nhds h,self_mem_nhdsWithin] with y hy hne
  exact fun he=>hy (Finset.mem_erase.mpr ⟨hne,he⟩)

theorem nearby_particle_trace (hx : 0<x) (hx' : x<2) (hN : 0<N) (σ : Sign) (j : ℕ) :
    ∀ᶠ y : ℝ in 𝓝[≠] x, HasTrace (iteratedDeriv j (particleCoefficient σ N)) (y:ℂ) := by
  classical
  let S := (Polynomial.nthRootsFinset N (signValue σ)).image (fun z=>1+z.re)
  filter_upwards [skip_finite x S,skip_finite x (finiteOrderEnergies σ N),
    mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hx hx')] with y hy hy' hyx
  have hno (θ : ℝ) (ht : onGrid σ N θ) : y≠1+Real.cos θ := by
    intro h
    apply hy
    exact Finset.mem_image.mpr ⟨Complex.exp ((θ:ℂ)*I),
      (Polynomial.mem_nthRootsFinset hN _).mpr ht,by rw [Complex.exp_ofReal_mul_I_re,←h]⟩
  obtain ⟨g,R,hR,hg,he⟩ := order_without_collision_extension hN σ hyx.1 hyx.2 hno
    (fun _ hc=>hy' (collision_mem_finite_energies hN hyx.1 hyx.2 hc))
  have hU : IsOpen (ball (y:ℂ) R ∩ openUpper) :=
    isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  refine ⟨_,((analytic_energy_derivative hg j).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).congr' ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (y:ℂ) hR),self_mem_nhdsWithin] with w hw hu
  have hf : g=ᶠ[𝓝 w] particleCoefficient σ N :=
    eventually_of_mem (hU.mem_nhds ⟨hw,hu⟩) (fun _ hz=>he hz)
  exact hf.iteratedDeriv_eq j

theorem nearby_full_trace (hx : 0<x) (hx' : x<2) (p : Phase) (σ : Sign) (j : ℕ) :
    ∀ᶠ y : ℝ in 𝓝[≠] x, HasTrace (iteratedDeriv j (fullEnergy p σ)) (y:ℂ) := by
  let K:=2*j+4
  let S:=headIndices p K
  have h := (Filter.eventually_all_finset S).mpr
    (fun i _=>nearby_particle_trace hx hx' (physical_phase_order_positive p i) σ j)
  obtain ⟨H,_,_,_,_,ht⟩ := physical_site_tail (x/2) ((x+2)/2)
    (by linarith) (by linarith) (by linarith) j
  obtain ⟨g,_,_,hg⟩ := ht p σ j le_rfl
  filter_upwards [h,mem_nhdsWithin_of_mem_nhds
    (Ioo_mem_nhds (by linarith : x/2<x) (by linarith : x<(x+2)/2))] with y hy hy'
  obtain ⟨v,hv⟩ := HasTrace.sum (f:=fun i=>iteratedDeriv j
    (particleCoefficient σ (particleNumber p i))) S hy
  refine ⟨_,(hv.add (hg y ⟨hy'.1.le,hy'.2.le⟩)).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hE : z ∈ slitEnergySet := Or.inl (show 0<z.im from hz).ne'
  have hhead : finiteParticleHead p σ K =
      fun w => ∑ i∈S,particleCoefficient σ (particleNumber p i) w :=
    funext (finite_head_formula p σ K)
  rw [physical_jet_head_tail_split p σ K j hE,hhead,
    iteratedDeriv_fun_sum (I:=S) (f:=fun i=>particleCoefficient σ (particleNumber p i))
    (n:=j) (x:=z) (fun i _=>(physical_particle_slit_analytic (physical_phase_order_positive p i)
      σ z hE).contDiffAt)]

end
end LinIsing.ISO.Sharp

