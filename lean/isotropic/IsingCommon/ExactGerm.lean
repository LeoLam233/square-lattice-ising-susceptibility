import IsingCommon.ExactUniform

/-! A logarithmic energy germ with finite lower jets. It is convenient
to use log |z| in the estimate, since the principal argument is bounded. -/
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


structure LogGerm (S : Set ℂ) (F : ℂ → ℂ) (k : ℕ) (A : ℂ) : Prop where
  analytic : ∀ᶠ z in 𝓝[S] 0,AnalyticAt ℂ F z
  lower : ∀ j<k,∃ L : ℂ,Tendsto (iteratedDeriv j F) (𝓝[S] 0) (𝓝 L)
  top : ∃ L : ℝ,∀ᶠ z in 𝓝[S] 0,
    ‖iteratedDeriv k F z - (k.factorial:ℂ)*A*(Real.log ‖z‖:ℂ)‖ ≤ L

theorem LogGerm.congr (h : LogGerm S F k A)
    (hfg : ∀ᶠ z in 𝓝[S] 0,F=ᶠ[𝓝 z] G) : LogGerm S G k A := by
  constructor
  · filter_upwards [h.analytic,hfg] with z hz he
    exact hz.congr he
  · intro j hj
    obtain ⟨L,hL⟩ := h.lower j hj
    exact ⟨L,hL.congr' (hfg.mono (fun _ he=>he.iteratedDeriv_eq j))⟩
  · obtain ⟨L,hL⟩ := h.top
    refine ⟨L,?_⟩
    filter_upwards [hL,hfg] with z hz he
    rw [←he.iteratedDeriv_eq k]
    exact hz

theorem LogGerm.of_exact (ha : ∀ᶠ z in 𝓝[S] 0,AnalyticAt ℂ F z)
    (hl : ∀ j<k,∃ L : ℂ,Tendsto (iteratedDeriv j F) (𝓝[S] 0) (𝓝 L))
    (ht : ∃ L : ℂ,Tendsto (fun z=>iteratedDeriv k F z-(k.factorial:ℂ)*A*Complex.log z)
      (𝓝[S] 0) (𝓝 L)) : LogGerm S F k A := by
  refine ⟨ha,hl,?_⟩
  obtain ⟨u,hu⟩ := ht
  let C := (k.factorial:ℂ)*A
  refine ⟨1+‖u‖+‖C‖*π,?_⟩
  filter_upwards [hu.eventually (ball_mem_nhds u zero_lt_one)] with z hz
  let v := iteratedDeriv k F z
  have h1 : ‖v-C*Complex.log z‖ ≤ 1+‖u‖ :=
    (norm_le_norm_sub_add _ u).trans (add_le_add (by rw [←dist_eq_norm];exact hz.le) le_rfl)
  have h2 : ‖C*((z.arg:ℂ)*I)‖ ≤ ‖C‖*π := by
    rw [norm_mul,norm_mul (z.arg:ℂ) I,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (abs_arg_le_pi z) (norm_nonneg _)
  change ‖v-C*(Real.log ‖z‖:ℂ)‖ ≤ _
  rw [show v-C*(Real.log ‖z‖:ℂ)=v-C*Complex.log z+C*((z.arg:ℂ)*I) by rw [Complex.log];ring]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

theorem odd_full_germ {p : Phase} (hx : 0<x) (hx' : x<2)
    (hn : leastResonantOrder p σ x n) (hno : NoEndpoint p σ x) (ho : Odd n) :
    LogGerm openUpper (fun z=>fullEnergy p σ ((x:ℂ)+z)) (criticalOrder n)
      (amplitude σ x n:ℂ) := by
  apply LogGerm.of_exact
  · filter_upwards [(shift_upper x).eventually self_mem_nhdsWithin] with z hz
    have hE : (x:ℂ)+z∈slitEnergySet := Or.inl (show 0<((x:ℂ)+z).im from hz).ne'
    exact (fullEnergy_analytic p σ _ hE).comp (f:=fun w:ℂ=>(x:ℂ)+w) (x:=z)
      (analyticAt_const.add analyticAt_id)
  · intro j hj
    rw [iteratedDeriv_comp_const_add]
    exact lower_jet hx hx' hn hno hj
  · simpa only [iteratedDeriv_comp_const_add,leading,jetUnit,phase,ite_eq_left ho,one_mul]
      using leading_jet hx hx' hn hno

theorem odd_particle_germ (hx : 0<x) (hx' : x<2)
    (hn : 2≤n) (hno : ∀ θ,onGrid σ n θ → x≠1+Real.cos θ) (ho : Odd n) :
    LogGerm openUpper (fun z=>particleCoefficient σ n ((x:ℂ)+z)) (criticalOrder n)
      (amplitude σ x n:ℂ) := by
  have hm := particle_model hn σ hx hx' hno
  apply LogGerm.of_exact
  · filter_upwards [(shift_upper x).eventually self_mem_nhdsWithin] with z hz
    have hE : (x:ℂ)+z∈slitEnergySet := Or.inl (show 0<((x:ℂ)+z).im from hz).ne'
    exact (physical_particle_slit_analytic (by omega : 0<n) σ _ hE).comp
      (f:=fun w:ℂ=>(x:ℂ)+w) (x:=z) (analyticAt_const.add analyticAt_id)
  · intro j hj
    simpa only [ite_eq_right hj.ne,sub_zero] using piece_limit hm j hj.le
  · simpa only [ite_true,leading,jetUnit,phase,ite_eq_left ho,one_mul] using
      piece_limit hm (criticalOrder n) le_rfl

end
end LinIsing.ISO.Sharp

