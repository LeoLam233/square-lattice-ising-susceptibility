import IsingCommon.UISDCPhysicalCurveContinuation

/-! Normalised noncollinear resonances on every actual transverse
germ whose physical side is the upper half energy disk. -/
namespace LinIsing.UISDC.PhysicalBoundary
noncomputable section
open Set Filter Metric Complex Negative Negative.Transport Targets Noncollinear
open scoped Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

theorem physical_upper_side (phase : Phase) (neg : Bool) {V : ℂ→Coupling} {t₀ : ℂ} {b : ℝ}
    (hv : ContinuousAt V t₀) (hK : V t₀∈frontier (phaseDomain phase))
    (hS : S (V t₀)≠0) (hp : p (V t₀)^2≠1) (hb : |b|<1)
    (hi : 0<(if neg then -1 else 1:ℝ)*(Frontier.ratioB (V t₀)).im)
    (he : Frontier.ratioC (V t₀)-Angular.kernelSign neg*Frontier.ratioB (V t₀)=(b:ℂ)) :
    ∀ᶠ t in 𝓝 t₀,V t∈phaseDomain phase ↔ 0<(Frontier.ratioC (V t)-Angular.kernelSign neg*Frontier.ratioB (V t)).im := by
  let e:ℝ:=if neg then -1 else 1
  have he₁ : |e|=1:=by cases neg <;> norm_num [e]
  have hcast : (e:ℂ)=Angular.kernelSign neg:=by cases neg <;> simp [e,Angular.kernelSign]
  have hB : (Frontier.ratioB (V t₀)).im≠0:=fun eq=>by rw [eq,mul_zero] at hi;exact hi.false
  have hrep : RegularFace.represents (V t₀) b e := by
    apply (RegularFace.chart_represents e b e hS).mpr
    simpa only [RegularFace.edgeChart,RegularFace.shear,sub_self,ofReal_zero,mul_zero,add_zero,hcast] using he
  obtain ⟨g,hg,hge,hA,_,_,R,hR,_,side⟩:=RegularFace.physical_edge_side hK hS hp he₁ hb hB hrep
  filter_upwards [hv.eventually (g.open_source.mem_nhds hg),
    (hA.continuousAt.comp hv).eventually (ball_mem_nhds (g (V t₀)) hR)] with t hs ht
  have H:=(side (g (V t)) ht).2.1
  rw [g.left_inv hs] at H
  rw [H,mul_pos_iff_of_pos_left hi,hge]
  simp only [RegularFace.edgeChart,RegularFace.shear,hcast]

theorem physical_chart_obstruction {d : ℕ} (F : Collar.Family d) (hF : Collar.Admissible F)
    {u : Fin d→ℂ} (hu : u∈Collar.parameterSet F) {q r : ℕ} (hq : q.Prime) (ho : Odd q)
    (hr : 0<r) (hrq : 2*r<q) (odd : Bool) (hs : F.negativeEndpoint=false ∨ odd=false)
    (hb : Real.cos (2*Real.pi*r/q)∈Icc F.a F.b) :
    ¬Collar.upperLocalHolomorphic (fun z=>Collar.mixedTail F (firstParity (if odd then q else 2*q)) z u)
      (Real.cos (2*Real.pi*r/q)) := by
  let n:=if odd then q else 2*q
  have hn : 2≤n:=by have hh:=hq.two_le;cases odd <;> simp [n] <;> omega
  obtain ⟨hnz,ht,hl,_⟩:=manuscript_positive_even_periods d F hF {u} isCompact_singleton
    (singleton_subset_iff.mpr hu) q r hq ho hr hrq odd hs hb
  have L:=complete_scaled_parity_limit F hF hu hb hn (leadingPeriod F u n (2*Real.pi*r/q))
    (hl u (mem_singleton u)) (ht.tendsto_at (mem_singleton u))
  intro H
  exact hnz u (mem_singleton u) (tendsto_nhds_unique L
    (regular_upper_term_vanish H ⌊alpha n⌋₊ (sub_pos.mpr (Nat.lt_floor_add_one (alpha n)))))

theorem phase_first_index {q : ℕ} (ho : Odd q) (phase : Phase) :
    firstParity (if oddPhase phase then q else 2*q)=physicalIndexStart phase := by
  obtain ⟨k,hk⟩:=ho
  cases phase <;> simp [firstParity,oddPhase,physicalIndexStart,hk]

theorem upper_transverse_obstruction (phase : Phase) (neg : Bool) {q r : ℕ}
    (hq : q.Prime) (ho : Odd q) (hr : 0<r) (hrq : 2*r<q)
    {V : ℂ→Coupling} {t₀ : ℂ} (hv : AnalyticAt ℂ V t₀)
    (hK : V t₀∈frontier (phaseDomain phase)) (hS : S (V t₀)≠0) (hpp : p (V t₀)^2≠1)
    (hi : 0<(if neg then -1 else 1:ℝ)*(Frontier.ratioB (V t₀)).im)
    (he : Frontier.ratioC (V t₀)-Angular.kernelSign neg*Frontier.ratioB (V t₀)=(Real.cos (2*Real.pi*r/q):ℂ))
    (hd : deriv (fun t=>Frontier.ratioC (V t)-Angular.kernelSign neg*Frontier.ratioB (V t)) t₀≠0) :
    ¬Extends (V ⁻¹' phaseDomain phase) (susceptibility phase ∘ V) t₀ := by
  by_cases hs : neg=false ∨ oddPhase phase=false
  · let B:=fun t=>Frontier.ratioB (V t)
    let h:=fun t=>Frontier.ratioC (V t)-Angular.kernelSign neg*B t
    let b:=Real.cos (2*Real.pi*r/q)
    obtain ⟨sA,tA,aA⟩:=physical_coordinate_analytics (V t₀)
    have hB : AnalyticAt ℂ B t₀:=(tA.div sA hS).comp hv
    have hh : AnalyticAt ℂ h t₀:=((aA.div sA hS).comp hv).sub (analyticAt_const.mul hB)
    obtain ⟨hφ₀,hφπ⟩:=prime_angle_range hq.pos hr hrq
    have hb : b∈Ioo (-1:ℝ) 1:=⟨by simpa only [Real.cos_pi] using Real.cos_lt_cos_of_nonneg_of_le_pi hφ₀.le le_rfl hφπ,
      by simpa only [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi (le_rfl : (0:ℝ)≤0) hφπ.le hφ₀⟩
    obtain ⟨F,hF,hneg,_,hbF,hParam,hChart⟩:=oriented_curve_family neg 0 hb hB hh he hd hi
    let u : Fin 0→ℂ:=Fin.elim0
    have hbi : (B t₀).im≠0:=fun eq=>by change (Frontier.ratioB (V t₀)).im=0 at eq;rw [eq,mul_zero] at hi;exact hi.false
    have hnT : T (V t₀)≠0:=fun eq=>hbi (by change (T _/S _).im=0;rw [eq,zero_div,zero_im])
    obtain ⟨hU,hnU⟩:=angular_factor_unit hK hS hpp hbi F.logSheet
    intro extension
    have hobs : ∀ᶠ t in 𝓝 t₀,V t∈phaseDomain phase → susceptibility phase (V t)=
        angularFactor phase F.logSheet (V t)*Collar.mixedTail F (physicalIndexStart phase) (h t) u := by
      filter_upwards [hChart u,(sA.comp hv).continuousAt.eventually_ne hS,(tA.comp hv).continuousAt.eventually_ne hnT]
        with t ht hs' ht' hD
      exact actual_coupling_full_sum F u phase hD hs' ht' (by rw [hneg]) ht
    have U:=pullback_upper_extension hh he hd (hU.comp hv) hnU
      (physical_upper_side phase neg hv.continuousAt hK hS hpp (abs_lt.mpr hb) hi he) hobs extension
    have H:=physical_chart_obstruction F hF (hParam u) hq ho hr hrq (oddPhase phase)
      (by rwa [hneg]) (Ioo_subset_Icc_self hbF)
    rw [phase_first_index ho phase] at H
    exact H U
  · have hneg : neg=true:=by cases neg <;> simp_all
    have hphase : phase=Phase.high:=by cases phase <;> simp_all [oddPhase]
    subst neg;subst phase
    simp only [Angular.kernelSign,ite_true,neg_one_mul,sub_neg_eq_add] at he hd
    have hIm : (Frontier.ratioB (V t₀)).im<0:=by simpa using hi
    have hcop : r.Coprime q:=(hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hr (by omega))).symm
    exact (full_reduced_coupling_indicator (by omega) ho hr hrq hcop hv hK hS hpp hIm he hd).2.2.2

end
end LinIsing.UISDC.PhysicalBoundary
