import IsingCommon.UISDCLeibnizLeading

/-! The complete positive-edge sum in the physical normal coordinate,
with the original high- and low-temperature susceptibility factors. -/
namespace LinIsing.UISDC.PhysicalBoundary
noncomputable section
open Set Filter Metric Complex Negative Negative.Transport Noncollinear Targets IsingManuscript.UISDC
open scoped Topology BigOperators
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

theorem positive_physical_chart_limit (phase : Phase) {p r : ℕ} (hp : p.Prime) (ho : Odd p)
    (hr : 0<r) (hrp : 2*r<p) (sheet : ℤ) {V : ℂ→Coupling} :
    let φ:=2*Real.pi*r/p
    let b:=Real.cos φ
    let n:=if oddPhase phase then p else 2*p
    let k:=⌊alpha n⌋₊
    let v:=(k:ℝ)+1-alpha n
    AnalyticAt ℂ V (b:ℂ) → V b∈frontier (phaseDomain phase) → S (V b)≠0 →
    LinIsing.UISDC.p (V b)^2≠1 → 0<(Frontier.ratioB (V b)).im →
    (∀ᶠ z in 𝓝 (b:ℂ),Frontier.ratioC (V z)-Frontier.ratioB (V z)=z) →
    ∃ F : Collar.Family 0,Collar.Admissible F ∧ F.negativeEndpoint=false ∧ F.logSheet=sheet ∧
      (∀ᶠ z in 𝓝 (b:ℂ),F.chart z Fin.elim0=Frontier.ratioB (V z)) ∧
      angularFactor phase sheet (V b)*leadingPeriod F Fin.elim0 n φ≠0 ∧
      Tendsto (fun e : ℝ=>((e:ℂ)*I)^(v:ℂ)*iteratedDeriv k (susceptibility phase∘V) ((b:ℂ)+(e:ℂ)*I))
        (𝓝[>] 0) (𝓝 (angularFactor phase sheet (V b)*leadingPeriod F Fin.elim0 n φ)) := by
  dsimp only
  intro hV hK hS hprod hI hcoord
  let φ:=2*Real.pi*r/p
  let b:=Real.cos φ
  let n:=if oddPhase phase then p else 2*p
  let k:=⌊alpha n⌋₊
  let v:ℝ:=(k:ℝ)+1-alpha n
  let B:=fun z : ℂ=>Frontier.ratioB (V z)
  let u:Fin 0→ℂ:=Fin.elim0
  obtain ⟨hφ,hπ⟩:=prime_angle_range hp.pos hr hrp
  have hb : b∈Ioo (-1:ℝ) 1:=⟨by simpa only [Real.cos_pi] using Real.cos_lt_cos_of_nonneg_of_le_pi hφ.le le_rfl hπ,
    by simpa only [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi (le_rfl : (0:ℝ)≤0) hπ.le hφ⟩
  obtain ⟨ha,ht,_⟩:=physical_coordinate_analytics (V b)
  change ∀ᶠ z in 𝓝 (b:ℂ),Frontier.ratioC (V z)-Frontier.ratioB (V z)=z at hcoord
  have hB : AnalyticAt ℂ B (b:ℂ):=(ht.div ha hS).comp hV
  change 0<(Frontier.ratioB (V b)).im at hI
  obtain ⟨F,hF,hneg,hsh,hbF,hu,hchart⟩:=oriented_curve_family false sheet hb hB
    (analyticAt_id (z:=(b:ℂ))) rfl (by simp) (by simpa only [Bool.false_eq_true,ite_false,one_mul] using hI)
  let L:=leadingPeriod F u n φ
  let U:=fun z=>angularFactor phase sheet (V z)
  let f:=fun z=>Collar.mixedTail F (firstParity n) z u
  have hn : 2≤n:=by have hh:=hp.two_le;cases phase <;> simp [n,oddPhase] <;> omega
  have hT : T (V b)≠0:=fun eq=>hI.ne' (by change (T _/S _).im=0;rw [eq,zero_div,zero_im])
  obtain ⟨hUa,hUn⟩:=angular_factor_unit hK hS hprod hI.ne' sheet
  have hU : AnalyticAt ℂ U (b:ℂ):=hUa.comp hV
  have hactual : ∀ᶠ z in 𝓝 (b:ℂ),0<z.im → V z∈phaseDomain phase ∧ (susceptibility phase∘V) z=(U*f) z := by
    have H:=physical_upper_side phase false hV.continuousAt hK hS hprod (abs_lt.mpr hb)
      (by simpa only [Bool.false_eq_true,ite_false,one_mul] using hI) (by simpa only [Angular.kernelSign,Bool.false_eq_true,ite_false,one_mul] using hcoord.self_of_nhds)
    filter_upwards [hchart u,H,hcoord,(ha.comp hV).continuousAt.eventually_ne hS,(ht.comp hV).continuousAt.eventually_ne hT] with z hz hs hc hs₁ ht₁
    intro hi
    have hD:=hs.mpr (by simpa [Angular.kernelSign,hc] using hi)
    refine ⟨hD,?_⟩
    rw [show (U*f) z=angularFactor phase sheet (V z)*Collar.mixedTail F (physicalIndexStart phase) z u by
      change _*Collar.mixedTail F (firstParity (if oddPhase phase then p else 2*p)) z u=_
      rw [phase_first_index ho]]
    rw [←hsh]
    exact actual_coupling_full_sum F u phase hD hs₁ ht₁ (by simpa [hneg,Angular.kernelSign] using hc.symm) hz
  have heq : ∀ᶠ e : ℝ in 𝓝[>] 0,
      (susceptibility phase∘V)=ᶠ[𝓝 ((b:ℂ)+(e:ℂ)*I)] U*f := by
    filter_upwards [(physical_ray_tendsto b).eventually (eventually_eventually_nhds.mpr hactual),
      self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with e h he
    have hi : 0<((b:ℂ)+(e:ℂ)*I).im:=by simpa using he
    filter_upwards [h,continuous_im.continuousAt.eventually (Ioi_mem_nhds hi)] with z hz hzi
    exact (hz hzi).2
  have hop : IsOpen (phaseDomain phase) := by cases phase <;> first | exact DomainTopology.high_open | exact DomainTopology.low_open
  have hAnal : ∀ᶠ e : ℝ in 𝓝[>] 0,AnalyticAt ℂ f ((b:ℂ)+(e:ℂ)*I) := by
    filter_upwards [heq,(physical_ray_tendsto b).eventually hV.eventually_analyticAt,
      (physical_ray_tendsto b).eventually hU.eventually_analyticAt,(physical_ray_tendsto b).eventually (hU.continuousAt.eventually_ne hUn),
      (physical_ray_tendsto b).eventually hactual,self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with e he hv' hu' hne he' hi
    let z:=(b:ℂ)+(e:ℂ)*I
    have hD : V z∈phaseDomain phase := (he' (by simpa using hi)).1
    have hh : AnalyticAt ℂ (susceptibility phase∘V) z := by
      apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
      filter_upwards [hv'.eventually_analyticAt,hv'.continuousAt.eventually (hop.mem_nhds hD)] with w hw hDw
      exact (((InteriorSite.susceptibility_differentiable phase) (V w) hDw).differentiableAt (hop.mem_nhds hDw)).comp w hw.differentiableAt
    have hh' : AnalyticAt ℂ ((susceptibility phase∘V)/U) z:=hh.div hu' hne
    apply hh'.congr
    filter_upwards [he,hu'.continuousAt.eventually_ne hne] with q eq hnq
    change (susceptibility phase∘V) q/U q=f q
    rw [eq,Pi.mul_apply];field_simp
  obtain ⟨hnz,hlimit,hhead,_⟩:=manuscript_positive_even_periods 0 F hF {u} isCompact_singleton
    (singleton_subset_iff.mpr (hu u)) p r hp ho hr hrp (oddPhase phase) (Or.inl hneg) (Ioo_subset_Icc_self hbF)
  have hregular:=hhead u (mem_singleton u)
  have htop:=complete_scaled_parity_limit F hF (hu u) (Ioo_subset_Icc_self hbF) hn L hregular (hlimit.tendsto_at (mem_singleton u))
  have hres : exp ((n:ℂ)*(φ:ℂ)*I)=1 := by
    have hdiv : p∣n:=by cases phase <;> simp [n,oddPhase]
    have h:=(prime_phase_resonance hp hr hrp n).mpr hdiv
    simpa only [Collar.exceptional,Real.arccos_cos hφ.le hπ.le] using h
  have lower (j) (hj : j<k) : Tendsto (fun e : ℝ=>((e:ℂ)*I)^(v:ℂ)*iteratedDeriv j (fun z=>Collar.coeff F n z u)
      ((b:ℂ)+(e:ℂ)*I)) (𝓝[>] 0) (𝓝 0) := by
    dsimp only [v,k] at hj ⊢
    generalize eq : n=N at hn hres hj ⊢
    cases N with
    | zero => omega
    | succ m => exact selected_positive_lower_scale F hF hneg (hu u) hφ hπ (Ioo_subset_Icc_self hbF) (by omega) hres j hj
  refine ⟨F,hF,hneg,hsh,hchart u,mul_ne_zero hUn (hnz u (mem_singleton u)),?_⟩
  have hjet (j : ℕ) (hj : j≤k) : Tendsto (fun e : ℝ=>((e:ℂ)*I)^(v:ℂ)*iteratedDeriv j f ((b:ℂ)+(e:ℂ)*I))
      (𝓝[>] 0) (𝓝 (if j=k then L else 0)) := by
    rcases eq_or_lt_of_le hj with rfl|hlt
    · simpa only [ite_true] using htop
    · have hk : 2*k<(n+2)^2-3:=by dsimp [k];rw [physical_floor_order (by omega : 0<n)];exact radialOrder_admissible_in_higher_tail hn
      simp only [ite_eq_right hlt.ne]
      exact complete_scaled_parity_order F hF (hu u) (Ioo_subset_Icc_self hbF) hn j (by omega) v
        (sub_pos.mpr (Nat.lt_floor_add_one _)) 0 hregular (lower j hlt)
  apply (scaled_leibniz k v L hU hAnal hjet).congr'
  filter_upwards [heq] with e he
  rw [he.iteratedDeriv_eq k]

end
end LinIsing.UISDC.PhysicalBoundary
