import IsingCommon.UISDCCompactPhysicalPeriods
import IsingCommon.UISDCPhysicalEdgePeriods
import IsingCommon.UISDCNoncollinearBudget

/-! The selected odd or even order, the complete bounded higher-parity
tail and the compact-uniform first coefficient, on the original physical
upper side of a noncollinear face. -/
namespace LinIsing.UISDC.Noncollinear
noncomputable section
open Set Filter Metric Complex Negative Targets IsingManuscript.UISDC
open scoped Topology
set_option maxHeartbeats 700000

theorem physical_floor_order {n : ℕ} (hn : 0<n) : ⌊alpha n⌋₊=radialDerivativeOrder n := by
  have hh : 1≤n^2 := Nat.one_le_pow _ _ hn
  have hc : ((n^2-1:ℕ):ℝ)=(n:ℝ)^2-1 := by rw [Nat.cast_sub hh,Nat.cast_pow,Nat.cast_one]
  unfold alpha radialDerivativeOrder
  rw [←hc]
  calc
    _=⌊(((n^2-1:ℕ):ℝ)/2)*((2:ℕ):ℝ)⌋₊/2 := (Nat.mul_cast_floor_div_cancel (n:=2) (by decide) _).symm
    _=_ := by norm_num

theorem parity_tail_bounded {d : ℕ} (F : Collar.Family d) (hF : Collar.Admissible F)
    {K : Set (Fin d→ℂ)} (hK : IsCompact K) (hKP : K⊆Collar.parameterSet F)
    {n : ℕ} (hn : 2≤n) {b : ℝ} (hb : b∈Icc F.a F.b) :
    ∃ C>(0:ℝ),∃ δ>(0:ℝ),∀ η∈K,∀ ε∈Ioo 0 δ,
      ‖iteratedDeriv ⌊alpha n⌋₊ (fun h=>Collar.mixedTail F (n+2) h η) ((b:ℂ)+(ε:ℂ)*I)‖≤C := by
  let k:=⌊alpha n⌋₊
  have hk : 2*k<(n+2)^2-3 := by
    dsimp only [k];rw [physical_floor_order (by omega : 0<n)];exact radialOrder_admissible_in_higher_tail hn
  obtain ⟨y,hy,κ,hκ,B,hB,D,S,_,tail,_⟩:=manuscript_noncollinear_budget d F hF K hK hKP n k hn hk
  have H:=tail [] k le_rfl
  let e:=fun q : ℝ×(Fin d→ℂ)=>((b:ℂ)+(q.1:ℂ)*I,q.2)
  have hc : Continuous e := by dsimp [e];fun_prop
  have hbnd {q : ℝ×(Fin d→ℂ)} (hq : q∈Icc 0 y×ˢK) : e q∈Collar.strip F.a F.b y×ˢK := by
    exact ⟨⟨by simpa [e] using hb,by simpa [e] using hq.1⟩,hq.2⟩
  obtain ⟨C,hC⟩:=((isCompact_Icc (a:=0) (b:=y)).prod hK).exists_bound_of_continuousOn
    (H.1.comp hc.continuousOn (fun q hq=>hbnd hq))
  refine ⟨max C 1,zero_lt_one.trans_le (le_max_right _ _),y,hy,?_⟩
  intro η hη ε hε
  have hz:=hbnd (q:=(ε,η)) ⟨⟨hε.1.le,hε.2.le⟩,hη⟩
  have he:=H.2.1 (show e (ε,η)∈Collar.inside F.a F.b y×ˢK from
    ⟨⟨hz.1,by simpa [e] using hε.1⟩,hη⟩)
  exact (congrArg norm he).symm.le.trans ((hC (ε,η) ⟨⟨hε.1.le,hε.2.le⟩,hη⟩).trans (le_max_left _ _))

theorem negative_even_leading_is_target {d : ℕ} (F : Collar.Family d)
    (hneg : F.negativeEndpoint=true) (η : Fin d→ℂ) {n : ℕ} (he : Even n) (φ : ℝ) :
    positiveLeading n (Real.sin φ) (-(F.chart (Real.cos φ) η))
      (chosenLog 0 (-(F.chart (Real.cos φ) η)))=Targets.leadingPeriod F η n φ := by
  have hp : (2:ℝ)^(2-alpha n)=2*(2:ℝ)^(1-alpha n) := by
    rw [show 2-alpha n=1+(1-alpha n) by ring,Real.rpow_add (by norm_num),Real.rpow_one]
  unfold positiveLeading Targets.leadingPeriod Negative.modelScale
  simp only [hneg,ite_true,ite_eq_right (Nat.not_odd_iff_even.mpr he),hp]
  push_cast
  ring

theorem physical_selected_member {d : ℕ} (F : Collar.Family d) (hF : Collar.Admissible F)
    {η : Fin d→ℂ} (hη : η∈Collar.parameterSet F) {φ : ℝ} (hφ : 0<φ) (hπ : φ<Real.pi)
    (hb : Real.cos φ∈Icc F.a F.b) {m : ℕ} (hm : 0<m)
    (hp : exp (((m+1:ℕ):ℂ)*(φ:ℂ)*I)=1) (ho : F.negativeEndpoint=false ∨ Even (m+1)) :
    let k:=⌊alpha (m+1)⌋₊
    let ν:=(k:ℝ)+1-alpha (m+1)
    Tendsto (fun ε : ℝ=>((ε:ℂ)*I)^(ν:ℂ)*iteratedDeriv k (fun h=>Collar.coeff F (m+1) h η)
      ((Real.cos φ:ℂ)+(ε:ℂ)*I)) (𝓝[>] 0) (𝓝 (leadingPeriod F η (m+1) φ)) := by
  let b:ℂ:=Real.cos φ
  obtain ⟨_,_,_,_,⟨V,hV,hsub,hchart,_⟩,β,hβ,hmargin⟩:=hF
  have hv : (b,η)∈V:=hsub ⟨⟨_,hb,rfl⟩,subset_closure hη⟩
  let U:=(fun z : ℂ=>(z,η)) ⁻¹' V
  have hoU:IsOpen U := hV.preimage (continuous_id.prodMk continuous_const)
  have hB' : DifferentiableOn ℂ (fun z : ℂ=>F.chart z η) U := by
    intro z hz
    have hA : DifferentiableAt ℂ (fun q : ℂ×(Fin d→ℂ)=>F.chart q.1 q.2) (z,η) :=
      hchart.differentiableAt (hV.mem_nhds (show (z,η)∈V from hz))
    have he : DifferentiableAt ℂ (fun q : ℂ=>(q,η)) z :=
      differentiableAt_id.prodMk (differentiableAt_const η)
    exact (hA.comp z he).differentiableWithinAt
  have hB : AnalyticAt ℂ (fun z : ℂ=>F.chart z η) b := hB'.analyticOnNhd hoU b hv
  have hs:=hβ.trans_le (hmargin _ hb η hη)
  cases g:F.negativeEndpoint with
  | false =>
    have h:=positive_unrestricted_particle_limit hm hφ hπ hp F.logSheet hB
      (by simpa [g] using hs)
    dsimp only [b] at h
    rw [positive_leading_is_target F g] at h
    simpa only [Collar.coeff,g] using h
  | true =>
    have he:=ho.resolve_left (by simp [g])
    have h:=negative_even_particle_limit hm he hφ hπ hp F.logSheet hB
      (by simpa [g] using hs)
    dsimp only [b] at h
    rw [negative_even_leading_is_target F g η he] at h
    simpa only [Collar.coeff,g] using h

set_option backward.isDefEq.respectTransparency false in
theorem promote_selected_period {d : ℕ} (F : Collar.Family d) (hF : Collar.Admissible F)
    {K : Set (Fin d→ℂ)} (hK : IsCompact K) (hKP : K⊆Collar.parameterSet F)
    {b : ℝ} (hb : b∈Icc F.a F.b) (N : ℕ) (hN : 2≤N) (g : (Fin d→ℂ)→ℂ)
    (H : ∀ η∈K,let k:=⌊alpha N⌋₊;let v:=(k:ℝ)+1-alpha N
      Tendsto (fun ε : ℝ=>((ε:ℂ)*I)^(v:ℂ)*iteratedDeriv k (fun h=>Collar.coeff F N h η)
        ((b:ℂ)+(ε:ℂ)*I)) (𝓝[>] 0) (𝓝 (g η))) :
    let k:=⌊alpha N⌋₊
    let v:=(k:ℝ)+1-alpha N
    TendstoUniformlyOn (fun (ε : ℝ) η=>((ε:ℂ)*I)^(v:ℂ)*iteratedDeriv k (fun h=>Collar.coeff F N h η)
      ((b:ℂ)+(ε:ℂ)*I)) g (𝓝[>] 0) K := by
  cases N with
  | zero => omega
  | succ m => exact compact_physical_period_limit F hF hK hKP hb m (by omega) g H

set_option backward.isDefEq.respectTransparency false in
theorem manuscript_positive_even_periods : Targets.positiveAndEvenPeriods := by
  intro d F hF K hK hKP p r hp hop hr hrp odd hsign
  let φ:=2*Real.pi*r/p
  let n:=if odd then p else 2*p
  dsimp only
  intro hb
  have hN : 2≤n := by cases odd <;> simp [n] <;> have h:=hp.two_le <;> omega
  have hφ:=prime_angle_range hp.pos hr hrp
  have hdiv : p∣n := by cases odd <;> simp [n]
  have hres:=(prime_phase_resonance hp hr hrp n).mpr hdiv
  unfold Collar.exceptional at hres
  rw [Real.arccos_cos hφ.1.le hφ.2.le] at hres
  have hneg : F.negativeEndpoint=false ∨ Even n := by
    rcases hsign with h|h
    · exact Or.inl h
    · subst odd;exact Or.inr ⟨p,by simp [n,two_mul]⟩
  have hpoint : ∀ η∈K,let k:=⌊alpha n⌋₊;let v:=(k:ℝ)+1-alpha n
      Tendsto (fun ε : ℝ=>((ε:ℂ)*I)^(v:ℂ)*iteratedDeriv k (fun h=>Collar.coeff F n h η)
        ((Real.cos φ:ℂ)+(ε:ℂ)*I)) (𝓝[>] 0) (𝓝 (leadingPeriod F η n φ)) := by
    intro η hη
    generalize e : n=N at hN hres hneg ⊢
    cases N with
    | zero => omega
    | succ m => exact physical_selected_member F hF (hKP hη) hφ.1 hφ.2 hb (by omega) hres hneg
  refine ⟨fun η _=>leading_period_ne_zero F η (by omega : 0<n) hφ.1 hφ.2,?_,
    fun η hη j hj hjn hpar=>selected_lower_coefficients hF hp hop hr hrp odd hb (hKP hη) hj hjn hpar,
    parity_tail_bounded F hF hK hKP hN hb⟩
  change TendstoUniformlyOn (fun (ε : ℝ) η=>((ε:ℂ)*I)^((((⌊alpha n⌋₊:ℕ):ℝ)+1-alpha n:ℝ):ℂ)*
    iteratedDeriv ⌊alpha n⌋₊ (fun h=>Collar.coeff F n h η) ((Real.cos φ:ℂ)+(ε:ℂ)*I)) _ _ _ 
  exact promote_selected_period F hF hK hKP hb n hN (fun η=>leadingPeriod F η n φ) hpoint

end
end LinIsing.UISDC.Noncollinear
