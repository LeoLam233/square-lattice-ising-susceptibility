import IsingCommon.UISDCPositivePhysicalLower

/-! Restore the finitely many continued coefficients and the complete
tail on the same upper normal. All omitted terms have zero scaled limit. -/
namespace LinIsing.UISDC.Noncollinear
noncomputable section
open Asymptotics Set Filter Complex Negative Metric Targets IsingManuscript.UISDC
open scoped Topology BigOperators
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

theorem parity_tail_bounded_order {d : ℕ} (F : Collar.Family d) (hF : Collar.Admissible F)
    {K : Set (Fin d→ℂ)} (hK : IsCompact K) (hKP : K⊆Collar.parameterSet F)
    {n : ℕ} (hn : 2≤n) {b : ℝ} (hb : b∈Icc F.a F.b) (k : ℕ) (hk : 2*k<(n+2)^2-3) :
    ∃ C>(0:ℝ),∃ δ>(0:ℝ),∀ η∈K,∀ ε∈Ioo 0 δ,
      ‖iteratedDeriv k (fun h=>Collar.mixedTail F (n+2) h η) ((b:ℂ)+(ε:ℂ)*I)‖≤C := by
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

theorem complete_scaled_parity_order {d : ℕ} (F : Collar.Family d) (hF : Collar.Admissible F)
    {η : Fin d→ℂ} (hη : η∈Collar.parameterSet F) {b : ℝ} (hb : b∈Icc F.a F.b)
    {n : ℕ} (hn : 2≤n) (k : ℕ) (hk : 2*k<(n+2)^2-3) (v : ℝ) (hv : 0<v) (L : ℂ)
    (H : ∀ N,0<N→N<n→N%2=n%2→Collar.upperLocalHolomorphic (fun z=>Collar.coeff F N z η) b)
    (hnL : Tendsto (fun e : ℝ=>((e:ℂ)*I)^(v:ℂ)*iteratedDeriv k (fun z=>Collar.coeff F n z η) ((b:ℂ)+(e:ℂ)*I))
        (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun e : ℝ=>((e:ℂ)*I)^(v:ℂ)*iteratedDeriv k (fun z=>Collar.mixedTail F (firstParity n) z η)
      ((b:ℂ)+(e:ℂ)*I)) (𝓝[>] 0) (𝓝 L) := by
  classical
  let z:=fun e : ℝ=>(b:ℂ)+(e:ℂ)*I
  let w:=fun e : ℝ=>((e:ℂ)*I)^(v:ℂ)
  let A:=fun N e=>if Collar.keep (Collar.physicalParity n) (firstParity n) N then
    iteratedDeriv k (fun h=>Collar.coeff F N h η) (z e) else 0
  have hkeep : Collar.keep (Collar.physicalParity n) (firstParity n) n=true := by
    simp [Collar.keep,Collar.physicalParity,firstParity];split <;> omega
  have HN (N : ℕ) (hN : N∈Finset.range (n+2)) :
      Tendsto (fun e=>w e*A N e) (𝓝[>] (0:ℝ)) (𝓝 (if N=n then L else 0)) := by
    by_cases h : N=n
    · subst N
      simpa only [A,ite_eq_left hkeep,ite_true] using hnL
    by_cases hc : Collar.keep (Collar.physicalParity n) (firstParity n) N
    · obtain ⟨hpos,hpar⟩:=kept_head_order hc
      have hlt : N<n:=by have hb:=Finset.mem_range.mp hN;omega
      simpa only [A,ite_eq_left hc,ite_eq_right h] using regular_upper_term_vanish (H N hpos hlt hpar) k hv
    · simp only [A,ite_eq_right hc,mul_zero,ite_eq_right h];exact tendsto_const_nhds
  have hfinite:=tendsto_finsetSum _ HN
  have hsum : (∑ N∈Finset.range (n+2),if N=n then L else 0)=L := by simp
  rw [hsum] at hfinite
  obtain ⟨C,_,δ,hδ,Htail⟩:=parity_tail_bounded_order F hF isCompact_singleton (singleton_subset_iff.mpr hη) hn hb k hk
  have ht:=bounded_scaled_term hv hδ (fun e he=>Htail η (mem_singleton η) e he)
  have hlim:=hfinite.add ht
  rw [add_zero] at hlim
  apply hlim.congr'
  filter_upwards [physical_ray_head_tail F hF hη hb hn hk] with e he
  dsimp only at he
  rw [he,mul_add,Finset.mul_sum]

theorem selected_positive_lower_scale {d : ℕ} (F : Collar.Family d) (hF : Collar.Admissible F)
    (g : F.negativeEndpoint=false) {η : Fin d→ℂ} (hη : η∈Collar.parameterSet F)
    {φ : ℝ} (hφ : 0<φ) (hπ : φ<Real.pi) (hb : Real.cos φ∈Icc F.a F.b)
    {m : ℕ} (hm : 0<m) (hp : exp (((m+1:ℕ):ℂ)*(φ:ℂ)*I)=1) :
    let k:=⌊alpha (m+1)⌋₊
    let v:=(k:ℝ)+1-alpha (m+1)
    ∀ j : ℕ,j<k → Tendsto (fun e : ℝ=>((e:ℂ)*I)^(v:ℂ)*
      iteratedDeriv j (fun z=>Collar.coeff F (m+1) z η) ((Real.cos φ:ℂ)+(e:ℂ)*I)) (𝓝[>] 0) (𝓝 0) := by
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
  let k:=⌊alpha (m+1)⌋₊
  let v:ℝ:=(k:ℝ)+1-alpha (m+1)
  have hv : 0<v := sub_pos.mpr (Nat.lt_floor_add_one _)
  dsimp only
  intro j hj
  have H:=positive_particle_lower_orders hm hφ hπ hp F.logSheet hB (by simpa [g] using hs) j hj
  let f:=fun e : ℝ=>iteratedDeriv j (fun z=>Collar.coeff F (m+1) z η) (b+(e:ℂ)*I)
  have Hb : f=O[𝓝[>] 0] (fun e : ℝ=>if v=1 then 1+|Real.log e| else (1:ℝ)) := by
    apply (show f=O[𝓝[>] 0] (fun e : ℝ=>if v=1 ∧ j+1=k then 1+|Real.log e| else (1:ℝ)) by
      simpa only [f,Collar.coeff,g] using H).trans
    apply isBigO_of_le
    intro e
    by_cases h : v=1
    · by_cases h' : j+1=k
      · simp [h,h']
      · simp only [h,h',and_false,ite_false,ite_true,norm_one]
        rw [Real.norm_of_nonneg (by positivity : 0≤1+|Real.log e|)];linarith [abs_nonneg (Real.log e)]
    · simp [h]
  have hscale : (fun e : ℝ=>((e^v:ℝ):ℂ))=O[𝓝[>] 0] (fun e : ℝ=>e^v) :=
    isBigO_of_le _ (fun e=>by rw [Complex.norm_real])
  have hzero:=((hscale.mul Hb).trans_tendsto (ray_log_bound_vanish hv)).const_mul (I^(v:ℂ))
  simp only [mul_zero] at hzero
  apply hzero.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with e he
  rw [radial_cpow_factor he];dsimp only [f];ring

end
end LinIsing.UISDC.Noncollinear
