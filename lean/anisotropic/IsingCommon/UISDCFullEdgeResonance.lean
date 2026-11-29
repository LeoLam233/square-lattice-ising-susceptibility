import IsingCommon.UISDCManuscriptPhysicalPeriods

/-! Restore the finitely many continued coefficients and the complete
tail on the same upper normal. All omitted terms have zero scaled limit. -/
namespace LinIsing.UISDC.Noncollinear
noncomputable section
open Set Filter Complex Negative Metric Targets IsingManuscript.UISDC
open scoped Topology BigOperators
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

theorem physical_ray_tendsto (b : ℝ) :
    Tendsto (fun e : ℝ=>(b:ℂ)+(e:ℂ)*I) (𝓝[>] 0) (𝓝 (b:ℂ)) := by
  simpa using ((show ContinuousAt (fun e : ℝ=>(b:ℂ)+(e:ℂ)*I) 0 by fun_prop).tendsto.mono_left nhdsWithin_le_nhds)

theorem regular_upper_term_vanish {b : ℝ} {f : ℂ→ℂ} (H : Collar.upperLocalHolomorphic f b)
    (k : ℕ) {v : ℝ} (hv : 0<v) :
    Tendsto (fun e : ℝ=>((e:ℂ)*I)^(v:ℂ)*iteratedDeriv k f ((b:ℂ)+(e:ℂ)*I)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨U,hU,hb,g,hg,heq⟩:=H
  have ha:=hg.analyticAt (hU.mem_nhds hb)
  apply (regular_scaled_jet_vanish ha k hv).congr'
  filter_upwards [(physical_ray_tendsto b).eventually (hU.mem_nhds hb),
    self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with e h he
  have hp : ((b:ℂ)+(e:ℂ)*I).im>0:=by simpa using he
  have hw : U∩{z : ℂ | 0<z.im}∈𝓝 ((b:ℂ)+(e:ℂ)*I) :=
    (hU.inter (isOpen_lt continuous_const continuous_im)).mem_nhds ⟨h,hp⟩
  have heq' : g=ᶠ[𝓝 ((b:ℂ)+(e:ℂ)*I)] f := Filter.eventually_of_mem hw (fun z hz=>heq hz)
  exact congrArg (((e:ℂ)*I)^(v:ℂ)*·) (heq'.iteratedDeriv_eq k)

theorem bounded_scaled_term {f : ℝ→ℂ} {v C δ : ℝ} (hv : 0<v) (hδ : 0<δ)
    (hC : ∀ e∈Ioo 0 δ,‖f e‖≤C) :
    Tendsto (fun e : ℝ=>((e:ℂ)*I)^(v:ℂ)*f e) (𝓝[>] 0) (𝓝 0) := by
  have hr : Tendsto (fun e : ℝ=>e^v) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero hv
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hbound : Tendsto (fun e : ℝ=>e^v*(‖I^(v:ℂ)‖*C)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using (hr.mul_const (‖I^(v:ℂ)‖*C))
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) _ hbound
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with e he hed
  rw [radial_cpow_factor he,norm_mul,norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg he.le _),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC e ⟨he,hed⟩) (norm_nonneg _)) (Real.rpow_nonneg he.le _)

theorem physical_ray_head_tail {d : ℕ} (F : Collar.Family d) (hF : Collar.Admissible F)
    {η : Fin d→ℂ} (hη : η∈Collar.parameterSet F) {b : ℝ} (hb : b∈Icc F.a F.b)
    {m j : ℕ} (hm : 2≤m) (hj : 2*j<(m+2)^2-3) :
    ∀ᶠ e : ℝ in 𝓝[>] 0,let z:=(b:ℂ)+(e:ℂ)*I
      iteratedDeriv j (fun h=>Collar.mixedTail F (firstParity m) h η) z=
        (∑ N∈Finset.range (m+2),if Collar.keep (Collar.physicalParity m) (firstParity m) N then
          iteratedDeriv j (fun h=>Collar.coeff F N h η) z else 0)+iteratedDeriv j (fun h=>Collar.mixedTail F (m+2) h η) z := by
  classical
  obtain ⟨y,hy,_,_,_,tail⟩:=physical_tail_series F hF isCompact_singleton (singleton_subset_iff.mpr hη) hm hj
  obtain ⟨U,hU,hbase,inside⟩:=physical_interior_jets F hF
  have hu : ((b:ℂ),η)∈U:=hbase ⟨⟨b,hb,rfl⟩,subset_closure hη⟩
  have hnear:=((physical_ray_tendsto b).prodMk_nhds (tendsto_const_nhds (x:=η))).eventually (hU.mem_nhds hu)
  have htail:=tail [] j le_rfl
  filter_upwards [hnear,self_mem_nhdsWithin (s:=Ioi (0:ℝ)),nhdsWithin_le_nhds (Iio_mem_nhds hy),
    nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one : (0:ℝ)<1))] with e he hep hey he1
  let z:=(b:ℂ)+(e:ℂ)*I
  have im : z.im=e:=by simp [z]
  have re : z.re=b:=by simp [z]
  have hz : z∈Collar.strip F.a F.b y:=⟨re ▸ hb,im ▸ hep.le,im ▸ hey.le⟩
  have J:=inside (z,η) he (im ▸ hep) (im ▸ he1) [] j
  change Collar.mixedDerivative [] j (Collar.mixedTail F (firstParity m)) z η=_
  rw [←J.2 (firstParity m) (parity_ids m).1,finite_trace_sum F η m j z (htail.2.2.1 (z,η) ⟨hz,mem_singleton η⟩),
    J.2 (m+2) (by omega)]
  congr 1
  apply Finset.sum_congr rfl
  intro N _
  by_cases hm : Collar.keep (Collar.physicalParity m) (firstParity m) N
  · simp only [ite_eq_left hm]
    obtain ⟨l,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (kept_head_order hm).1.ne'
    exact (J.1 l).tsum_eq
  · simp only [ite_eq_right hm]

theorem complete_scaled_parity_limit {d : ℕ} (F : Collar.Family d) (hF : Collar.Admissible F)
    {η : Fin d→ℂ} (hη : η∈Collar.parameterSet F) {b : ℝ} (hb : b∈Icc F.a F.b)
    {n : ℕ} (hn : 2≤n) (L : ℂ)
    (H : ∀ N,0<N→N<n→N%2=n%2→Collar.upperLocalHolomorphic (fun z=>Collar.coeff F N z η) b)
    (hnL : let k:=⌊alpha n⌋₊;let v:=(k:ℝ)+1-alpha n
      Tendsto (fun e : ℝ=>((e:ℂ)*I)^(v:ℂ)*iteratedDeriv k (fun z=>Collar.coeff F n z η) ((b:ℂ)+(e:ℂ)*I))
        (𝓝[>] 0) (𝓝 L)) :
    let k:=⌊alpha n⌋₊
    let v:=(k:ℝ)+1-alpha n
    Tendsto (fun e : ℝ=>((e:ℂ)*I)^(v:ℂ)*iteratedDeriv k (fun z=>Collar.mixedTail F (firstParity n) z η)
      ((b:ℂ)+(e:ℂ)*I)) (𝓝[>] 0) (𝓝 L) := by
  classical
  let k:=⌊alpha n⌋₊
  let v:=(k:ℝ)+1-alpha n
  let z:=fun e : ℝ=>(b:ℂ)+(e:ℂ)*I
  let w:=fun e : ℝ=>((e:ℂ)*I)^(v:ℂ)
  let A:=fun N e=>if Collar.keep (Collar.physicalParity n) (firstParity n) N then
    iteratedDeriv k (fun h=>Collar.coeff F N h η) (z e) else 0
  have hv : 0<v:=sub_pos.mpr (Nat.lt_floor_add_one _)
  have hk : 2*k<(n+2)^2-3 := by dsimp only [k];rw [physical_floor_order (by omega : 0<n)];exact radialOrder_admissible_in_higher_tail hn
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
  obtain ⟨C,_,δ,hδ,Htail⟩:=parity_tail_bounded F hF isCompact_singleton (singleton_subset_iff.mpr hη) hn hb
  have ht:=bounded_scaled_term hv hδ (fun e he=>Htail η (mem_singleton η) e he)
  have hlim:=hfinite.add ht
  rw [add_zero] at hlim
  apply hlim.congr'
  filter_upwards [physical_ray_head_tail F hF hη hb hn hk] with e he
  dsimp only at he
  rw [he,mul_add,Finset.mul_sum]

end
end LinIsing.UISDC.Noncollinear
