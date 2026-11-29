import IsingCommon.UISDCNoncollinearFiniteTrace
import IsingCommon.UISDCNoncollinearSharpModuli

/-! On the closed band with the finitely many lower-order resonances
removed, add the actual finitely many analytic particle integrals to the
same parity tail that gives the closed upper-side derivatives. -/
noncomputable section
namespace LinIsing.UISDC.Noncollinear
open Set Filter Complex Metric
open scoped Topology BigOperators

theorem restrict_strip {a b y a' b' y' : ℝ} (ha : a≤a') (hb : b'≤b) (hy : y'≤y) :
    Collar.strip a' b' y'⊆Collar.strip a b y :=
  fun _ h=>⟨⟨ha.trans h.1.1,h.1.2.trans hb⟩,h.2.1,h.2.2.trans hy⟩

theorem kept_head_order {m N : ℕ} (h : Collar.keep (Collar.physicalParity m) (firstParity m) N=true) :
    0<N ∧ N%2=m%2 := by
  have H : firstParity m≤N ∧ ((N%2=1)↔m%2=1) := by
    simpa [Collar.keep,Collar.physicalParity] using h
  exact ⟨(parity_ids m).1.trans_le H.1,by omega⟩

theorem physical_full_head_trace {d : ℕ} (F : Collar.Family d) (hF : Collar.Admissible F)
    {K : Set (Fin d→ℂ)} (hK : IsCompact K) (hKP : K⊆Collar.parameterSet F)
    {m J : ℕ} (hm : 2≤m) (hj : 2*J<(m+2)^2-3) :
    ∃ y>0,∀ η∈K,∀ j≤J,∃ T : ℂ→ℂ,
      ContinuousOn T (Collar.strip F.a F.b y∩{z | Collar.headAllowed m z.re}) ∧
      EqOn T (iteratedDeriv j (fun z=>Collar.mixedTail F (firstParity m) z η))
        (Collar.inside F.a F.b y∩{z | Collar.headAllowed m z.re}) := by
  classical
  obtain ⟨a,ha,regular⟩:=physical_head_regular_region F hF
  obtain ⟨v,hv,_,_,_,tail⟩:=physical_tail_series F hF hK hKP hm hj
  obtain ⟨U,hU,hbase,inside⟩:=physical_interior_jets F hF
  obtain ⟨r,hr,hr1,R⟩:=common_thermal_rectangle hF hU hbase
  let y:=min a (min v (r/2))
  have ya : y≤a:=min_le_left _ _
  have yv : y≤v:=le_trans (min_le_right a _) (min_le_left _ _)
  have yr : y≤r/2:=le_trans (min_le_right a _) (min_le_right _ _)
  refine ⟨y,lt_min ha (lt_min hv (half_pos hr)),?_⟩
  intro η hη j hj'
  let E:=Collar.strip F.a F.b y∩{z | Collar.headAllowed m z.re}
  let f:=fun N (z : ℂ)=>if Collar.keep (Collar.physicalParity m) (firstParity m) N then
    iteratedDeriv j (headIntegral F η N) z else 0
  let H:=fun z : ℂ=>∑ N∈Finset.range (m+2),f N z
  let Q:=fun z : ℂ=>retainedTrace F (m+2) [] j (z,η)
  have hreg {N : ℕ} (hN : N∈Finset.range (m+2))
      (hmask : Collar.keep (Collar.physicalParity m) (firstParity m) N=true) {z : ℂ} (hz : z∈E) :=
    regular η (hKP hη) z (restrict_strip le_rfl le_rfl ya hz.1) N
      (Or.inr (hz.2 N (kept_head_order hmask).1
        (by have hlt:=Finset.mem_range.mp hN;have hpar:=(kept_head_order hmask).2;omega)
        (kept_head_order hmask).2))
  have hH : ContinuousOn H E := by
    apply continuousOn_finsetSum
    intro N hN
    by_cases hmask : Collar.keep (Collar.physicalParity m) (firstParity m) N
    · intro z hz
      simp only [f,ite_eq_left hmask]
      rw [iteratedDeriv_eq_iterate]
      exact ((hreg hN hmask hz).1.iterated_deriv j).continuousAt.continuousWithinAt
    · simpa only [f,ite_eq_right hmask] using (continuousOn_const (c:=(0:ℂ)) (s:=E))
  have htail:=tail [] j hj'
  have hQ : ContinuousOn Q E :=
    htail.1.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hz=>⟨restrict_strip le_rfl le_rfl yv hz.1,hη⟩)
  refine ⟨fun z=>H z+Q z,hH.add hQ,?_⟩
  intro z hz
  have hzE : z∈E:=⟨hz.1.1,hz.2⟩
  have b:=hz.1.1
  have hp : (z,η)∈U:=R η (subset_closure (hKP hη)) z
    ⟨⟨by linarith only [b.1.1,hr],by linarith only [b.1.2,hr]⟩,b.2.1,by linarith only [b.2.2,yr,hr]⟩
    z (mem_closedBall_self hr.le)
  have interior:=inside (z,η) hp hz.1.2 (by change z.im<1;linarith only [yr,b.2.2,hr1]) [] j
  change H z+Q z=Collar.mixedDerivative [] j (Collar.mixedTail F (firstParity m)) z η
  rw [←interior.2 (firstParity m) (parity_ids m).1]
  rw [finite_trace_sum F η m j z (htail.2.2.1 (z,η) ⟨restrict_strip le_rfl le_rfl yv hz.1.1,hη⟩)]
  congr 1
  apply Finset.sum_congr rfl
  intro N hN
  by_cases hmask : Collar.keep (Collar.physicalParity m) (firstParity m) N
  · simp only [f,ite_eq_left hmask]
    obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (kept_head_order hmask).1.ne'
    exact ((hreg hN hmask hzE).2 hz.1.2 (by omega)).iteratedDeriv_eq j |>.trans ((interior.1 k).tsum_eq).symm
  · simp only [f,ite_eq_right hmask]

end LinIsing.UISDC.Noncollinear
