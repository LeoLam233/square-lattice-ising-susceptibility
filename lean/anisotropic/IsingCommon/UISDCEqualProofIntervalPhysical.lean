import IsingCommon.UISDCEqualProofIntervalTrace
import IsingCommon.UISDCEqualProofSharpManuscript
import IsingCommon.UISDCEqualProofPhysicalSeed

/-! UISDC 1631–1657. On every compact part of the physical inverse
image of a shorter collar, the actual coordinate and the two physical
multipliers take the original energy traces to the true complex jets,
with a uniform two-point Lipschitz estimate on the closed set. -/
namespace LinIsing.UISDC.Radial.Chart
noncomputable section
open Set Filter Complex Metric ISO EqualRatio
open IsingManuscript.UISDC
open scoped Topology BigOperators NNReal
set_option maxHeartbeats 1200000

theorem compact_analytic_lipschitz {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] {K : Set X} (hK : IsCompact K) {u : X→Z}
    (h : AnalyticOnNhd ℂ u K) : ∃ L : ℝ≥0,LipschitzOnWith L u K := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
  intro x hx
  obtain ⟨L,U,hU,hL⟩:=(h x hx).hasStrictFDerivAt.exists_lipschitzOnWith
  exact ⟨L,U,mem_nhdsWithin_of_mem_nhds hU,hL⟩

theorem compact_product_lipschitz {X : Type*} [PseudoMetricSpace X] {K : Set X} (hK : IsCompact K)
    {f g : X→ℂ} {L M : ℝ≥0} (hf : LipschitzOnWith L f K) (hg : LipschitzOnWith M g K) :
    ∃ C : ℝ≥0,LipschitzOnWith C (fun x => f x*g x) K := by
  let u:=fun x => (f x,g x)
  have hu:=hf.prodMk hg
  obtain ⟨C,hC⟩:=compact_analytic_lipschitz (hK.image_of_continuousOn hu.continuousOn)
    (u:=fun v : ℂ × ℂ => v.1*v.2) (fun _ _ => analyticAt_fst.mul analyticAt_snd)
  exact ⟨_,hC.comp hu (mapsTo_image u K)⟩

theorem compact_sum_lipschitz {X : Type*} [PseudoMetricSpace X] {K : Set X}
    {f : ℕ→X→ℂ} (N : Finset ℕ) (H : ∀ i∈N,∃ C : ℝ≥0,LipschitzOnWith C (f i) K) :
    ∃ C : ℝ≥0,LipschitzOnWith C (fun x => ∑ i∈N,f i x) K := by
  classical
  induction N using Finset.induction_on with
  | empty => exact ⟨0,by simpa only [Finset.sum_empty] using (LipschitzWith.const (0:ℂ) (α:=X)).lipschitzOnWith (s:=K)⟩
  | @insert i N hi ih =>
    obtain ⟨L,hL⟩:=H i (Finset.mem_insert_self _ _)
    obtain ⟨M,hM⟩:=ih (fun j hj => H j (Finset.mem_insert_of_mem hj))
    exact ⟨_,by simpa only [Finset.sum_insert hi] using hL.add hM⟩

def exteriorCollar (a b Y : ℝ) : Set ℂ := {z | 1≤‖z‖ ∧ energy z∈Collar.strip a b Y}

theorem on_physical_collar {z : ℂ} {a b Y : ℝ} (hi : (0<a ∧ b<2) ∨ (-2<a ∧ b<0))
    (hz : z∈exteriorCollar a b Y) :
    AnalyticAt ℂ energy z ∧ deriv energy z≠0 ∧
    AnalyticAt ℂ (pFactor true) z ∧ AnalyticAt ℂ (pFactor false) z := by
  have hn : z≠0:=norm_pos_iff.mp (zero_lt_one.trans_le hz.1)
  rcases eq_or_lt_of_le hz.1 with hunit|hlarge
  · have hu:=energy_on_unit hunit.symm
    have he : energy z=(((energy z).re:ℝ):ℂ):=by rw [hu];simp
    have hOff : offUnitAxes z := by
      rcases hi with hi|hi
      · exact inverse_off_axes_from_energy (hi.1.trans_le hz.2.1.1) (hz.2.1.2.trans_lt hi.2) hunit.symm he
      · have hneg : energy (-z)=(-((energy z).re):ℝ):=by rw [energy,inv_neg,←neg_add,←energy,he];simp
        have hh:=inverse_off_axes_from_energy (by linarith [hz.2.1.2,hi.2] : 0< -(energy z).re)
          (by linarith [hz.2.1.1,hi.1]) ((norm_neg _).trans hunit.symm) hneg
        exact ⟨hunit.symm,by intro hc;apply hh.2;calc (-z)^4=z^4 := by ring
                                  _=1 := hc⟩
    exact ⟨(energy_derivative_nonzero hOff).1,(energy_derivative_nonzero hOff).2,
      multiplier_analytic _ (physical_prefactor_unit .low hOff).1,multiplier_analytic _ (physical_prefactor_unit .low hOff).1⟩
  · have hA : AnalyticAt ℂ energy z:=analyticAt_id.add (analyticAt_id.inv hn)
    have hD : HasDerivAt energy (1-1/z^2) z:=by
      simpa only [energy,Pi.add_apply,Pi.inv_apply,id_eq,neg_div,sub_eq_add_neg] using!
        (hasDerivAt_id z).add ((hasDerivAt_id z).inv hn)
    have hne : deriv energy z≠0:=by
      rw [hD.deriv]
      intro h
      have hs : z^2=1:=by field_simp [hn] at h;linear_combination h
      have hsq := congrArg norm hs
      rw [norm_pow,norm_one] at hsq
      nlinarith
    have hA' := physical_prefactor_analytic_domain .low hlarge hn
    exact ⟨hA,hne,multiplier_analytic _ hA',multiplier_analytic _ hA'⟩

theorem plus_exterior_sum_jet {high : Bool} {z : ℂ} (hz : 0<(energy z).im) (hn : z≠0) (j : ℕ) :
    iteratedDeriv j (exteriorPhysical high) z=
      iteratedDeriv j (fun w => pFactor high w*fullEnergy (physicalPhase high) .plus (energy w)) z := by
  have hc : ContinuousAt energy z:=(analyticAt_id.add (analyticAt_id.inv hn) : AnalyticAt ℂ energy z).continuousAt
  apply Filter.EventuallyEq.iteratedDeriv_eq
  filter_upwards [(continuous_im.continuousAt.comp hc) (Ioi_mem_nhds hz)] with w hw
  unfold exteriorPhysical fullEnergy
  apply congrArg (fun v : ℂ => pFactor high w*v)
  apply tsum_congr
  intro i
  exact (signed_common_coefficient (Or.inl (show 0<(energy w).im from hw).ne') _ false).trans (by rw [same_parity_number];rfl)

theorem manuscript_physical_interval (high neg : Bool) {m r : ℕ} (hm : 2≤m)
    (hpar : m%2=1 ↔ high=true) (hr : 2*(r+1)<(m+2)^2-3) {a b : ℝ} (hab : a≤b)
    (hi : (0<a ∧ b<2) ∨ (-2<a ∧ b<0))
    (he : ∀ x∈Icc a b,∀ i,particleNumber (physicalPhase high) i≤m → signedHeadAvoids neg (particleNumber (physicalPhase high) i) x) :
    ∃ Y>0,∃ T : ℕ→ℂ→ℂ,(∀ z∈exteriorCollar a b Y,deriv energy z≠0) ∧
      (∀ j≤r+1,ContinuousOn (T j) (exteriorCollar a b Y) ∧
        ∀ z∈exteriorCollar a b Y,0<(energy z).im →
          T j z=iteratedDeriv j (fun w => pFactor high w*fullEnergy (physicalPhase high) (momentumCharacter neg) (energy w)) z ∧
          (neg=false → T j z=iteratedDeriv j (exteriorPhysical high) z)) ∧
      ∀ j≤r,∀ Y'<Y,∀ K⊆exteriorCollar a b Y',IsCompact K → ∃ C : ℝ≥0,LipschitzOnWith C (T j) K := by
  obtain ⟨Y,hY,J,H,HR⟩:=manuscript_interval_traces high neg hm hpar hr hab hi he
  let a' := pFactor high
  let B:=fun j i => chainCoefficient a' energy j i
  let T:=fun j z => ∑ i∈Finset.range (j+1),B j i z*J i (energy z)
  have hP (z : ℂ) (hz : z∈exteriorCollar a b Y) : AnalyticAt ℂ a' z:=by
    rcases high with _|_ <;> first | exact (on_physical_collar hi hz).2.2.2 | exact (on_physical_collar hi hz).2.2.1
  have hE (z : ℂ) (hz : z∈exteriorCollar a b Y) := (on_physical_collar hi hz).1
  have hB (j i) (z : ℂ) (hz : z∈exteriorCollar a b Y) := chain_coefficient_analytic (hP z hz) (hE z hz) j i
  refine ⟨Y,hY,T,fun _ hz => (on_physical_collar hi hz).2.1,?_,?_⟩
  · intro j hj
    constructor
    · apply continuousOn_finsetSum
      intro i hi'
      exact (show ContinuousOn (B j i) (exteriorCollar a b Y) from fun z hz => (hB j i z hz).continuousAt.continuousWithinAt).mul
        ((H i ((Nat.le_of_lt_succ (Finset.mem_range.mp hi')).trans hj)).1.comp (fun z hz => (hE z hz).continuousAt.continuousWithinAt) (fun _ hz => hz.2))
    · intro z hz hI
      have e : T j z=iteratedDeriv j (fun w => a' w*fullEnergy (physicalPhase high) (momentumCharacter neg) (energy w)) z:=by
        rw [analytic_product_chain_jet a' energy _ j (hP _ hz) (hE z hz) (fullEnergy_analytic _ _ _ (Or.inl hI.ne'))]
        apply Finset.sum_congr rfl
        intro i hidx
        exact congrArg (_*·) ((H i ((Nat.le_of_lt_succ (Finset.mem_range.mp hidx)).trans hj)).2 ⟨hz.2,hI⟩)
      refine ⟨e,?_⟩
      rintro rfl
      exact e.trans (plus_exterior_sum_jet hI (norm_pos_iff.mp (zero_lt_one.trans_le hz.1)) j).symm
  · intro j hj Y' hY' K hK hc
    have hsub (z) (hz : z∈K) : z∈exteriorCollar a b Y:=⟨(hK hz).1,strip_mono le_rfl le_rfl hY'.le (hK hz).2⟩
    obtain ⟨L,hL⟩:=compact_analytic_lipschitz hc (fun z hz => hE z (hsub z hz))
    apply compact_sum_lipschitz
    intro i hi'
    have hIdx : i≤r := (Nat.le_of_lt_succ (Finset.mem_range.mp hi')).trans hj
    obtain ⟨M,hM₀,hM⟩:=(HR i hIdx).2.2 Y' hY'
    have hJL : LipschitzOnWith ⟨M,hM₀.le⟩ (J i) (Collar.strip a b Y'):=lipschitzOnWith_iff_norm_sub_le.mpr hM
    obtain ⟨Q,hQ⟩:=compact_analytic_lipschitz hc (fun z hz => hB j i z (hsub z hz))
    exact compact_product_lipschitz hc hQ (hJL.comp hL (fun _ hz => (hK hz).2))

end
end LinIsing.UISDC.Radial.Chart
