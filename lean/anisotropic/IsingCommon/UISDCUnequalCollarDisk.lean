import IsingCommon.UISDCEqualProofArcCore
import IsingCommon.UISDCNoncollinearBudget
import IsingCommon.UISDCLocalFiniteHeadEvents

/-! Lines 1296–1308, 2796–2801. The same cutoff and same real window
supply the actual complete physical parity sum through every prescribed
finite order. Remove the finitely many lower-particle phases. -/
namespace LinIsing.UISDC.FixedJets
noncomputable section
open Set Filter Complex Metric
open scoped Topology

theorem prime_head_allowed {m p k : ℕ} (hp : p.Prime) (hmp : m<p)
    (hk : 0<k) (hkp : 2*k<p) : Collar.headAllowed m (Real.cos (2*Real.pi*k/p)) := by
  intro N hN hNm _ hbad
  exact Nat.not_dvd_of_pos_of_lt hN (hNm.trans_lt hmp)
    ((Noncollinear.prime_phase_resonance hp hk hkp N).mp hbad)

theorem full_angular_jet_disk {d : ℕ} (F : Collar.Family d) (hF : Collar.Admissible F)
    {η : Fin d→ℂ} (hη : η∈Collar.parameterSet F) {m r : ℕ} (hm : 2≤m)
    (hbudget : 2*r<(m+2)^2-3) {b : ℝ} (hb : b∈Ioo F.a F.b)
    (hgood : Collar.headAllowed m b) :
    ∃ ρ>0,∀ j≤r,∃ T : ℂ→ℂ,ContinuousOn T (ball (b:ℂ) ρ∩{z | 0≤z.im}) ∧
      EqOn T (iteratedDeriv j (fun z=>Collar.mixedTail F (if m%2=1 then 1 else 2) z η))
        (ball (b:ℂ) ρ∩ISO.openUpper) := by
  obtain ⟨y,hy,_,_,_,_,_,_,_,_,_,full,_⟩ := Noncollinear.manuscript_noncollinear_budget d F hF
    {η} isCompact_singleton (singleton_subset_iff.mpr hη) m r hm hbudget
  obtain ⟨R,hR,hstrip⟩ := Radial.Chart.disk_in_closed_energy_strip hb.1 hb.2 hy
  let E := {x : ℝ | x∈Icc (-1:ℝ) 1 ∧ ¬Collar.headAllowed m x}
  have hE : IsClosed E := (Collar.excluded_head_finite m).isClosed
  have hn : b∈Eᶜ := fun h=>h.2 hgood
  have havoid : ∀ᶠ z : ℂ in 𝓝 (b:ℂ),z.re∈Eᶜ :=
    continuous_re.continuousAt (hE.isOpen_compl.mem_nhds hn)
  obtain ⟨R',hR',havoid⟩:=Metric.eventually_nhds_iff.mp havoid
  let a:=min R R'
  have hband {z : ℂ} (hz : z∈ball (b:ℂ) a∩{z | 0≤z.im}) :
      z∈Collar.strip F.a F.b y∩{z | Collar.headAllowed m z.re} := by
    have h₁:=hstrip ⟨ball_subset_ball (min_le_left _ _) hz.1,hz.2⟩
    refine ⟨h₁,fun N hN hNm hp he=>?_⟩
    apply havoid (hz.1.trans_le (min_le_right _ _))
    exact ⟨⟨hF.1.le.trans h₁.1.1,h₁.1.2.trans hF.2.2.1.le⟩,fun h=>h N hN hNm hp he⟩
  refine ⟨a,lt_min hR hR',?_⟩
  intro j hj
  obtain ⟨T,hT,hEq⟩:=full η (mem_singleton _) j hj
  refine ⟨T,hT.mono (fun _ hz=>hband hz),?_⟩
  rintro z ⟨hz,hi⟩
  have hh:=hband ⟨hz,show 0≤z.im from hi.le⟩
  exact hEq ⟨⟨hh.1,hi⟩,hh.2⟩

end
end LinIsing.UISDC.FixedJets
