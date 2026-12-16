import IsingCommon.StateMixture

/-! At a positive critical coupling the plus magnetization is zero, by finite GKS and approach from LT. No critical form-factor identity is assumed. -/

namespace LinIsing.UISDC.RealSpin.Equality
noncomputable section
open RealPlane BoundaryJets.Physical Graph Two Gibbs Filter External MeasureTheory Edges
open scoped BigOperators Topology
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

open Plus Set
variable {x y z : ℝ}

theorem mean_as_avg (x y : ℝ) (n : ℕ) :
    External.plusMean x y n =
      avg (energy (squareBox n) top x y) (site (squareBox n) top 0) := by
  change plusCoordinate x y (squareBox n) 0=_
  rw [←extMean_spin,←exposed_eq,exposed]
  apply congrArg (avg _)
  funext σ
  rw [restrictF,plus_splice,site_top]

theorem mean_order (hx : 0≤x) (hy : 0≤y) (hxz : x≤z) (n : ℕ) :
    External.plusMean x y n ≤ External.plusMean z y n := by
  rw [mean_as_avg,mean_as_avg]
  apply avg_mono_sub
  · exact energy_coupled hx hy _ top
  · exact site_self 0 _
  convert (Positive.const (sub_nonneg.mpr hxz)).mul
    (show Positive (strand (squareBox n) top east) from strand_coupled top east) using 1
  funext σ
  unfold energy
  ring

theorem realP_mono (hy : 0<y) (hxz : x<z) : realP x y<realP z y :=
  mul_lt_mul_of_pos_right (Real.sinh_strictMono (by linarith))
    (Real.sinh_pos_iff.mpr (by linarith))

theorem magnet_limit (hc : realP x y=1) :
    Tendsto (fun z=>magnet .low z y) (𝓝[>] x) (𝓝 0) := by
  have hp : ContinuousAt (fun z=>realP z y) x := by unfold realP;fun_prop
  have he : realP x y^2 ≠ 0 := by rw [hc];norm_num
  have h : ContinuousAt (fun z=>magnet .low z y) x := by
    change ContinuousAt (fun z=>Real.sqrt ((1-(realP z y ^ 2)⁻¹)^(1/4:ℝ))) x
    exact ((continuousAt_const.sub ((hp.pow 2).inv₀ he)).rpow_const
      (.inr (by norm_num : (0:ℝ)≤1/4))).sqrt
  have hz : magnet .low x y=0 := by
    simp only [magnet,realSquaredMagnetization,hc,one_pow,inv_one,sub_self]
    rw [Real.zero_rpow (by norm_num : (1/4:ℝ)≠0),Real.sqrt_zero]
  simpa only [hz] using h.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi x))

theorem critical_zero (hx : 0<x) (hy : 0<y) (hc : realP x y=1) :
    Tendsto (External.plusMean x y) atTop (𝓝 0) := by
  obtain ⟨m,hm,ht⟩:=plus_mean_limit hx.le hy.le
  have h : m≤0 := by
    apply ge_of_tendsto (magnet_limit hc)
    filter_upwards [self_mem_nhdsWithin] with z hz
    have g : realPhase .low z y := ⟨hx.trans hz,hy,hc.symm.trans_lt (realP_mono hy hz)⟩
    exact le_of_tendsto_of_tendsto ht (plus_order g)
      (Eventually.of_forall (mean_order hx.le hy.le (show x<z from hz).le))
  rwa [le_antisymm h hm] at ht

theorem critical_unique (hx : 0<x) (hy : 0<y) (hc : realP x y=1) :
    ∃! μ : Measure Configuration, IsProbabilityMeasure μ ∧ zeroFieldDLR x y μ := by
  obtain ⟨μ,hμ,_⟩:=state_and_cluster hx.le hy.le
  exact ⟨μ,⟨hμ.1,hμ.2.2⟩,fun ν hν=>zero_magnetization_unique x y hx.le hy.le
    (critical_zero hx hy hc) ν μ hν.1 hμ.1 hν.2 hμ.2.2⟩

end
end LinIsing.UISDC.RealSpin.Equality

