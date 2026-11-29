import IsingCommon.UISDCSpectrumSet
import IsingCommon.UISDCSpectrumGridIndices
import IsingCommon.UISDCSpectrumUniformRouche

/-! UISDC 801–811. Prime finite-volume approximants and Rouché's small-circle
argument, with the affine equation at the limiting point deleted. -/
noncomputable section
namespace LinIsing.UISDC.SliceSpectrum
open Set Filter
open scoped Topology

def finiteVolumeZeros (r : ℝ) (d : ℕ) : Set ℂ :=
  {t | ∃ uv ∈ gridParameters d, equation r uv t = 0}

private theorem off_equation_exists (r : ℝ) (t : ℂ) :
    ∃ xy ∈ cosineSquare, equation r xy t ≠ 0 := by
  by_contra! h
  let K := slice r t
  have h00 := h (0,0) (by norm_num [cosineSquare])
  have h10 := h (1,0) (by norm_num [cosineSquare])
  have h01 := h (0,1) (by norm_num [cosineSquare])
  have ha : A K = 0 := by simpa [equation, K] using h00
  have hs : S K = 0 := by simpa [equation, ← show K = slice r t from rfl, ha] using h10
  have ht : T K = 0 := by simpa [equation, ← show K = slice r t from rfl, ha] using h01
  have hc := corner_identity K 1 (by norm_num)
  simp [p, ha, hs, ht] at hc

private theorem segment_in_unit_interval {a b u : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1)
    (hb : b ∈ Icc (-1 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    (1-u)*a+u*b ∈ Icc (-1 : ℝ) 1 := by
  have h := convex_Icc (-1 : ℝ) 1 ha hb (sub_nonneg.mpr hu.2) hu.1
    (show 1-u+u=1 by ring)
  exact h

/-- In the actual cosine-parameter square, the approximating pairs can
also avoid the original point's entire affine representing line. -/
private theorem punctured_grid_parameters {r : ℝ} {t : ℂ} {ab : ℝ × ℝ}
    (hab : ab ∈ cosineSquare) (hzero : equation r ab t = 0)
    {d : ℕ} (hd : 0 < d) {V : Set (ℝ × ℝ)} (hV : V ∈ 𝓝 ab) :
    ∃ xy ∈ gridParameters d, xy ∈ V ∧ equation r xy t ≠ 0 := by
  obtain ⟨cd,hcd,hne⟩ := off_equation_exists r t
  let path : ℝ → ℝ × ℝ := fun u => ((1-u)*ab.1+u*cd.1, (1-u)*ab.2+u*cd.2)
  have hlim : Tendsto path (𝓝[>] (0 : ℝ)) (𝓝 ab) := by
    have hc : Continuous path := by dsimp [path]; fun_prop
    simpa [path] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨W,hWV,hW,hbase⟩ := mem_nhds_iff.mp hV
  have hsmall : ∀ᶠ u : ℝ in 𝓝[>] 0, u < 1 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ)<1)).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u := self_mem_nhdsWithin
  have hin : ∀ᶠ u : ℝ in 𝓝[>] 0, path u ∈ W := hlim (hW.mem_nhds hbase)
  obtain ⟨u,hu₀,hu₁,huW⟩ := (hpos.and (hsmall.and hin)).exists
  have hu : u ∈ Icc (0 : ℝ) 1 := ⟨hu₀.le,hu₁.le⟩
  have hp : path u ∈ cosineSquare :=
    ⟨segment_in_unit_interval hab.1 hcd.1 hu,segment_in_unit_interval hab.2 hcd.2 hu⟩
  have heq : equation r (path u) t = (1-(u:ℂ))*equation r ab t + (u:ℂ)*equation r cd t := by
    unfold equation path
    push_cast
    ring
  have hu' : (u:ℂ) ≠ 0 := by exact_mod_cast hu₀.ne'
  have hoff : equation r (path u) t ≠ 0 := by
    simpa [heq,hzero] using mul_ne_zero hu' hne
  have hOpen : IsOpen {xy : ℝ×ℝ | equation r xy t ≠ 0} :=
    isOpen_ne.preimage ((equation_continuous r).comp (continuous_id.prodMk continuous_const))
  obtain ⟨xy,hxy,hgrid⟩ := mem_closure_iff.mp (literal_grid_dense hd hp) _ (hW.inter hOpen) ⟨huW,hoff⟩
  exact ⟨xy,hgrid,hWV hxy.1,hxy.2⟩

/-- Zeros of the two-cosine entire functions accumulate at every spectral
point; the implementing pair is off the affine equation at that point. -/
theorem finiteVolumeZeros_near {r : ℝ} {d : ℕ} (hd : 0 < d) {t : ℂ}
    (ht : t ∈ locus r) {U : Set ℂ} (hU : U ∈ 𝓝 t) :
    ∃ z ∈ U, z ≠ t ∧ ∃ xy ∈ gridParameters d, equation r xy t ≠ 0 ∧ equation r xy z = 0 := by
  obtain ⟨a,ha,b,hb,he⟩ := ht
  have hf : equation r (a,b) t = 0 := (equation_eq_zero r _ t).mpr he
  have hr := physical_rouche_persistence hf hU
  obtain ⟨xy,hxy,hroot,hne⟩ := punctured_grid_parameters (show (a,b) ∈ cosineSquare from ⟨ha,hb⟩) hf hd hr
  obtain ⟨z,hz,hzero⟩ := hroot
  exact ⟨z,hz,fun e => hne (e ▸ hzero),xy,hxy,hne,hzero⟩

theorem finiteVolumeZeros_subset (r : ℝ) (d : ℕ) : finiteVolumeZeros r d ⊆ locus r := by
  rintro t ⟨xy,hxy,hzero⟩
  obtain ⟨ha,hb⟩ := gridParameters_subset_square d hxy
  exact ⟨xy.1,ha,xy.2,hb,(equation_eq_zero r xy t).mp hzero⟩

theorem prime_volume_closure (r : ℝ) {d : ℕ} (hd : 0 < d) :
    closure (finiteVolumeZeros r d) = locus r := by
  refine Subset.antisymm (closure_minimal (finiteVolumeZeros_subset r d) (locus_isClosed r)) ?_
  intro t ht
  apply mem_closure_iff_nhds.mpr
  intro U hU
  obtain ⟨z,hz,_,xy,hxy,_,hzero⟩ := finiteVolumeZeros_near hd ht hU
  exact ⟨z,hz,xy,hxy,hzero⟩

theorem odd_even_prime_volume_closures (r : ℝ) :
    closure (finiteVolumeZeros r 1) = locus r ∧ closure (finiteVolumeZeros r 2) = locus r :=
  ⟨prime_volume_closure r (by decide), prime_volume_closure r (by decide)⟩

theorem no_isolated_spectral_points (r : ℝ) {t : ℂ} (ht : t ∈ locus r) :
    t ∈ closure (locus r \ {t}) := by
  apply mem_closure_iff_nhds.mpr
  intro U hU
  obtain ⟨z,hz,hne,xy,hxy,_,hzero⟩ := finiteVolumeZeros_near (d := 1) (by decide) ht hU
  exact ⟨z,hz,finiteVolumeZeros_subset r 1 ⟨xy,hxy,hzero⟩,hne⟩

end LinIsing.UISDC.SliceSpectrum
