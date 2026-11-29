import IsingCommon.UISDCGibbsMean

/-! The magnetization has a measurable representative unchanged by
modification of any finite set of spins. An increasing omitted square makes
this property pointwise, including outside the conull convergence set. -/
noncomputable section
namespace LinIsing.UISDC.Gibbs
open Set Filter MeasureTheory BoundaryJets.Physical
open scoped Topology BigOperators

def shellSample (s : ℕ→ℕ) (k : ℕ) := s ((k+1)^2)

def shellAverage (s : ℕ→ℕ) (k : ℕ) (σ : External.Configuration) : ℝ :=
  ((squareBox (shellSample s k)).card:ℝ)⁻¹*∑ v∈squareBox (shellSample s k) \ squareBox k,External.spin σ v

def tailValue (s : ℕ→ℕ) (σ : External.Configuration) := limsup (fun k => shellAverage s k σ) atTop

theorem tail_measurable (s : ℕ→ℕ) : Measurable (tailValue s) := by
  apply Measurable.limsup
  intro k
  exact measurable_const.mul (Finset.measurable_fun_sum _ (fun v _ => measurable_spin v))

theorem box_mono {k L : ℕ} (hk : k≤L) : squareBox k⊆squareBox L := by
  intro v hv
  simp only [squareBox,Finset.product_eq_sprod,Finset.mem_product,Finset.mem_Icc] at hv ⊢
  omega

theorem finite_in_box (V : Finset LatticeSite) : ∀ᶠ k : ℕ in atTop,V⊆squareBox k := by
  let L := ∑ v∈V,distanceIndex v
  filter_upwards [eventually_ge_atTop L] with k hk
  intro v hv
  have h := Finset.single_le_sum (fun (w:LatticeSite) (_:w∈V) => Nat.zero_le (distanceIndex w)) hv
  change distanceIndex v≤L at h
  simp only [squareBox,Finset.product_eq_sprod,Finset.mem_product,Finset.mem_Icc]
  rcases v with ⟨a,b⟩
  change a.natAbs+b.natAbs≤L at h
  omega

theorem tail_outside (s : ℕ→ℕ) (V : Finset LatticeSite) {σ ξ : External.Configuration}
    (h : ∀ i∉V,σ i=ξ i) : tailValue s σ=tailValue s ξ := by
  apply limsup_congr
  filter_upwards [finite_in_box V] with k hk
  unfold shellAverage
  congr 1
  apply Finset.sum_congr rfl
  intro v hv
  have ho : v∉V := fun hh => (Finset.mem_sdiff.mp hv).2 (hk hh)
  simp only [External.spin,h v ho]

theorem shell_error (s : ℕ→ℕ) (hs : StrictMono s) (k : ℕ) (σ : External.Configuration) :
    dist (boxAverage (shellSample s k) σ) (shellAverage s k σ)≤1/((k:ℝ)+1) := by
  let L := shellSample s k
  let I := squareBox k
  let J := squareBox L
  have hLg : (k+1)^2≤L := hs.id_le _
  have hkl : k≤L := by nlinarith [Nat.zero_le k]
  have hsub : I⊆J := box_mono hkl
  let f := fun v => External.spin σ v
  have hsum : ∑ v∈J\I,f v + ∑ v∈I,f v = ∑ v∈J,f v := Finset.sum_sdiff hsub
  have hpos : (0:ℝ)<(J.card:ℝ) := by dsimp [J];rw [box_cardinality];positivity
  have hh : ‖∑ v∈I,f v‖≤(I.card:ℝ) := by
    apply (norm_sum_le _ _).trans_eq
    simp only [f,spin_norm,Finset.sum_const,nsmul_eq_mul,mul_one]
  have he : boxAverage L σ-shellAverage s k σ=(J.card:ℝ)⁻¹*∑ v∈I,f v := by
    change (J.card:ℝ)⁻¹*∑ v∈J,f v - (J.card:ℝ)⁻¹*∑ v∈J\I,f v=_
    rw [←hsum]
    ring
  rw [dist_eq_norm,he,norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  apply (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hpos.le)).trans
  rw [←div_eq_inv_mul,div_le_div_iff₀ hpos (by positivity)]
  dsimp [I,J]
  rw [box_cardinality,box_cardinality]
  push_cast
  have hR : ((k:ℝ)+1)^2≤(L:ℝ) := by exact_mod_cast hLg
  have hnon : 0≤(k:ℝ) := Nat.cast_nonneg _
  calc ((2:ℝ)*k+1)^2*(k+1) ≤ ((2:ℝ)*k+1)^2*(k+1)^2 :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (k:ℝ)]) (sq_nonneg _)
       _ ≤ (2*(L:ℝ)+1)^2 := by
          rw [←mul_pow]
          apply pow_le_pow_left₀ (by positivity)
          nlinarith only [hR,hnon]
       _ = _ := (one_mul _).symm

/-- An a.e. representative of the true projection which is Borel measurable
and, at every configuration, depends only on spins outside each finite set. -/
theorem physical_tail_representative {μ : Measure External.Configuration} [IsProbabilityMeasure μ] (hμ : invariantLaw μ) :
    ∃ m : External.Configuration→ℝ,Measurable m ∧ m=ᵐ[μ] magnetizationVector hμ ∧
      ∀ (V : Finset LatticeSite) (σ ξ : External.Configuration),(∀ i∉V,σ i=ξ i) → m σ=m ξ := by
  obtain ⟨s,hs,h⟩ := representative_subsequence hμ
  refine ⟨tailValue s,tail_measurable s,?_,fun V _ _ hh => tail_outside s V hh⟩
  have hi : Tendsto (fun k : ℕ => (k+1)^2) atTop atTop :=
    tendsto_atTop_mono (f:=fun k : ℕ => k) (fun k => by nlinarith) tendsto_id
  have hr : Tendsto (fun k : ℕ => (1:ℝ)/((k:ℝ)+1)) atTop (𝓝 0) := by
    exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  filter_upwards [h] with σ hσ
  have hlim := hσ.comp hi
  have hc : Tendsto (fun k => shellAverage s k σ) atTop (𝓝 (magnetizationVector hμ σ)) :=
    hlim.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun k => shell_error s hs k σ) hr)
  exact hc.limsup_eq

end LinIsing.UISDC.Gibbs
