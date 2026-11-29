import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-! Simultaneous prime meshes in the square, even after deleting the
corner and the entire cosine antidiagonal. -/
noncomputable section
namespace LinIsing.UISDC.SliceSpectrum
open Set Filter
open scoped Topology

def cosineSquare : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc (-1) 1

def primeRationalGrid : Set (ℝ × ℝ) :=
  {xy | ∃p : ℕ, p.Prime ∧ Odd p ∧ ∃j k : ℤ, xy=((j:ℝ)/p,(k:ℝ)/p)}

theorem floor_div_approx {p : ℝ} (hp : 0<p) (x : ℝ) :
    |((⌊p*x⌋:ℤ):ℝ)/p-x|<1/p := by
  have h1 := Int.floor_le (p*x)
  have h2 := Int.lt_floor_add_one (p*x)
  have hle : ((⌊p*x⌋:ℤ):ℝ)/p≤x := (div_le_iff₀ hp).mpr (by simpa only [mul_comm] using h1)
  have hlt : x<((⌊p*x⌋:ℤ):ℝ)/p+1/p := by
    rw [←add_div,lt_div_iff₀ hp]
    nlinarith
  rw [abs_of_nonpos (sub_nonpos.mpr hle)]
  linarith

/-- Simultaneous rational meshes with an odd prime denominator are dense in the plane. -/
theorem primeRationalGrid_dense : Dense primeRationalGrid := by
  intro xy
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  rcases exists_nat_gt (1/ε) with ⟨N,hN⟩
  rcases Nat.exists_infinite_primes (max (N+1) 3) with ⟨p,hp,hprime⟩
  have hpN : N<p := by omega
  have hp3 : 3≤p := by omega
  have hp0 : (0:ℝ)<p := by exact_mod_cast (by omega : 0<p)
  have hsmall : 1/(p:ℝ)<ε := by
    rw [div_lt_iff₀ hp0]
    have hn : (1:ℝ)/ε<(p:ℝ) := hN.trans (by exact_mod_cast hpN)
    have hm := (div_lt_iff₀ hε).mp hn
    nlinarith
  let j : ℤ := ⌊(p:ℝ)*xy.1⌋
  let k : ℤ := ⌊(p:ℝ)*xy.2⌋
  refine ⟨((j:ℝ)/p,(k:ℝ)/p),⟨p,hprime,hprime.odd_of_ne_two (by omega),j,k,rfl⟩,?_⟩
  rw [Prod.dist_eq,max_lt_iff]
  constructor
  · simpa only [Real.dist_eq,abs_sub_comm,j] using (floor_div_approx hp0 xy.1).trans hsmall
  · simpa only [Real.dist_eq,abs_sub_comm,k] using (floor_div_approx hp0 xy.2).trans hsmall

def cosineGridMap (d : ℝ) (xy : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos (2*Real.pi*xy.1/d),Real.cos (2*Real.pi*xy.2/d))

def primeCosineGrid (d : ℝ) : Set (ℝ × ℝ) := cosineGridMap d '' primeRationalGrid

theorem cosineGridMap_continuous (d : ℝ) : Continuous (cosineGridMap d) := by
  unfold cosineGridMap
  fun_prop

theorem primeCosineGrid_subset_square (d : ℝ) : primeCosineGrid d⊆cosineSquare := by
  rintro xy ⟨uv,_,rfl⟩
  exact ⟨⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩,⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩⟩

theorem square_subset_closure_primeCosineGrid {d : ℝ} (hd : d≠0) :
    cosineSquare⊆closure (primeCosineGrid d) := by
  rintro uv ⟨hu,hv⟩
  let xy : ℝ × ℝ := (d*Real.arccos uv.1/(2*Real.pi),d*Real.arccos uv.2/(2*Real.pi))
  have he : cosineGridMap d xy=uv := by
    apply Prod.ext
    · change Real.cos (2*Real.pi*(d*Real.arccos uv.1/(2*Real.pi))/d)=uv.1
      have ha : 2*Real.pi*(d*Real.arccos uv.1/(2*Real.pi))/d=Real.arccos uv.1 := by
        field_simp [hd,Real.pi_ne_zero]
      rw [ha,Real.cos_arccos hu.1 hu.2]
    · change Real.cos (2*Real.pi*(d*Real.arccos uv.2/(2*Real.pi))/d)=uv.2
      have ha : 2*Real.pi*(d*Real.arccos uv.2/(2*Real.pi))/d=Real.arccos uv.2 := by
        field_simp [hd,Real.pi_ne_zero]
      rw [ha,Real.cos_arccos hv.1 hv.2]
  rw [←he]
  have hm : Set.MapsTo (cosineGridMap d) primeRationalGrid (primeCosineGrid d) :=
    fun _ hx => Set.mem_image_of_mem _ hx
  exact hm.closure (cosineGridMap_continuous d) (primeRationalGrid_dense xy)

def safeCosineParameters : Set (ℝ × ℝ) :=
  (Ioo (-1) 1 ×ˢ Ioo (-1) 1) ∩ {uv | uv.1 + uv.2 ≠ 0}

theorem safeCosineParameters_isOpen : IsOpen safeCosineParameters :=
  (isOpen_Ioo.prod isOpen_Ioo).inter
    (isOpen_ne.preimage (continuous_fst.add continuous_snd))

theorem safeCosineParameters_subset_square : safeCosineParameters ⊆ cosineSquare := by
  intro uv h
  exact ⟨⟨h.1.1.1.le, h.1.1.2.le⟩, ⟨h.1.2.1.le, h.1.2.2.le⟩⟩

/-- Every point of the closed square is approached through its interior
while avoiding the whole antidiagonal. -/
theorem square_subset_closure_safeCosineParameters :
    cosineSquare ⊆ closure safeCosineParameters := by
  rintro uv ⟨hu, hv⟩
  rcases hu with ⟨hu1, hu2⟩
  rcases hv with ⟨hv1, hv2⟩
  let g : ℝ → ℝ × ℝ := fun t =>
    ((1 - t) * uv.1 + t / 2, (1 - t) * uv.2 + t / 2)
  have hg : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 uv) := by
    have hh : Continuous g := by dsimp [g]; fun_prop
    have ht0 : Tendsto g (𝓝 (0 : ℝ)) (𝓝 (g 0)) := hh.continuousAt.tendsto
    simpa [g] using ht0.mono_left nhdsWithin_le_nhds
  have hint : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
      with t ht ht1
    exact ⟨ht, ht1⟩
  have hsum : ∀ᶠ t in 𝓝[>] (0 : ℝ), (g t).1 + (g t).2 ≠ 0 := by
    by_cases hzero : uv.1 + uv.2 = 0
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have he : (g t).1 + (g t).2 = t := by
        dsimp [g]
        linear_combination (1 - t) * hzero
      rw [he]
      exact ne_of_gt ht
    · have hc : ContinuousAt (fun t : ℝ => (g t).1 + (g t).2) 0 := by
        dsimp [g]
        fun_prop
      exact (hc.eventually_ne (by simpa [g] using hzero)).filter_mono nhdsWithin_le_nhds
  apply mem_closure_of_tendsto hg
  filter_upwards [hint, hsum] with t ht hsum
  rcases ht with ⟨ht0, ht1⟩
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, hsum⟩ <;> dsimp [g] <;>
    nlinarith [mul_nonneg (sub_nonneg.mpr ht1.le) (sub_nonneg.mpr hu1),
      mul_nonneg (sub_nonneg.mpr ht1.le) (sub_nonneg.mpr hu2),
      mul_nonneg (sub_nonneg.mpr ht1.le) (sub_nonneg.mpr hv1),
      mul_nonneg (sub_nonneg.mpr ht1.le) (sub_nonneg.mpr hv2)]

def deletedPrimeCosineGrid (d : ℝ) : Set (ℝ × ℝ) :=
  primeCosineGrid d ∩ {uv | uv ≠ (1, 1) ∧ uv.1 + uv.2 ≠ 0}

theorem deletedPrimeCosineGrid_subset_square (d : ℝ) :
    deletedPrimeCosineGrid d ⊆ cosineSquare :=
  fun _ h => primeCosineGrid_subset_square d h.1

/-- Density persists after removing more cosine pairs than the paper
requires.  In particular no reindexing of a deleted corner is used. -/
theorem square_subset_closure_deletedPrimeCosineGrid {d : ℝ} (hd : d ≠ 0) :
    cosineSquare ⊆ closure (deletedPrimeCosineGrid d) := by
  have hsafe : safeCosineParameters ⊆ closure (deletedPrimeCosineGrid d) := by
    intro uv huv
    apply mem_closure_iff.mpr
    intro N hN huvN
    have hcl := square_subset_closure_primeCosineGrid hd
      (safeCosineParameters_subset_square huv)
    obtain ⟨xy, hxy, hgrid⟩ := mem_closure_iff.mp hcl (N ∩ safeCosineParameters)
      (hN.inter safeCosineParameters_isOpen) ⟨huvN, huv⟩
    refine ⟨xy, hxy.1, hgrid, ?_, hxy.2.2⟩
    intro he
    have hh := hxy.2.1.1.2
    rw [he] at hh
    exact (lt_irrefl (1 : ℝ)) hh
  intro uv huv
  have hh := closure_mono hsafe (square_subset_closure_safeCosineParameters huv)
  simpa only [closure_closure] using hh


end LinIsing.UISDC.SliceSpectrum
