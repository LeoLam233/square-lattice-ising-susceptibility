import IsingCommon.RealFiniteDLR

/-! Quantitative clustering for the actual zero-field plus-square limit.
Only conditioning and monotone boundary order enter the estimate; no
infinite-volume mixture or decay assumption is made. -/
namespace LinIsing.UISDC.RealSpin.Plus
noncomputable section
open Gibbs External BoundaryJets.Physical Filter Set MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 650000

theorem extMean_pos {x y : ℝ} (W : Finset LatticeSite) (f : FunctionOnSpins)
    (hf : ∀ σ, 0 ≤ f σ) : 0 ≤ extMean x y W f :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (hf _) (conditional_unit x y W _ _).1

theorem extMean_1 (x y : ℝ) (W : Finset LatticeSite) :
    extMean x y W (fun _ => 1) = 1 := by
  simp only [extMean, boundaryMean, one_mul]
  exact boltzmann_total (physicalLogWeight x y W (fun _ => true))

theorem extMean_spin (x y : ℝ) (W : Finset LatticeSite) (v : LatticeSite) :
    extMean x y W (fun σ => spin σ v) = plusCoordinate x y W v := by
  unfold extMean
  rw [plus_boundaryMean]
  simp_rw [plus_splice]
  rfl

theorem extMean_pair (x y : ℝ) (n : ℕ) (v : LatticeSite) :
    extMean x y (squareBox n) (fun σ => spin σ 0 * spin σ v) = finiteTwoSpin x y v n := by
  unfold extMean
  rw [plus_boundaryMean]
  simp_rw [plus_splice]
  rfl

theorem extMean_sub (x y : ℝ) (W : Finset LatticeSite) (f g : FunctionOnSpins) :
    extMean x y W (fun σ => f σ - g σ) = extMean x y W f - extMean x y W g := by
  simp only [extMean, boundaryMean, sub_mul, Finset.sum_sub_distrib]

theorem extMean_add (x y : ℝ) (W : Finset LatticeSite) (f g : FunctionOnSpins) :
    extMean x y W (fun σ => f σ + g σ) = extMean x y W f + extMean x y W g := by
  simp only [extMean, boundaryMean, add_mul, Finset.sum_add_distrib]

theorem extMean_scale (x y : ℝ) (W : Finset LatticeSite) (t : ℝ) (f : FunctionOnSpins) :
    extMean x y W (fun σ => t * f σ) = t * extMean x y W f := by
  simp only [extMean, boundaryMean, mul_assoc, Finset.mul_sum]

theorem finite_cluster_aux {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    {R n : ℕ} (hn : R ≤ n) {v : LatticeSite} (hv : v ∉ squareBox R)
    (t : ℝ) (ht : |t| ≤ 1) :
    0 ≤ External.plusMean x y R - External.plusMean x y n +
      t * (External.plusMean x y R * plusCoordinate x y (squareBox n) v - finiteTwoSpin x y v n) := by
  let m := External.plusMean x y R
  let f : FunctionOnSpins := fun σ => (1 + t * spin σ v) * (m - spin σ 0)
  have hf (σ) : 0 ≤ ker x y (squareBox R) f σ := by
    let o : squareBox R := ⟨0, square_origin R⟩
    have hcond : boundaryMean x y (squareBox R) σ (localSpin o) ≤ m := by
      change _ ≤ plusCoordinate x y (squareBox R) 0
      rw [plus_coordinate_inside x y _ (square_origin R)]
      exact physical_boundary_order hx hy (fun i => Bool.le_true (σ i)) _ (localSpin_monotone o)
    have he (a : squareBox R → Bool) :
        f (splice (squareBox R) σ a) = (1 + t * spin σ v) * (m - localSpin o a) := by
      simp only [f, spin, splice, dite_eq_right hv, dite_eq_left (square_origin R), localSpin, o]
    have h₀ : 0 ≤ 1 + t * spin σ v := by
      cases h : σ v <;> simp [spin, h] <;> linarith [(abs_le.mp ht).1, (abs_le.mp ht).2]
    have h1 : ∑ a, conditionalWeight x y (squareBox R) σ a = 1 :=
      boltzmann_total (physicalLogWeight x y (squareBox R) σ)
    simp only [ker, he, mul_assoc, sub_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, h1, mul_one]
    exact mul_nonneg h₀ (sub_nonneg.mpr hcond)
  have h := extMean_pos (x:=x) (y:=y) (squareBox n) _ hf
  rw [extMean_ker x y (box_mono hn)] at h
  have he : f = fun σ => (m * 1 - spin σ 0) + t * (m * spin σ v - spin σ 0 * spin σ v) := by
    funext σ
    dsimp only [f]
    ring
  rw [he, extMean_add, extMean_sub, extMean_scale x y _ m (fun _ => 1), extMean_1,
    mul_one, extMean_spin, extMean_scale, extMean_sub, extMean_scale, extMean_spin,
    extMean_pair] at h
  exact h

def pair (x y : ℝ) (v : LatticeSite) :=
  EnergyField.law x y (pairSupport v) (pairTest v)

theorem cluster_aux {x y m : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hm : Tendsto (External.plusMean x y) atTop (𝓝 m)) (R : ℕ) {v : LatticeSite} (hv : v ∉ squareBox R) :
    |External.plusMean x y R * m - pair x y v| ≤ External.plusMean x y R - m := by
  have hh (t : ℝ) (ht : |t| ≤ 1) :
      0 ≤ External.plusMean x y R - m + t * (External.plusMean x y R * m - pair x y v) := by
    apply ge_of_tendsto ((tendsto_const_nhds.sub hm).add
      ((((coordinate_mean_limit hx hy hm v).const_mul (External.plusMean x y R)).sub
        (plus_pair_limit hx hy v)).const_mul t))
    exact (eventually_ge_atTop R).mono (fun _ hn => finite_cluster_aux hx hy hn hv t ht)
  rw [abs_le]
  constructor <;> linarith only [hh 1 (by norm_num), hh (-1) (by norm_num)]

theorem cluster_axis {x y m : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hm : Tendsto (External.plusMean x y) atTop (𝓝 m)) :
    Tendsto (fun n : ℕ => pair x y ((n:ℤ),0)) atTop (𝓝 (m^2)) := by
  let f := fun n : ℕ => External.plusMean x y (n-1)
  have h : Tendsto f atTop (𝓝 m) := hm.comp (tendsto_sub_atTop_nat 1)
  have hn : Tendsto (fun n => f n - m) atTop (𝓝 0) := by simpa using h.sub_const m
  have l := (h.mul_const m).sub hn
  have u := (h.mul_const m).add hn
  rw [sub_zero, ← sq] at l
  rw [add_zero, ← sq] at u
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l u
  · filter_upwards [eventually_ge_atTop 1] with n h₀
    have hv : ((n:ℤ), (0:ℤ)) ∉ squareBox (n-1) := by simp [squareBox]; omega
    dsimp only [f]
    linarith only [(abs_le.mp (cluster_aux hx hy hm (n-1) hv)).2]
  · filter_upwards [eventually_ge_atTop 1] with n h₀
    have hv : ((n:ℤ), (0:ℤ)) ∉ squareBox (n-1) := by simp [squareBox]; omega
    dsimp only [f]
    linarith only [(abs_le.mp (cluster_aux hx hy hm (n-1) hv)).1]

end
end LinIsing.UISDC.RealSpin.Plus
