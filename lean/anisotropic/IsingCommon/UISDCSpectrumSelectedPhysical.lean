import IsingCommon.UISDCSpectrumPhysicalDisplacement
import IsingCommon.UISDCSpectrumFiniteArithmetic
import IsingCommon.UISDCBoundaryTargets

open Set Filter Asymptotics
open scoped Topology

namespace LinIsing.UISDC.SliceSpectrum

open Lines Targets RegularFace

noncomputable abbrev volumeCosine {n : ℕ} (j : Fin n) : ℝ :=
  Real.cos (2 * Real.pi * (j.val : ℝ) / n)

theorem real_edge_equation (r : ℝ) (sw : Bool) (a b : ℝ) (t : ℂ) :
    edgeEquation r sw a (b : ℂ) t = equation r (if sw then (b,a) else (a,b)) t := by
  cases sw
  · rfl
  · dsimp [edgeEquation, equation, orientedLine, orient, A, S, T, z, w, slice]
    ring

theorem real_edge_equation_deriv (r : ℝ) (sw : Bool) (a b : ℝ) (t₀ : ℂ) :
    deriv (edgeEquation r sw a (b : ℂ)) t₀ =
      deriv (equation r (if sw then (b,a) else (a,b))) t₀ :=
  congrArg (fun f : ℂ → ℂ => deriv f t₀) (funext (real_edge_equation r sw a b))

/-- The selected numerator is multiplied by exactly n/q, even when the
same cosine also has a second grid representative. -/
private theorem selected_index_exact {k q n : ℕ} (hk : k < q) (hn : 0 < n) (hd : q ∣ n) :
    ∃ j : Fin n, j.val * q = k * n ∧ volumeCosine j = Real.cos (2*Real.pi*(k:ℝ)/q) := by
  obtain ⟨m,rfl⟩ := hd
  have hm : 0 < m := by
    by_contra! h
    have hm0 : m = 0 := by omega
    simp [hm0] at hn
  have hq : 0 < q := by omega
  refine ⟨⟨k*m,Nat.mul_lt_mul_of_pos_right hk hm⟩,?_,?_⟩
  · change k*m*q=k*(q*m)
    ring
  · change Real.cos (2*Real.pi*((k*m:ℕ):ℝ)/((q*m:ℕ):ℝ)) = _
    congr 1
    push_cast
    have hm' : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
    have hq' : (q:ℝ)≠0 := by exact_mod_cast hq.ne'
    field_simp [hm',hq']

/-- The actual selected negative HT face, with any one of its specified prime
angles. The odd-volume pair consists of genuine indices, and its zero has the
original, unswapped fixed-ratio equation in the indicated order. -/
theorem selected_negative_grid {r : ℝ} (hr : 0 < r) (sw : Bool) {t₀ : ℂ} {b : ℝ} {k q : ℕ}
    (hface : slice r t₀ ∈ regularFace .high sw true)
    (hbval : (edgeH sw true (slice r t₀)).re = b)
    (hq : q.Prime) (hodd : Odd q) (hk : k < q)
    (hangle : b = Real.cos (2 * Real.pi * (k : ℝ) / q)) :
    (∃ᶠ n : ℕ in atTop, Odd n ∧ q ∣ n) ∧ deriv (edgeEquation r sw b (-1)) t₀ ≠ 0 ∧
    ∃ roots : ℕ → ℂ, Tendsto roots atTop (𝓝 t₀) ∧
      (fun n : ℕ => roots n - t₀ - (T (orientedLine r sw t₀) /
        deriv (edgeEquation r sw b (-1)) t₀) * ((Real.pi : ℂ) ^ 2 / (2 * (n : ℂ) ^ 2)))
        =O[atTop] (fun n : ℕ => (1 / (n : ℝ)) ^ 4) ∧
      ∀ᶠ n : ℕ in atTop, roots n ∈ interior (locus r) ∧
        (Frontier.ratioB (orientedLine r sw (roots n))).im ≠ 0 ∧
        edgeEquation r sw b (-(Real.cos (Real.pi / n) : ℂ)) (roots n) = 0 ∧
        (|b| < 1 ∧ |-Real.cos (Real.pi / n)| < 1) ∧
        (Odd n → q ∣ n → ∃ i j : Fin n, i.val*q = k*n ∧ 2*j.val+1 = n ∧ (i.val ≠ 0 ∨ j.val ≠ 0) ∧
          volumeCosine i = b ∧ volumeCosine j = -Real.cos (Real.pi / n) ∧
          equation r (if sw then (volumeCosine j, volumeCosine i)
            else (volumeCosine i, volumeCosine j)) (roots n) = 0) := by
  rcases hface with ⟨_, hs, _, hi, _, him, hinterval⟩
  have ho : transfer sw (slice r t₀) = orientedLine r sw t₀ := by cases sw <;> rfl
  have hs₀ : S (orientedLine r sw t₀) ≠ 0 := by simpa [ho] using hs
  have hi₀ : (Frontier.ratioB (orientedLine r sw t₀)).im ≠ 0 := by
    simpa [edgeB, Frontier.ratioB, ho] using hi
  have hb : |b| < 1 := by rw [← hbval]; exact abs_lt.mpr hinterval
  have hre : edgeH sw true (slice r t₀) = (b : ℂ) := Complex.ext hbval (by simpa using him)
  have hn : A (orientedLine r sw t₀) / S (orientedLine r sw t₀) +
      T (orientedLine r sw t₀) / S (orientedLine r sw t₀) = (b : ℂ) := by
    simpa [edgeH, edgeB, ho] using hre
  have hrep : RegularFace.represents (orientedLine r sw t₀) b (-1) := by
    change A _ = S _ * (b : ℂ) + T _ * ((-1 : ℝ) : ℂ)
    push_cast
    field_simp [hs₀] at hn
    linear_combination hn
  obtain ⟨hD, roots, ht, hO, hev⟩ := negative_face_displacement hr sw hs₀ hi₀ hb hrep
  refine ⟨SpectralDisplacement.odd_multiples_frequent hq hodd, hD, roots, ht, hO, ?_⟩
  filter_upwards [hev, Filter.eventually_ge_atTop 2] with n hn h2
  obtain ⟨hiSpec, hNC, hroot⟩ := hn
  refine ⟨hiSpec, hNC, hroot, ⟨hb,SpectralDisplacement.adjacent_value_strict (by omega)⟩, ?_⟩
  intro hno hqn
  obtain ⟨i, hi, hI⟩ := selected_index_exact hk (by omega : 0 < n) hqn
  obtain ⟨j, hj, hJ⟩ := SpectralDisplacement.odd_adjacent_index hno
  have ha : volumeCosine i = b := hI.trans hangle.symm
  have hb' : volumeCosine j = -Real.cos (Real.pi / n) := hJ
  refine ⟨i, j, hi, hj, Or.inr (by omega), ha, hb', ?_⟩
  rw [← real_edge_equation, ha, hb']
  simpa using hroot

/-- Read the denominator and numerator from the manuscript's selected-phase
predicate while retaining the complete root, coefficient and grid data. -/
theorem selected_phase_negative_grid {r : ℝ} (hr : 0 < r) (sw : Bool) {t₀ : ℂ} {b : ℝ}
    (hface : slice r t₀ ∈ regularFace .high sw true)
    (hbval : (edgeH sw true (slice r t₀)).re = b) (hphase : selectedPhase b) :
    ∃ q k : ℕ, q.Prime ∧ Odd q ∧ 0 < k ∧ 2 * k < q ∧
      b = Real.cos (2 * Real.pi * (k : ℝ) / q) ∧
      (∃ᶠ n : ℕ in atTop, Odd n ∧ q ∣ n) ∧ deriv (edgeEquation r sw b (-1)) t₀ ≠ 0 ∧
      ∃ roots : ℕ → ℂ, Tendsto roots atTop (𝓝 t₀) ∧
        (fun n : ℕ => roots n - t₀ - (T (orientedLine r sw t₀) /
          deriv (edgeEquation r sw b (-1)) t₀) * ((Real.pi : ℂ) ^ 2 / (2 * (n : ℂ) ^ 2)))
          =O[atTop] (fun n : ℕ => (1 / (n : ℝ)) ^ 4) ∧
        ∀ᶠ n : ℕ in atTop, roots n ∈ interior (locus r) ∧
          (Frontier.ratioB (orientedLine r sw (roots n))).im ≠ 0 ∧
          edgeEquation r sw b (-(Real.cos (Real.pi / n) : ℂ)) (roots n) = 0 ∧
          (|b| < 1 ∧ |-Real.cos (Real.pi / n)| < 1) ∧
        (Odd n → q ∣ n → ∃ i j : Fin n, i.val*q = k*n ∧ 2*j.val+1 = n ∧ (i.val ≠ 0 ∨ j.val ≠ 0) ∧
            volumeCosine i = b ∧ volumeCosine j = -Real.cos (Real.pi / n) ∧
            equation r (if sw then (volumeCosine j, volumeCosine i)
              else (volumeCosine i, volumeCosine j)) (roots n) = 0) := by
  obtain ⟨q, k, hq, hodd, hk, hkq, hangle⟩ := hphase
  exact ⟨q, k, hq, hodd, hk, hkq, hangle,
    selected_negative_grid hr sw hface hbval hq hodd (by omega) hangle⟩

end LinIsing.UISDC.SliceSpectrum
