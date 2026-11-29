import IsingCommon.UISDCSpectrumSelectedPhysical
import IsingCommon.UISDCSpectrumPhysicalLens
import IsingCommon.UISDCSpectrumBandWidth
import IsingCommon.UISDCSpectrumGridClosure
import IsingCommon.UISDCSpectrumCollinearCriterion
import IsingCommon.UISDCSpectrumPeriods

/-! UISDC 773–841. Each constituent theorem retains the author's actual
fixed-ratio line. At the selected negative endpoint the branch normalization,
finite indices and displacement use a single t₀ and transfer orientation. -/
noncomputable section
namespace LinIsing.UISDC.SliceSpectrum
open Set Filter Asymptotics Lines Targets SpectralLens
open scoped Topology ComplexConjugate

theorem selected_endpoint_on_line {r : ℝ} (hr : 0 < r) (sw : Bool) {t₀ : ℂ} {b : ℝ}
    (hface : slice r t₀ ∈ regularFace .high sw true)
    (hbval : (edgeH sw true (slice r t₀)).re = b) (hphase : selectedPhase b) :
    t₀ ∈ closure (sliceRegion .high r) ∧
    0 < (T (slice r t₀) * conj (S (slice r t₀))).re ∧
    physicalAxisRoot r sw t₀ = Complex.sqrt (edgeB sw (slice r t₀)) ∧
    Negative.chartRoot 0 (edgeB sw (slice r t₀)) = physicalAxisRoot r sw t₀ ∧
    ∃ q k : ℕ, q.Prime ∧ Odd q ∧ 0 < k ∧ 2 * k < q ∧
      b = Real.cos (2 * Real.pi * (k : ℝ) / q) ∧
      (∃ᶠ n : ℕ in atTop, Odd n ∧ q ∣ n) ∧ deriv (equation r (if sw then ((-1 : ℝ),b) else (b,-1))) t₀ ≠ 0 ∧
      ∃ roots : ℕ → ℂ, Tendsto roots atTop (𝓝 t₀) ∧
        (fun n : ℕ => roots n - t₀ - (T (orientedLine r sw t₀) /
          deriv (equation r (if sw then ((-1 : ℝ),b) else (b,-1))) t₀) * ((Real.pi : ℂ) ^ 2 / (2 * (n : ℂ) ^ 2)))
          =O[atTop] (fun n : ℕ => (1 / (n : ℝ)) ^ 4) ∧
        ∀ᶠ n : ℕ in atTop, roots n ∈ interior (locus r) ∧
          (Frontier.ratioB (orientedLine r sw (roots n))).im ≠ 0 ∧
          edgeEquation r sw b (-(Real.cos (Real.pi / n) : ℂ)) (roots n) = 0 ∧
          (|b| < 1 ∧ |-Real.cos (Real.pi / n)| < 1) ∧
        (Odd n → q ∣ n → ∃ i j : Fin n, i.val*q = k*n ∧ 2*j.val+1 = n ∧ (i.val ≠ 0 ∨ j.val ≠ 0) ∧
            volumeCosine i = b ∧ volumeCosine j = -Real.cos (Real.pi / n) ∧
            equation r (if sw then (volumeCosine j, volumeCosine i)
              else (volumeCosine i, volumeCosine j)) (roots n) = 0) := by
  obtain ⟨hcl,hpos,_,_,_,_⟩ := negative_regular_principal_root hr sw hface
  obtain ⟨hroot,hsheet⟩ := negative_regular_physical_sheet hr sw hface
  have hd := real_edge_equation_deriv r sw b (-1) t₀
  simp only [Complex.ofReal_neg, Complex.ofReal_one] at hd
  rw [← hd]
  exact ⟨hcl,hpos,hroot,hsheet,selected_phase_negative_grid hr sw hface hbval hphase⟩

end LinIsing.UISDC.SliceSpectrum
