import IsingCommon.UISDCLocalAffinePeriods

/-! The two fixed-total-momentum periods in the literal first d independent
coordinates x, with the dependent last coordinate s−Σx. -/
namespace LinIsing.UISDC.Periods
noncomputable section
open MeasureTheory Set
open IsingBulk.AnisoF002.NegativeHT.Angular
open BoundaryJets.Appendix BoundaryJets.Appendix.CommonHalfPlaneBeta
open scoped BigOperators

def planeCoordinates (d : ℕ) (s : ℝ) (q : Fin d → ℝ) : Fin (d+1) → ℝ :=
  Fin.snoc q (s-∑ i, q i)

theorem planeCoordinates_sum (d : ℕ) (s : ℝ) (q : Fin d → ℝ) :
    ∑ i, planeCoordinates d s q i = s := by
  simp [planeCoordinates,Fin.sum_univ_castSucc]

private theorem translated_coordinates (d : ℕ) (s : ℝ) (q : Fin d → ℝ) :
    planeCoordinates d s (q+fun _ => s/(d+1:ℕ)) =
    fun i => (independentChart d q:Ambient d) i + s/(d+1:ℕ) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [planeCoordinates, Fin.snoc_last, Pi.add_apply, Finset.sum_add_distrib,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,independentChart_last]
    push_cast
    field_simp
    ring
  · simp [planeCoordinates]

/-- Ordinary coordinate volume is preserved by translating the independent
coordinates by s/N. This identifies the physical H_s integral exactly. -/
theorem independent_affine_integral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (d : ℕ) (s : ℝ) (f : (Fin (d+1) → ℝ) → V) :
    (∫ q : Fin d → ℝ, f (planeCoordinates d s q)) =
      ∫ v : constrainedPlane d, f (fun i => (v:Ambient d) i+s/(d+1:ℕ)) ∂independentMeasure d := by
  rw [←(independentChart_measurePreserving d).integral_comp
    (independentChart d).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun v : constrainedPlane d => f (fun i => (v:Ambient d) i+s/(d+1:ℕ)))]
  have h := integral_add_right_eq_self (μ:=volume) (fun q : Fin d → ℝ => f (planeCoordinates d s q))
    (fun _ => s/(d+1:ℕ))
  simpa only [translated_coordinates] using h.symm

/-- Manuscript 2942–2953, all N=d+1≥2 and 0≤ell≤N. The dependent last
coordinate is literally s−Σq, and dq is ordinary product volume. -/
theorem manuscript_gaussian_period {d : ℕ} (_hd : 0<d) (l : ℕ) (hl : l≤d+1)
    {t : ℝ} (ht : 0<t) (s : ℝ) :
    (∫ q : Fin d → ℝ, Real.exp (-t*∑ i, (planeCoordinates d s q i)^2)*
      retainedVandermonde (d+1) l hl (planeCoordinates d s q)) =
      (Real.pi^((d:ℝ)/2)*(l.factorial:ℝ)*partialMehtaProduct l/Real.sqrt ((d+1:ℕ):ℝ)) *
      t^(-((d:ℝ)+(l:ℝ)*((l:ℝ)-1))/2)*Real.exp (-t*s^2/(d+1:ℕ)) := by
  rw [independent_affine_integral d s (fun x => Real.exp (-t*∑ i, (x i)^2)*retainedVandermonde (d+1) l hl x)]
  exact gaussian_period_arbitrary_retention d l hl ht s

/-- Manuscript 2954–2961, all admissible integer p, arbitrary complex
coefficients with the exact common-half-plane condition and no extra phase restrictions. -/
theorem manuscript_beta_period {d : ℕ} (hd : 0<d) (l : ℕ) (hl : l≤d+1) (p : ℕ)
    (hp : ((d:ℝ)+(l:ℝ)*((l:ℝ)-1))/2 < (p:ℝ)) (a b : ℂ) (s : ℝ)
    (hplane : InCommonOpenHalfPlane (a+b*(s^2/(d+1:ℕ):ℝ)) b) :
    (∫ q : Fin d → ℝ, (retainedVandermonde (d+1) l hl (planeCoordinates d s q):ℂ) /
      (a+b*((∑ i, (planeCoordinates d s q i)^2:ℝ):ℂ))^p) =
      ((Real.pi^((d:ℝ)/2)*(l.factorial:ℝ)*partialMehtaProduct l/Real.sqrt ((d+1:ℕ):ℝ):ℝ):ℂ) *
      (Real.Gamma ((p:ℝ)-((d:ℝ)+(l:ℝ)*((l:ℝ)-1))/2):ℂ)/(Real.Gamma p:ℂ) *
      betaBranchPower (((d:ℝ)+(l:ℝ)*((l:ℝ)-1))/2) p (a+b*(s^2/(d+1:ℕ):ℝ)) b := by
  rw [independent_affine_integral d s (fun x => (retainedVandermonde (d+1) l hl x:ℂ) /
    (a+b*((∑ i, (x i)^2:ℝ):ℂ))^p)]
  exact affine_beta_period hd l hl p hp a b s hplane

end
end LinIsing.UISDC.Periods
