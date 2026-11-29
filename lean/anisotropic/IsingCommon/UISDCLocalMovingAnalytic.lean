import IsingCommon.UISDCLocalMovingDensity
import IsingCommon.UISDCLocalPrescribedResidue

/-! Genuine analytic numerator and derivative at an arbitrary first-winding
shape, before extraction of its resonant coth residue. The Vandermonde is
filled first, so this assertion includes all coincident labels. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open IsingBulk.AnisoF002.Isotropic
open scoped Topology BigOperators

theorem divided_weight_nonzero_factors {n : ℕ} (φ : ℝ) (B : ℂ→ℂ) (l t : ℂ) (q : Fin n→ℂ)
    (hne : edgeDividedWeight φ B l t q≠0) :
    (∀ i,sinh (edgeDispersion φ B t (q i))≠0) ∧
    (∀ p∈indexPairs n,sinh ((edgeDispersion φ B t (q p.1)+edgeDispersion φ B t (q p.2))/2)≠0) := by
  let g := fun i => edgeDispersion φ B t (q i)
  constructor
  · intro i hi
    have hz : (∏ i,(sinh (g i))⁻¹)=0 := Finset.prod_eq_zero (Finset.mem_univ i) (by rw [show sinh (g i)=0 from hi,inv_zero])
    apply hne
    unfold edgeDividedWeight
    change particleNormalization n l*(∏ i,(sinh (g i))⁻¹)*_=0
    rw [hz,mul_zero,zero_mul]
  · intro p hp hi
    have hz : (∏ p∈indexPairs n,sineHalfDiv (q p.1-q p.2)^2/(sinh ((g p.1+g p.2)/2))^2)=0 :=
      Finset.prod_eq_zero hp (by rw [show sinh ((g p.1+g p.2)/2)=0 from hi,zero_pow two_ne_zero,div_zero])
    apply hne
    change _*(∏ p∈indexPairs n,sineHalfDiv (q p.1-q p.2)^2/(sinh ((g p.1+g p.2)/2))^2)=0
    rw [hz,mul_zero]

theorem physical_factor_analytic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E}
    {n : ℕ} (φ : ℝ) (B : ℂ→ℂ) {l t : E→ℂ} {q : E→Fin n→ℂ} (hl : AnalyticAt ℂ l x)
    (hq : ∀ i,AnalyticAt ℂ (fun y => q y i) x)
    (hg : ∀ i,AnalyticAt ℂ (fun y => edgeDispersion φ B (t y) (q y i)) x)
    (hne : edgeDividedWeight φ B (l x) (t x) (q x)≠0) :
    AnalyticAt ℂ (fun y => edgeGamma φ B (t y) (q y)) x ∧
    AnalyticAt ℂ (fun y => edgeDividedWeight φ B (l y) (t y) (q y)) x := by
  obtain ⟨h₁,h₂⟩ := divided_weight_nonzero_factors _ _ _ _ _ hne
  have hnorm : AnalyticAt ℂ (fun z => particleNormalization n (l z)) x := by unfold particleNormalization;fun_prop
  have hone := Finset.analyticAt_fun_prod Finset.univ (fun i _ => (Complex.analyticAt_sinh.comp (hg i)).inv (h₁ i))
  have hpair (p : Fin n×Fin n) (hp : p∈indexPairs n) :
      AnalyticAt ℂ (fun y => sineHalfDiv (q y p.1-q y p.2)^2/
        sinh ((edgeDispersion φ B (t y) (q y p.1)+edgeDispersion φ B (t y) (q y p.2))/2)^2) x := by
    have hh := (sineHalfDiv_analytic (q x p.1-q x p.2) (mem_univ _)).comp_of_eq (f:=fun y : E => q y p.1-q y p.2) ((hq p.1).sub (hq p.2)) rfl
    exact (hh.pow 2).div ((Complex.analyticAt_sinh.comp (((hg p.1).add (hg p.2)).div_const)).pow 2) (pow_ne_zero _ (h₂ p hp))
  exact ⟨Finset.analyticAt_fun_sum Finset.univ (fun i _ => hg i),(hnorm.mul hone).mul (Finset.analyticAt_fun_prod _ hpair)⟩

theorem winding_pole_analytic_at_root {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ} (hη : η∈parameterSet F) {L : ℝ} (hL : 0<L) :
    ∃ σ>0,∀ᶠ n : ℕ in atTop,∀ v : Fin n→ℂ,∀ t : ℂ,
      displacementSquare n v<σ → ‖t-(tau n:ℂ)‖≤L*displacementSquare n v/(n:ℝ) →
      let q := fun i => windingCenter n+v i
      let B := fun z : ℂ => F.chart z η
      let l := fun z : ℂ => chosenLog F.logSheet (B z)
      edgeDividedWeight (phase F) B (l t) t q≠0 →
      AnalyticAt ℂ (fun z => edgeGamma (phase F) B z q) t ∧
      AnalyticAt ℂ (fun z => edgeDividedWeight (phase F) B (l z) z q) t := by
  let l := fun t : ℂ => chosenLog F.logSheet (F.chart t η)
  have ha : AnalyticAt ℂ l 0 := ((admissible_chart_analytic hF hη).clog (admissible_chart_slit hF hη)).add analyticAt_const
  obtain ⟨r,hr,hl⟩ := Metric.eventually_nhds_iff.mp ha.eventually_analyticAt
  obtain ⟨r',hr',hga⟩ := Metric.eventually_nhds_iff.mp (physical_scalar_origin hF hη).1.eventually_analyticAt
  obtain ⟨σ,hσ,_,hB⟩ := pole_chart_neighborhood (lt_min hr hr') hL
  refine ⟨σ,hσ,?_⟩
  filter_upwards [hB] with n hh
  intro v t hv hu
  dsimp only
  intro hne
  obtain ⟨_,hb,hp,_⟩ := hh v t hv hu
  have ht : AnalyticAt ℂ l t := hl ((le_max_left _ _).trans_lt ((show max (dist t 0) (dist (windingCenter n) 0)<min r r' from mem_ball.mp hb).trans_le (min_le_left _ _)))
  apply physical_factor_analytic (E:=ℂ) (t:=id) (q:=fun _ i => windingCenter n+v i) _ _ ht (fun _ => analyticAt_const) _ hne
  intro i
  have hgi := hga ((mem_ball.mp (hp i)).trans_le (min_le_right _ _))
  exact hgi.comp_of_eq (f:=fun z : ℂ => (z,windingCenter n+v i)) (analyticAt_id.prod analyticAt_const) rfl

end
end LinIsing.UISDC.Negative
