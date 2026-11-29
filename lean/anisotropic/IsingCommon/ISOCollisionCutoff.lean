import IsingCommon.ISORegularIntegral
import IsingCommon.ISOFiniteCharts

/-! Smooth nonnegative cutoffs in the genuine quadratic radial coordinate
of the constrained particle charts. All signed collision centers, even
off the diagonal grid, enter the finite disjoint family. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric MeasureTheory
open scoped Topology BigOperators

def centerVector (m : ℕ) (q : ℝ) : Fin m → ℝ := fun _ => q
def chartRadius {m : ℕ} (q : ℝ) (a : Fin m → ℝ) : ℝ := ‖realTangentMap (a-centerVector m q)‖
def chartQuadratic {m : ℕ} (q : ℝ) (a : Fin m → ℝ) : ℝ :=
  (∑ i,(a i-q)^2)+(∑ i,(a i-q))^2
def collisionCutoff {m : ℕ} (q R : ℝ) (a : Fin m → ℝ) : ℝ :=
  Real.smoothTransition ((2*R^2-2*chartQuadratic q a)/R^2)

theorem chartQuadratic_eq {m : ℕ} (q : ℝ) (a : Fin m → ℝ) : chartQuadratic q a=(chartRadius q a)^2 := by
  rw [chartRadius,←independentAngles_quadratic,tangentQ,Fin.sum_univ_castSucc]
  change _=(∑ i : Fin m, (Fin.snoc (α:=fun _ : Fin (m+1) => ℝ) (a-centerVector m q) (-∑ i,(a-centerVector m q) i) i.castSucc)^2)+
    (Fin.snoc (α:=fun _ : Fin (m+1) => ℝ) (a-centerVector m q) (-∑ i,(a-centerVector m q) i) (Fin.last m))^2
  simp [chartQuadratic,centerVector]; ring

theorem chartRadius_continuous {m : ℕ} (q : ℝ) : Continuous (chartRadius (m:=m) q) :=
  ((realTangentEquiv m).continuous.comp (continuous_id.sub continuous_const)).norm

theorem chartRadius_center (m : ℕ) (q : ℝ) : chartRadius q (centerVector m q)=0 := by
  unfold chartRadius
  rw [sub_self,show realTangentMap (0 : Fin m → ℝ)=0 from (realTangentLinearEquiv m).map_zero,norm_zero]

theorem coordinate_le_chartRadius {m : ℕ} (q : ℝ) (a : Fin m → ℝ) (i : Fin m) : |a i-q|≤chartRadius q a := by
  have h := PiLp.norm_apply_le (realTangentMap (a-centerVector m q) : AnglesEuclidean (m+1)) i.castSucc
  change ‖Fin.snoc (α:=fun _ : Fin (m+1) => ℝ) (a-centerVector m q) (-∑ j,(a-centerVector m q) j) i.castSucc‖≤_ at h
  simpa only [Fin.snoc_castSucc,Pi.sub_apply,centerVector,Real.norm_eq_abs] using! h

theorem collisionCutoff_smooth {d : ℕ∞} {m : ℕ} (q R : ℝ) : ContDiff ℝ d (collisionCutoff (m:=m) q R) := by
  unfold collisionCutoff
  apply Real.smoothTransition.contDiff.comp
  unfold chartQuadratic
  fun_prop

theorem collisionCutoff_range {m : ℕ} (q R : ℝ) (a : Fin m → ℝ) : 0≤collisionCutoff q R a ∧ collisionCutoff q R a≤1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem collisionCutoff_inside {m : ℕ} {q R : ℝ} (hR : 0<R) {a : Fin m → ℝ} (ha : chartRadius q a≤R/2) :
    collisionCutoff q R a=1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [one_le_div (sq_pos_of_pos hR),chartQuadratic_eq]
  have hb := pow_le_pow_left₀ (norm_nonneg (realTangentMap (a-centerVector m q))) ha 2
  change chartRadius q a^2≤(R/2)^2 at hb
  nlinarith [sq_nonneg R]

theorem collisionCutoff_outside {m : ℕ} {q R : ℝ} (hR : 0<R) {a : Fin m → ℝ} (ha : R≤chartRadius q a) :
    collisionCutoff q R a=0 := by
  apply Real.smoothTransition.zero_of_nonpos
  rw [chartQuadratic_eq]
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [pow_le_pow_left₀ hR.le ha 2]) (sq_nonneg _)

theorem eventual_chart_separation (S : Finset ℝ) : ∀ᶠ R in 𝓝[>] (0:ℝ),∀ q∈S,∀ p∈S,q≠p → 2*R < |q-p| := by
  apply (Filter.eventually_all_finset S).mpr
  intro q _
  apply (Filter.eventually_all_finset S).mpr
  intro p _
  by_cases h : q=p
  · exact Eventually.of_forall (fun _ hh => (hh h).elim)
  have hp : 0 < |q-p| := abs_pos.mpr (sub_ne_zero.mpr h)
  have hr : ∀ᶠ R in 𝓝[>] (0:ℝ),R < |q-p| /2 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos hp))
  filter_upwards [hr] with R hR using fun _ => by linarith

theorem small_charts_disjoint {m : ℕ} (hm : 0<m) {p q R : ℝ} (hs : 2*R < |q-p|) {a : Fin m → ℝ}
    (hp : chartRadius p a≤R) (hq : chartRadius q a≤R) : False := by
  let i : Fin m := ⟨0,hm⟩
  have h := abs_sub_le q (a i) p
  rw [abs_sub_comm q (a i)] at h
  linarith [coordinate_le_chartRadius p a i,coordinate_le_chartRadius q a i]

def regularCutoff {m : ℕ} (S : Finset ℝ) (R : ℝ) (a : Fin m → ℝ) : ℝ :=
  1-∑ q∈S,collisionCutoff q R a

def regularChartRegion (m : ℕ) (S : Finset ℝ) (R : ℝ) : Set (Fin m → ℝ) :=
  angularCube m ∩ ⋂ q∈S,{a | R/2≤chartRadius q a}

theorem regularChartRegion_compact (m : ℕ) (S : Finset ℝ) (R : ℝ) : IsCompact (regularChartRegion m S R) := by
  apply (cube_compact m).inter_right
  exact isClosed_iInter (fun q => isClosed_iInter (fun _ => isClosed_le continuous_const (chartRadius_continuous q)))

theorem regularChartRegion_excludes {m : ℕ} {S : Finset ℝ} {R q : ℝ} (hR : 0<R) (hq : q∈S) :
    centerVector m q∉regularChartRegion m S R := by
  intro h
  have he : R/2≤chartRadius q (centerVector m q) := mem_iInter₂.mp h.2 q hq
  rw [chartRadius_center] at he; linarith

theorem regularCutoff_smooth {d : ℕ∞} (m : ℕ) (S : Finset ℝ) (R : ℝ) : ContDiff ℝ d (regularCutoff (m:=m) S R) := by
  unfold regularCutoff
  exact contDiff_const.sub (ContDiff.sum (fun q _ => collisionCutoff_smooth q R))

theorem regularCutoff_only {m : ℕ} (hm : 0<m) {S : Finset ℝ} {R : ℝ} (hR : 0<R)
    (hs : ∀ q∈S,∀ p∈S,q≠p → 2*R < |q-p|) {q : ℝ} (hq : q∈S) {a : Fin m → ℝ} (ha : chartRadius q a≤R) :
    regularCutoff S R a=1-collisionCutoff q R a := by
  unfold regularCutoff
  rw [Finset.sum_eq_single_of_mem q hq]
  intro p hp he
  apply collisionCutoff_outside hR
  by_contra! h
  exact small_charts_disjoint hm (hs q hq p hp he.symm) h.le ha

theorem regularCutoff_properties {m : ℕ} (hm : 0<m) {S : Finset ℝ} {R : ℝ} (hR : 0<R)
    (hs : ∀ q∈S,∀ p∈S,q≠p → 2*R < |q-p|) (a : Fin m → ℝ) :
    (0≤regularCutoff S R a ∧ regularCutoff S R a≤1) ∧
      (a∈angularCube m → a∉regularChartRegion m S R → regularCutoff S R a=0) := by
  constructor
  · by_cases h : ∃ q∈S,chartRadius q a≤R
    · obtain ⟨q,hq,hh⟩ := h
      rw [regularCutoff_only hm hR hs hq hh]
      obtain ⟨h₀,h₁⟩ := collisionCutoff_range q R a
      constructor <;> linarith
    · push Not at h
      simp [regularCutoff,Finset.sum_eq_zero (fun q hq => collisionCutoff_outside hR (h q hq).le)]
  · intro ha hn
    by_contra hne
    apply hn
    refine ⟨ha,mem_iInter₂.mpr (fun q hq => ?_)⟩
    change R/2≤chartRadius q a
    by_contra! h
    have he := regularCutoff_only hm hR hs hq (h.le.trans (by linarith))
    rw [he,collisionCutoff_inside hR h.le,sub_self] at hne
    exact hne rfl

end
end LinIsing.ISO
