import IsingCommon.ISOSeparantCollar
import IsingCommon.ISOSchwarzTrace
import IsingCommon.ISOMesh

/-! Source 509–517. At each selected resonance the same differentiated
identity and the same ray force the continuous trace to vanish.
Density, Schwarz reflection, and continuation return the zero germ to
the original temperature. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric MvPolynomial
open scoped Topology BigOperators

theorem trace_zero_on_selected_ray {F D R : ℂ → ℂ} {x ε : ℝ} (he : 0<ε) {c : ℂ}
    (hF : Tendsto F (𝓝[openUpper] (x:ℂ)) (𝓝 c))
    (hId : ∀ᶠ E in 𝓝[openUpper] (x:ℂ),F E*D E+R E=0)
    (hD : Tendsto (fun t => ‖D (ray x ε t)‖) (𝓝[>] (0:ℝ)) atTop)
    (hR : boundedOnRay R x ε) : c=0 := by
  by_contra hn
  obtain ⟨B,hB⟩ := hR
  have hc : 0<‖c‖/2 := half_pos (norm_pos_iff.mpr hn)
  have h := tilted_ray_upper (x:=x) he
  have hl := (hF.comp h).norm.eventually_const_lt (half_lt_self (norm_pos_iff.mpr hn))
  have hg := (hD.const_mul_atTop hc).eventually (eventually_gt_atTop B)
  have bad := (h.eventually hId).and (hB.and (hl.and hg))
  obtain ⟨t,hi,hb,hl,hh⟩ := bad.exists
  have hprod : F (ray x ε t)*D (ray x ε t)= -R (ray x ε t) := eq_neg_of_add_eq_zero_left hi
  have hnorm := congrArg norm hprod
  rw [norm_mul,norm_neg] at hnorm
  exact (not_lt_of_ge hb) (lt_of_lt_of_le hh ((mul_le_mul_of_nonneg_right hl.le (norm_nonneg _)).trans_eq hnorm))

theorem continuous_zero_from_high_collisions {p : Phase} {o : Observable} {J a b : ℝ} {r : ℕ} {P : MvPolynomial (Fin (r+2)) ℂ}
    (hD : denseHighOrderEnergies p r a b) (hP : prolongationOnCollar p o J a b r P) {T : ℝ → ℂ}
    (hC : ContinuousOn T (Ioo a b))
    (hT : ∀ x∈Ioo a b,Tendsto (fun E => separantValue r P (susceptibilityGerm p J o) (collarCoordinate p o E))
      (𝓝[openUpper] (x:ℂ)) (𝓝 (T x))) : ∀ x∈Ioo a b,T x=0 := by
  intro x hx
  by_contra hn
  have hn' := (hC.continuousAt (isOpen_Ioo.mem_nhds hx)).eventually_ne hn
  obtain ⟨d,hd,hU⟩ := Metric.mem_nhds_iff.mp hn'
  let w := min d (min (x-a) (b-x))/2
  have hw : 0<w := half_pos (lt_min hd (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)))
  have h₁ : w<d := (half_lt_self (by dsimp [w] at hw; linarith : 0<min d (min (x-a) (b-x)))).trans_le (min_le_left _ _)
  have h₂ : w<x-a := (half_lt_self (by dsimp [w] at hw; linarith : 0<min d (min (x-a) (b-x)))).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have h₃ : w<b-x := (half_lt_self (by dsimp [w] at hw; linarith : 0<min d (min (x-a) (b-x)))).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨y,hy,hg,n,hn,hk⟩ := hD (x-w) (x+w) (by linarith) (by linarith) (by linarith)
  have hyI : y∈Ioo a b := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hyB : y∈Metric.ball x d := by rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith [hy.1,hy.2]
  obtain ⟨R,hId,hRay⟩ := hP (criticalOrder n) hk
  obtain ⟨ε,hε,hGrowth,_,hR⟩ := hRay y hyI hg n hn rfl
  exact (hU hyB) (trace_zero_on_selected_ray hε (hT y hyI) (hId y hyI) hGrowth hR)

theorem zero_upper_interval_returns {p : Phase} (o : Observable) {x₀ a b : ℝ}
    (hx₀ : x₀∈realInterval p) (ha : 0<a) (hab : a<b) {F : ℂ → ℂ}
    (hA : AnalyticOnNhd ℂ (fun E => F (collarCoordinate p o E)) positiveEnergyRegion)
    (hT : ∀ x∈Ioo a b,Tendsto (fun E => F (collarCoordinate p o E)) (𝓝[openUpper] (x:ℂ)) (𝓝 0)) :
    F=ᶠ[𝓝 (initialCoordinate x₀ o)] fun _ => 0 := by
  let c := (a+b)/2
  let R := (b-a)/4
  have hR : 0<R := by dsimp [R]; linarith
  have hReal {z : ℂ} (h : z∈Metric.ball (c:ℂ) R) : z.re∈Ioo a b := by
    have hd := (abs_re_le_norm (z-(c:ℂ))).trans_lt (show ‖z-(c:ℂ)‖<R from (dist_eq_norm z (c:ℂ)) ▸ h)
    simp only [Complex.sub_re,Complex.ofReal_re,abs_lt] at hd
    dsimp [c,R] at hd
    constructor <;> linarith [hd.1,hd.2]
  let U := Metric.ball (c:ℂ) R∩openUpper
  have hU : U⊆positiveEnergyRegion := fun z hz => Or.inr ⟨ha.trans (hReal hz.1).1,hz.2⟩
  have hZ := schwarz_reflect_zero_trace hR (fun z hz => hA z (hU hz)) (fun y hy => hT y (hReal hy))
  let z := (c:ℂ)+(R/2:ℝ)*I
  have hz : z∈U := by
    constructor
    · rw [Metric.mem_ball,dist_eq_norm]
      simp only [z,add_sub_cancel_left,norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (half_pos hR)]
      exact half_lt_self hR
    · change 0<z.im
      simpa [z,Complex.mul_im] using half_pos hR
  have hopen : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  apply zero_collar_returns o hx₀
  apply hA.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const) positive_region_geometry.2 (hU hz)
  exact Filter.eventually_of_mem (hopen.mem_nhds hz) (fun z hz => hZ hz)

theorem physical_separant : SeparantContract := by
  intro p o J x₀ hJ hx₀ r P
  dsimp only
  intro hP
  obtain ⟨a,b,ha,hab,hb,T,hC,hT⟩ := physical_polynomial_trace p o hJ r (pderiv (Fin.last (r+1)) P)
  have hd := dense_arbitrarily_high_first_order p r ha hb
  have hp := physical_prolongation_collar p o hJ hx₀ ha hb P hP.2.1
  have hZ := continuous_zero_from_high_collisions hd hp hC hT
  refine ⟨least_separant_germ_nonzero hP,⟨a,b,ha,hab,hb,hd,hp,T,hC,hT,hZ⟩,?_⟩
  apply zero_upper_interval_returns o hx₀ ha hab (separant_collar_analytic p o J P)
  intro x hx
  simpa only [separantValue,hZ x hx] using hT x hx

theorem physical_no_germ_relation {p : Phase} (o : Observable) {J x₀ : ℝ} (hJ : 0<J) (hx : x₀∈realInterval p) :
    ¬hasGermRelation (susceptibilityGerm p J o) (initialCoordinate x₀ o) := by
  intro h
  obtain ⟨r,P,hP⟩ := least_relation_exists h
  have H := physical_separant p o J x₀ hJ hx r P hP
  exact H.1 H.2.2

theorem physical_reduced_dt : ReducedDTContract :=
  fun _ _ hx => physical_no_germ_relation .reduced (J:=1) zero_lt_one hx

theorem physical_field_dt : PhysicalDTContract :=
  fun _ hJ _ _ hx => physical_no_germ_relation .physical hJ hx

end
end LinIsing.ISO
