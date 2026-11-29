import IsingCommon.UISDCLocalOneSidedTransport
import IsingCommon.UISDCLocalInwardHolomorphy
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-! The negative odd all-orders clause of the noncollinear collar applies
to the actual edge by the local change h=b+B(t)t.  The curve is generally
not the inward normal of its h-chart.  We use the whole upper half-collar. -/

namespace LinIsing.UISDC.Negative.Transport
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators

def singletonCollar (b δ : ℝ) (A : ℂ→ℂ) (sheet : ℤ) : Collar.Family 0 where
  a := b-δ
  b := b+δ
  center := fun i=>Fin.elim0 i
  polyradius := fun i=>Fin.elim0 i
  chart := fun h _=>A h
  negativeEndpoint := true
  logSheet := sheet

theorem singleton_parameter (b δ : ℝ) (A : ℂ→ℂ) (sheet : ℤ) (u : Fin 0→ℂ) :
    u∈Collar.parameterSet (singletonCollar b δ A sheet) :=
  fun i _=>Fin.elim0 i

theorem singleton_admissible {b : ℝ} (hb₀ : -1<b) (hb₁ : b<1) {A : ℂ→ℂ}
    (ha : AnalyticAt ℂ A (b:ℂ)) (hi : (A b).im<0) (sheet : ℤ) :
    ∃ δ>0,Collar.Admissible (singletonCollar b δ A sheet) := by
  let β := -(A b).im/2
  have hβ : 0<β := by dsimp only [β];linarith only [hi]
  have hneg := (continuous_im.continuousAt.comp ha.continuousAt).eventually
    (Iio_mem_nhds (show (A b).im< -β by dsimp only [β];linarith only [hi]))
  have hnorm := ha.continuousAt.norm.eventually (Iio_mem_nhds (show ‖A b‖<‖A b‖+1 by linarith))
  obtain ⟨r,hr,ht⟩ := Metric.mem_nhds_iff.mp (ha.eventually_analyticAt.and (hneg.and hnorm))
  let δ := min (r/2) (min ((b+1)/2) ((1-b)/2))
  have hd : 0<δ := lt_min (half_pos hr) (lt_min (by linarith only [hb₀]) (by linarith only [hb₁]))
  have h₁ := min_le_left (r/2) (min ((b+1)/2) ((1-b)/2))
  have h₂ := (min_le_right (r/2) (min ((b+1)/2) ((1-b)/2))).trans (min_le_left _ _)
  have h₃ := (min_le_right (r/2) (min ((b+1)/2) ((1-b)/2))).trans (min_le_right _ _)
  change δ≤r/2 at h₁
  change δ≤(b+1)/2 at h₂
  change δ≤(1-b)/2 at h₃
  have hreal {x : ℝ} (hx : x∈Icc (b-δ) (b+δ)) : (x:ℂ)∈ball (b:ℂ) r := by
    rw [mem_ball,Complex.isometry_ofReal.dist_eq,Real.dist_eq,abs_lt]
    exact ⟨by linarith only [hx.1,h₁,hr],by linarith only [hx.2,h₁,hr]⟩
  let U := (ball (b:ℂ) r)×ˢ (univ : Set (Fin 0→ℂ))
  refine ⟨δ,hd,?_,?_,?_,(fun i=>Fin.elim0 i),⟨U,isOpen_ball.prod isOpen_univ,?_,?_,‖A b‖+1,?_⟩,
    β,hβ,?_⟩
  · change -1<b-δ;linarith only [h₂,hb₀]
  · change b-δ≤b+δ;linarith only [hd]
  · change b+δ<1;linarith only [h₃,hb₁]
  · rintro ⟨x,u⟩ ⟨⟨v,hv,rfl⟩,_⟩
    exact ⟨hreal hv,mem_univ _⟩
  · intro x hx
    exact ((ht hx.1).1.differentiableAt.comp x differentiableAt_fst).differentiableWithinAt
  · intro x hx;exact (ht hx.1).2.2.le
  · intro x hx u _
    have H : (A (x:ℂ)).im < -β := (ht (hreal hx)).2.1
    change β≤(-1:ℝ)*(A x).im
    linarith only [H]

/-- This is an equality of the actual normalized sums, including N=1
and every positive odd index.  The totalized sum equality is just an
injective reindexing of all nonzero terms of the same series. -/
theorem singleton_odd_series (b δ : ℝ) (A : ℂ→ℂ) (sheet : ℤ) (z : ℂ) (u : Fin 0→ℂ) :
    Collar.mixedTail (singletonCollar b δ A sheet) 1 z u=
      ∑' m : ℕ,Angular.noncollinearCoefficient (2*m+1) z (A z) (chosenLog sheet (A z)) true := by
  let v := fun N : ℕ=>if Collar.keep (Collar.physicalParity 1) 1 N then
    Angular.noncollinearCoefficient N z (A z) (chosenLog sheet (A z)) true else 0
  let idx := fun m : ℕ=>2*m+1
  have hi : Function.Injective idx := by intro i j h;dsimp only [idx] at h;omega
  have hskip (m : ℕ) (h : v m≠0) : m∈Set.range idx := by
    by_contra hno
    apply h
    have hva : m%2≠1 := by
      intro ho
      apply hno
      exact ⟨m/2,by dsimp only [idx];omega⟩
    simp [v,Collar.keep,Collar.physicalParity,hva]
  change (∑' m,v m)=_
  rw [←hi.tsum_eq hskip]
  apply tsum_congr
  intro m
  have hodd : (2*m+1)%2=1 := by omega
  have hpos : 1≤2*m+1 := by omega
  simp [v,idx,Collar.keep,Collar.physicalParity,hodd,hpos]

theorem edge_energy_coordinate {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ}
    (hη : η∈parameterSet F) :
    let b := Real.cos (phase F)
    let B := fun t=>F.chart t η
    let h := fun t=>(b:ℂ)+B t*t
    let u : Fin 0→ℂ := fun i=>Fin.elim0 i
    ∃ δ>0,∃ A : ℂ→ℂ,Collar.Admissible (singletonCollar b δ A F.logSheet) ∧
      AnalyticAt ℂ h 0 ∧ h 0=(b:ℂ) ∧ deriv h 0=B 0 ∧
      ∀ᶠ t in 𝓝 (0:ℂ),full F η t=Collar.mixedTail (singletonCollar b δ A F.logSheet) 1 (h t) u := by
  let b := Real.cos (phase F)
  let B := fun t=>F.chart t η
  let h := fun t : ℂ=>(b:ℂ)+B t*t
  have hB : AnalyticAt ℂ B 0 := admissible_chart_analytic hF hη
  have ha : AnalyticAt ℂ h 0 := analyticAt_const.add (hB.mul analyticAt_id)
  have h0 : h 0=(b:ℂ) := by simp [h]
  have hh : deriv h 0=B 0 := by
    have H := (hB.differentiableAt.hasDerivAt.fun_mul (hasDerivAt_id' (0:ℂ))).const_add (b:ℂ)
    simpa only [h,B,mul_zero,zero_add,mul_one] using H.deriv
  have hB₀ := Complex.slitPlane_ne_zero (admissible_chart_slit hF hη)
  let H := ha.hasStrictDerivAt
  let φ := H.localInverse _ _ _ (hh.symm ▸ hB₀)
  have hφ : AnalyticAt ℂ φ (b:ℂ) := h0 ▸ ha.analyticAt_localInverse (hh.symm ▸ hB₀)
  have hleft : ∀ᶠ t in 𝓝 (0:ℂ),φ (h t)=t := H.eventually_left_inverse (hh.symm ▸ hB₀)
  have hφb : φ b=0 := by simpa only [h0] using hleft.self_of_nhds
  let A := fun w=>B (φ w)
  have hA : AnalyticAt ℂ A (b:ℂ) := hB.comp_of_eq hφ hφb
  have hneg : (B 0).im<0 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,β,hβ,hm⟩ := hF
    exact (hm η hη).trans_lt (neg_lt_zero.mpr hβ)
  have hAb : A b=B 0 := congrArg B hφb
  obtain ⟨hφ₀,hφπ⟩ := admissible_phase_bounds hF
  have hb₀ : -1<b := by
    have H := Real.strictAntiOn_cos ⟨hφ₀.le,hφπ.le⟩ ⟨Real.pi_pos.le,le_rfl⟩ hφπ
    simpa only [Real.cos_pi,b] using H
  have hb₁ : b<1 := by
    have H := Real.strictAntiOn_cos ⟨le_rfl,Real.pi_pos.le⟩ ⟨hφ₀.le,hφπ.le⟩ hφ₀
    simpa only [Real.cos_zero,b] using H
  obtain ⟨δ,hδ,hvalid⟩ := singleton_admissible hb₀ hb₁ hA (hAb.symm ▸ hneg) F.logSheet
  refine ⟨δ,hδ,A,hvalid,ha,h0,hh,?_⟩
  filter_upwards [hleft] with t ht
  rw [singleton_odd_series]
  change (∑' m : ℕ,Angular.noncollinearCoefficient (2*m+1) (h t) (B t) (chosenLog F.logSheet (B t)) true)=_
  have hab : A (h t)=B t := congrArg B ht
  rw [hab]

end
end LinIsing.UISDC.Negative.Transport
