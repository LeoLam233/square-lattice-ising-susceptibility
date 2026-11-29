import IsingCommon.ISOCauchy
import IsingCommon.ISOAngularPoles

/-! Simultaneous complex translation of every angle on the compact
family of ISO 140–162. The common radius and entry bounds precede N. -/
namespace LinIsing.ISO

noncomputable section
open Set Metric Filter
open scoped Topology BigOperators

theorem compact_common_translation {P : Type*} [TopologicalSpace P] {K U : Set (P × ℂ)}
    (u : P → ℂ → ℂ) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hu : ContinuousOn (fun v : P × ℂ => u v.1 v.2) U)
    {d : ℝ} (hd : 0<d)
    (hgap : ∀ p z w, (p,z)∈K → (p,w)∈K → d ≤ ‖1-u p z*u p w‖) :
    ∃ r M : ℝ, 0 < r ∧ r < Real.pi/8 ∧ 0<M ∧ ∀ p z w, (p,z)∈K → (p,w)∈K →
      ∀ t : ℂ, ‖t‖ < 2*r → (p,z+t)∈U ∧ ‖z‖ ≤ M ∧ ‖u p (z+t)‖ ≤ M ∧
        d/2 < ‖1-u p (z+t)*u p (w+t)‖ := by
  let root := fun v : P × ℂ => u v.1 v.2
  obtain ⟨B,hB⟩ := hK.bddAbove_image (hu.mono hKU).norm
  obtain ⟨A,hA⟩ := hK.bddAbove_image (continuous_snd.norm.continuousOn : ContinuousOn (fun v : P × ℂ => ‖v.2‖) K)
  let M := max (max B A) 0 + 1
  have hBM : B<M := by dsimp [M]; linarith [le_max_left B A,le_max_left (max B A) 0]
  have hAM : A<M := by dsimp [M]; linarith [le_max_right B A,le_max_left (max B A) 0]
  have hM : 0<M := by dsimp [M]; linarith [le_max_right (max B A) 0]
  let first := fun (a : ((P × ℂ) × (P × ℂ)) × ℂ) => (a.1.1.1, a.1.1.2 + a.2)
  let second := fun (a : ((P × ℂ) × (P × ℂ)) × ℂ) => (a.1.2.1, a.1.2.2 + a.2)
  let G : Set (((P × ℂ) × (P × ℂ)) × ℂ) := {a | first a ∈ U ∧ ‖root (first a)‖<M ∧
    (‖1-root a.1.1*root a.1.2‖<d ∨ d/2<‖1-root (first a)*root (second a)‖)}
  have hfirst : Continuous first := by dsimp [first]; fun_prop
  have hsecond : Continuous second := by dsimp [second]; fun_prop
  have hsub : (K ×ˢ K) ×ˢ ({0} : Set ℂ) ⊆ interior G := by
    rintro ⟨⟨a,b⟩,t⟩ ⟨⟨ha,hb⟩,ht⟩
    have ht' : t=0 := ht
    subst t
    let x : ((P × ℂ) × (P × ℂ)) × ℂ := ((a,b),0)
    have hfa : first x=a := by simp [first,x]
    have hsb : second x=b := by simp [second,x]
    have ha' : ContinuousAt root a := hu.continuousAt (hU.mem_nhds (hKU ha))
    have hb' : ContinuousAt root b := hu.continuousAt (hU.mem_nhds (hKU hb))
    have hfU : ∀ᶠ y in 𝓝 x, first y∈U := hfirst.continuousAt (hU.mem_nhds (by simpa [hfa] using hKU ha))
    have hrt : ContinuousAt (fun y => root (first y)) x := (hfa ▸ ha' : ContinuousAt root (first x)).comp hfirst.continuousAt
    have hst : ContinuousAt (fun y => root (second y)) x := (hsb ▸ hb' : ContinuousAt root (second x)).comp hsecond.continuousAt
    have hlim : ‖root (first x)‖<M := by rw [hfa]; exact (hB (mem_image_of_mem _ ha)).trans_lt hBM
    have hnorm : ∀ᶠ y in 𝓝 x, ‖root (first y)‖ < M := hrt.norm.eventually_lt continuousAt_const hlim
    have hro : ContinuousAt (fun y : ((P × ℂ) × (P × ℂ)) × ℂ => root y.1.1) x := by
      change ContinuousAt (root ∘ fun y : ((P × ℂ) × (P × ℂ)) × ℂ => y.1.1) x
      apply ContinuousAt.comp
      · change ContinuousAt root a
        exact ha'
      · fun_prop
    have hso : ContinuousAt (fun y : ((P × ℂ) × (P × ℂ)) × ℂ => root y.1.2) x := by
      change ContinuousAt (root ∘ fun y : ((P × ℂ) × (P × ℂ)) × ℂ => y.1.2) x
      apply ContinuousAt.comp
      · change ContinuousAt root b
        exact hb'
      · fun_prop
    have hgood : ∀ᶠ y in 𝓝 x, ‖1-root y.1.1*root y.1.2‖<d ∨ d/2<‖1-root (first y)*root (second y)‖ := by
      by_cases h : ‖1-root a*root b‖<d
      · exact ((continuousAt_const.sub (hro.mul hso)).norm.eventually_lt continuousAt_const h).mono (fun _ hh => Or.inl hh)
      · have hd' : d/2<‖1-root (first x)*root (second x)‖ := by rw [hfa,hsb]; linarith
        exact (continuousAt_const.eventually_lt (continuousAt_const.sub (hrt.mul hst)).norm hd').mono (fun _ hh => Or.inr hh)
    rw [mem_interior_iff_mem_nhds]
    exact hfU.and (hnorm.and hgood)
  obtain ⟨W,V,_,hV,hKW,h0V,hWV⟩ := generalized_tube_lemma (hK.prod hK) isCompact_singleton isOpen_interior hsub
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (h0V (mem_singleton (0 : ℂ))))
  let r := min (δ/3) (Real.pi/16)
  refine ⟨r,M,lt_min (by positivity) (by positivity),lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos]),hM,?_⟩
  intro p z w hz hw t ht
  have htδ : ‖t‖<δ := by dsimp [r] at ht; linarith [min_le_left (δ/3) (Real.pi/16)]
  have hpair : (((p,z),(p,w)),t) ∈ G :=
    interior_subset (hWV ⟨hKW ⟨hz,hw⟩,hball (by simpa using htδ)⟩)
  exact ⟨hpair.1,(hA (mem_image_of_mem _ hz)).trans hAM.le,hpair.2.1.le,
    hpair.2.2.resolve_left (not_lt.mpr (hgap p z w hz hw))⟩

theorem translated_pairs_analytic {P : Type*} {p : P} {u : P → ℂ → ℂ}
    {n : ℕ} (q : Fin n → ℂ) {t : ℂ}
    (hu : ∀ i, AnalyticAt ℂ (u p) (q i+t))
    (hgap : ∀ i j, 1-u p (q i+t)*u p (q j+t) ≠ 0) :
    AnalyticAt ℂ (fun w => actualPairs (fun i => u p (q i+w)) (fun i => q i+w)) t := by
  unfold actualPairs pairProduct
  apply Finset.analyticAt_fun_prod
  intro j _
  apply Finset.analyticAt_fun_prod
  intro i _
  let v : Fin n := ⟨i.val, i.isLt.trans j.isLt⟩
  have hq (l : Fin n) : AnalyticAt ℂ (fun w : ℂ => q l+w) t := analyticAt_const.add analyticAt_id
  have hz (l : Fin n) : AnalyticAt ℂ (fun w : ℂ => anglePoint (q l+w)) t :=
    (by unfold anglePoint; fun_prop (disch := assumption))
  exact canceled_pair_analyticAt ((hu v).comp (hq v)) ((hu j).comp (hq j)) (hz v) (hz j)
    (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) (hgap v j)

end
end LinIsing.ISO
