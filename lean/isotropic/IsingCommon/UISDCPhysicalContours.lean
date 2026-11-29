import IsingCommon.ManuscriptTori
import IsingCommon.UISDCAbsoluteSites

/-! The physical two-circle site integral at all safe radii off the spectrum. -/
noncomputable section
namespace LinIsing.UISDC.InteriorSite
open Complex Real Set Metric MeasureTheory ManuscriptContours
open scoped Topology BigOperators

private theorem reciprocal_ne {r R : ℝ} (hR : R<1) {n : ℕ} {v : Fin n→ℂ}
    (hv : v∈shell n r R) (i j : Fin n) : 1-v i*v j≠0 := by
  apply sub_ne_zero.mpr
  intro he
  have hh := congrArg norm he
  rw [norm_one,norm_mul] at hh
  have ht := mul_le_mul_of_nonneg_left ((hv j).2.trans hR.le) (norm_nonneg (v i))
  rw [mul_one] at ht
  exact (ht.trans_lt ((hv i).2.trans_lt hR)).ne hh.symm

theorem site_weight_differentiable {K : Coupling} {r R : ℝ} (hr : safeRadius K r) (hR : R<1)
    {n : ℕ} (a b : ℕ) {v w' : Fin n→ℂ} (hv : v∈shell n r R) (hw : w'∈shell n r R) :
    DifferentiableAt ℂ (fun X : (Fin n→ℂ) × (Fin n→ℂ) => siteWeight K n a b X.1 X.2) (v,w') := by
  have zv (i : Fin n) : v i ≠ 0 := norm_pos_iff.mp (hr.1.trans_le (hv i).1)
  have zw (i : Fin n) : w' i ≠ 0 := norm_pos_iff.mp (hr.1.trans_le (hw i).1)
  have den (i : Fin n) : dispersion K (v i) (w' i) ≠0 :=
    hr.2.2 _ _ (hv i).1 ((hv i).2.trans hR.le) (hw i).1 ((hw i).2.trans hR.le)
  have gapv := reciprocal_ne hR hv
  have gapw := reciprocal_ne hR hw
  unfold siteWeight pairH dispersion
  fun_prop (disch := first | apply zv | apply zw | apply gapv | apply gapw | apply den)

private theorem to_cube {n : ℕ} (G : (Fin n→ℝ)→ℂ) :
    (∫ θ in angularCube n,G θ)=∫ θ in angleBox n,G θ :=
  setIntegral_congr_set (Measure.univ_pi_Ioc_ae_eq_Icc (μ:=fun _ : Fin n => (volume : Measure ℝ)))

def torusCycle (K : Coupling) (n a b : ℕ) (r s : ℝ) : ℂ :=
  ∫ x in angleBox n,∫ y in angleBox n,
    siteWeight K n a b (torusPoint (fun _ => r) x) (torusPoint (fun _ => s) y)

theorem doubleSiteAt_eq_cycle (K : Coupling) (n a b : ℕ) (r : ℝ) :
    doubleSiteAt K r n a b=torusCycle K n a b r r/((n.factorial:ℂ)*(2*(π:ℂ))^(2*n)) := by
  unfold doubleSiteAt torusCycle
  rw [to_cube]
  congr 1
  apply integral_congr_ae (Filter.Eventually.of_forall _)
  intro x
  rw [to_cube]
  have hh (t : Fin n→ℝ) : circleValue r ∘ t = torusPoint (fun _ => r) t := funext (fun i => (circleMap_zero _ _).symm)
  simp_rw [hh]

private theorem const_shell {n : ℕ} {r R t : ℝ} (hr : 0<r) (ht : r≤t ∧ t≤R) (x : Fin n→ℝ) :
    torusPoint (fun _ => t) x∈shell n r R := torusPoint_shell hr (fun _ => ht) x

private theorem cycle_swap_order {K : Coupling} {r R : ℝ} (hr : safeRadius K r) (hR : R<1)
    {t s : ℝ} (ht : r≤t ∧ t≤R) (hs : r≤s ∧ s≤R) (n a b : ℕ) :
    torusCycle K n a b t s=∫ y in angleBox n,∫ x in angleBox n,
      siteWeight K n a b (torusPoint (fun _ => t) x) (torusPoint (fun _ => s) y) := by
  let X := Fin n→ℝ
  let F := fun p : X × X => siteWeight K n a b (torusPoint (fun _ => t) p.1) (torusPoint (fun _ => s) p.2)
  have hF : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro p
    have hmap : Continuous (fun q : X × X => (torusPoint (fun _ => t) q.1,torusPoint (fun _ => s) q.2)) := by
      unfold torusPoint
      fun_prop
    exact (site_weight_differentiable hr hR a b (const_shell hr.1 ht p.1) (const_shell hr.1 hs p.2)).continuousAt.comp (f:=fun q : X × X => (torusPoint (fun _ => t) q.1,torusPoint (fun _ => s) q.2)) hmap.continuousAt
  have hi : IntegrableOn F (angleBox n ×ˢ angleBox n) volume := hF.continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)
  rw [Measure.volume_eq_prod,IntegrableOn,←Measure.prod_restrict] at hi
  exact integral_integral_swap hi

/-- Move both distinct families of N physical circles in the common open
annulus. The statement refers to the exact normalized coefficient. -/
theorem double_site_safe_radii_ordered {K : Coupling} {r R : ℝ} (hr : safeRadius K r) (hR : R<1)
    (hle : r≤R) (n a b : ℕ) : doubleSiteAt K R n a b=doubleSiteAt K r n a b := by
  rw [doubleSiteAt_eq_cycle,doubleSiteAt_eq_cycle]
  congr 1
  have lo : r≤r ∧ r≤R := ⟨le_rfl,hle⟩
  have hi : r≤R ∧ R≤R := ⟨hle,le_rfl⟩
  calc
    torusCycle K n a b R R = torusCycle K n a b R r := by
      apply integral_congr_ae (Filter.Eventually.of_forall _)
      intro x
      apply all_coordinate_change (F:=fun v => siteWeight K n a b (torusPoint (fun _ => R) x) v) hr.1 hle
      intro v hv
      exact (site_weight_differentiable hr hR a b (const_shell hr.1 hi x) hv).comp v
        ((differentiableAt_const _).prodMk differentiableAt_id)
    _ = torusCycle K n a b r r := by
      rw [cycle_swap_order hr hR hi lo,cycle_swap_order hr hR lo lo]
      apply integral_congr_ae (Filter.Eventually.of_forall _)
      intro y
      apply all_coordinate_change (F:=fun v => siteWeight K n a b v (torusPoint (fun _ => r) y)) hr.1 hle
      intro v hv
      exact (site_weight_differentiable hr hR a b hv (const_shell hr.1 lo y)).comp
        (f:=fun v : Fin n→ℂ => (v,torusPoint (fun _ => r) y)) v (hasFDerivAt_prodMk_left (𝕜:=ℂ) v (torusPoint (fun _ => r) y)).differentiableAt

theorem double_site_independent {K : Coupling} {r s : ℝ} (hr : safeRadius K r) (hs : safeRadius K s)
    (n a b : ℕ) : doubleSiteAt K r n a b=doubleSiteAt K s n a b := by
  rcases le_total r s with h | h
  · exact (double_site_safe_radii_ordered hr hs.2.1 h n a b).symm
  · exact double_site_safe_radii_ordered hs hr.2.1 h n a b

theorem dispersion_swap (K : Coupling) (v w' : ℂ) : dispersion K.swap w' v=dispersion K v w' := by
  unfold dispersion A S T z w
  dsimp only [Prod.fst_swap,Prod.snd_swap]
  ring

theorem site_weight_swap (K : Coupling) (n a b : ℕ) (v w' : Fin n→ℂ) :
    siteWeight K.swap n b a w' v=siteWeight K n a b v w' := by
  unfold siteWeight
  simp_rw [dispersion_swap]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j _
    exact mul_comm _ _
  · apply Finset.prod_congr rfl
    intro i _
    rw [mul_comm (w' i^b)]

theorem safe_swap {K : Coupling} {r : ℝ} (h : safeRadius K r) : safeRadius K.swap r :=
  ⟨h.1,h.2.1,fun v w' hv₀ hv₁ hw₀ hw₁ => by
    rw [dispersion_swap];exact h.2.2 w' v hw₀ hw₁ hv₀ hv₁⟩

theorem double_site_swap {K : Coupling} {r : ℝ} (h : safeRadius K r) (n a b : ℕ) :
    doubleSiteAt K.swap r n b a=doubleSiteAt K r n a b := by
  rw [doubleSiteAt_eq_cycle,doubleSiteAt_eq_cycle]
  congr 1
  rw [cycle_swap_order (safe_swap h) h.2.1 (And.intro le_rfl le_rfl) (And.intro le_rfl le_rfl)]
  unfold torusCycle
  simp_rw [site_weight_swap]

theorem chosen_radius_of_safe {K : Coupling} {r : ℝ} (h : safeRadius K r) :
    safeRadius K (circleRadius K) := by
  have he : ∃ t,safeRadius K t := ⟨r,h⟩
  rw [circleRadius,dite_eq_left he]
  exact he.choose_spec

/-- Compact estimate directly on the varying physical radius in fullSiteSum.
The constants and open neighborhood are chosen before K, N, a and b. -/
theorem compact_chosen_site {L : Set Coupling} (hL : IsCompact L) (hLS : L⊆spectrumᶜ) :
    ∃ V : Set Coupling, IsOpen V ∧ L⊆V ∧ ∃ r>0,r<1 ∧ ∃ C>0,∃ κ>0,
      ∀ K∈V,∀ n a b : ℕ,‖doubleSiteAt K (circleRadius K) n a b‖≤
        C^n/(n.factorial:ℝ)*Real.exp (-κ*(n:ℝ)^2)*r^(n*(a+b)) := by
  obtain ⟨V,hV,hLV,r,hr,hr',c,hc,hd⟩ := SiteAnnulus.common_annular_gap hL hLS
  obtain ⟨A,hA,κ,hκ,h⟩ := fixed_double_site hr hr'
  refine ⟨V,hV,hLV,r,hr,hr',A/c,div_pos hA hc,κ,hκ,?_⟩
  intro K hK n a b
  have hs : safeRadius K r := ⟨hr,hr',fun v w' hv hv' hw hw' =>
    norm_pos_iff.mp (hc.trans_le (hd K hK v w' hv hv' hw hw'))⟩
  rw [double_site_independent (chosen_radius_of_safe hs) hs]
  exact h K c hc (fun v w' hv hw => hd K hK v w' hv.ge (hv.le.trans hr'.le) hw.ge (hw.le.trans hr'.le)) n a b

end LinIsing.UISDC.InteriorSite
