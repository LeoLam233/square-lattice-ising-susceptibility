import IsingCommon.ISOVerticalTaylor

/-! A real coordinate box for simultaneous variation of both the
energy and angle. The constants controlling the true vertical cubic
and the strictly positive energy damping are extracted before v,y. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric
open scoped Topology

def phaseComplexPoint (x r y h : ℝ) : ℂ × ℂ :=
  ((x:ℂ)+(y:ℂ)*I,(r:ℂ)+(h:ℂ)*I)

theorem phase_complex_box {x r : ℝ} {U : Set (ℂ × ℂ)} (hU : U∈𝓝 ((x:ℂ),(r:ℂ))) :
    ∃ δ>0, ∀ X R y h : ℝ, |X-x|<δ → |R-r|<δ → |y|<δ → |h|<δ → phaseComplexPoint X R y h∈U := by
  let F := fun t : (ℝ × ℝ) × (ℝ × ℝ) => phaseComplexPoint t.1.1 t.1.2 t.2.1 t.2.2
  have hF : Continuous F := by dsimp [F,phaseComplexPoint]; fun_prop
  have hp : F ((x,r),(0,0))=((x:ℂ),(r:ℂ)) := by simp [F,phaseComplexPoint]
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp (hF.continuousAt.preimage_mem_nhds (hp ▸ hU))
  refine ⟨δ,hδ,fun X R y h hX hR hy hh => @hsub ((X,R),(y,h)) ?_⟩
  change dist ((X,R),(y,h)) ((x,r),(0,0))<δ
  simpa [Prod.dist_eq,Real.dist_eq,max_lt_iff] using And.intro ⟨hX,hR⟩ ⟨hy,hh⟩

theorem local_vertical_cubic {x r : ℝ} (hx : 0<x) (h2 : x<2) (hr : |r|<endpointAngle x) :
    ∃ δ>0, ∃ M>0, ∀ X R h : ℝ, 0<X → X<2 → |R|<endpointAngle X →
      |X-x|<δ → |R-r|<δ → |h|<δ →
      |(liftedAngle (phaseComplexPoint X R 0 h)).im-h*phaseSlope X R|≤M*|h|^3 := by
  let Q := angularPartial (angularPartial (angularPartial liftedAngle))
  let p : ℂ × ℂ := ((x:ℂ),(r:ℂ))
  let M := ‖Q p‖+1
  have hM : 0<M := by dsimp [M]; positivity
  have ha := liftedAngle_analytic hx h2 hr
  have hq : ContinuousAt Q p := (angularPartial_analytic (angularPartial_analytic (angularPartial_analytic ha))).continuousAt
  have hB : ∀ᶠ u in 𝓝 p, ‖Q u‖<M := hq.norm.eventually_lt continuousAt_const (by dsimp [M]; linarith)
  obtain ⟨δ,hδ,hbox⟩ := phase_complex_box (U:={u | AnalyticAt ℂ liftedAngle u ∧ ‖Q u‖<M}) (ha.eventually_analyticAt.and hB)
  refine ⟨δ,hδ,M,hM,?_⟩
  intro X R h hX₀ hX₂ hRi hX hR hh
  have H (t : ℝ) (ht : t∈Icc (0:ℝ) 1) := hbox X R 0 (t*h) hX hR (by simpa using hδ)
    (by rw [abs_mul,abs_of_nonneg ht.1]; exact (mul_le_mul_of_nonneg_right ht.2 (abs_nonneg h) |>.trans_lt (by simpa using hh)))
  have P (t : ℝ) : phaseComplexPoint X R 0 (t*h)=((X:ℂ),(R:ℂ)+(t:ℂ)*((h:ℂ)*I)) := by simp [phaseComplexPoint,mul_assoc]
  have hA (t : ℝ) (ht : t∈Icc (0:ℝ) 1) := (H t ht).1
  have hQ (t : ℝ) (ht : t∈Icc (0:ℝ) 1) := (H t ht).2.le
  simpa [phaseComplexPoint] using vertical_imaginary_cubic hX₀ hX₂ hRi hM.le
    (fun t ht => P t ▸ hA t ht) (fun t ht => P t ▸ hQ t ht)

theorem inside_damping_vertical_deriv {x r h y : ℝ}
    (ha : AnalyticAt ℂ insidePhase (((x:ℂ)+(y:ℂ)*I)-cos ((r:ℂ)+(h:ℂ)*I))) :
    HasDerivAt (fun u : ℝ => (liftedAngle (phaseComplexPoint x r u h)).im)
      (deriv insidePhase (((x:ℂ)+(y:ℂ)*I)-cos ((r:ℂ)+(h:ℂ)*I))).re y := by
  let q := (r:ℂ)+(h:ℂ)*I
  let W := (x:ℂ)+(y:ℂ)*I-cos q
  have hline : HasDerivAt (fun z : ℂ => (x:ℂ)+z*I-cos q) I (y:ℂ) := by
    simpa using (((hasDerivAt_id (y:ℂ)).mul_const I).const_add (x:ℂ)).sub_const (cos q)
  have H := (ha.differentiableAt.hasDerivAt.comp (y:ℂ) hline).comp_ofReal
  have hi := imCLM.hasFDerivAt.comp_hasDerivAt y H
  change HasDerivAt (fun u : ℝ => (liftedAngle (phaseComplexPoint x r u h)).im) ((deriv insidePhase W)*I).im y at hi
  simpa [Complex.mul_im,W,q] using hi

theorem local_energy_damping {x r : ℝ} (hx : 0<x) (h2 : x<2) (hr : |r|<endpointAngle x) :
    ∃ δ>0, ∃ a>0, ∀ X R h y : ℝ, |X-x|<δ → |R-r|<δ → |h|<δ → 0≤y → y<δ →
      (liftedAngle (phaseComplexPoint X R y h)).im+a*y≤(liftedAngle (phaseComplexPoint X R 0 h)).im := by
  obtain ⟨hp,hπ,_⟩ := interior_phase hx h2 hr
  let ψ := boundaryPhase x r
  let p : ℂ × ℂ := ((x:ℂ),(r:ℂ))
  let W := fun p : ℂ × ℂ => p.1-cos p.2
  let a := (1/Real.sin ψ)/2
  have hs : 0<Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi hp hπ
  have ha : 0<a := by dsimp [a]; positivity
  have hv : W p=(Real.cos ψ:ℂ) := inside_spectral_boundary hx h2 hr
  have hφ : AnalyticAt ℂ insidePhase (W p) := hv ▸ insidePhase_at_angle_analytic hp hπ
  have hd : (deriv insidePhase (W p)).re= -(1/Real.sin ψ) := by
    rw [hv,(insidePhase_at_angle_deriv hp hπ).deriv]
    have he : (-(1/(Real.sin ψ:ℂ)):ℂ)=((-(1/Real.sin ψ):ℝ):ℂ) := by simp only [ofReal_neg,ofReal_div,ofReal_one]
    rw [he,ofReal_re]
  have hW : Continuous W := by dsimp [W]; fun_prop
  have hnear : ∀ᶠ u in 𝓝 p, AnalyticAt ℂ insidePhase (W u) := hW.continuousAt.tendsto.eventually hφ.eventually_analyticAt
  have hb : ∀ᶠ u in 𝓝 p, (deriv insidePhase (W u)).re< -a :=
    (Complex.continuous_re.continuousAt.comp (hφ.deriv.continuousAt.comp hW.continuousAt)).eventually_lt continuousAt_const
      (by change (deriv insidePhase (W p)).re< -a; rw [hd]; dsimp [a]; linarith [one_div_pos.mpr hs])
  obtain ⟨δ,hδ,hbox⟩ := phase_complex_box (U:={u | AnalyticAt ℂ insidePhase (W u) ∧ (deriv insidePhase (W u)).re< -a}) (hnear.and hb)
  refine ⟨δ,hδ,a,ha,?_⟩
  intro X R h y hX hR hh hy hyδ
  let F := fun t : ℝ => (liftedAngle (phaseComplexPoint X R t h)).im
  let F' := fun t : ℝ => (deriv insidePhase (W (phaseComplexPoint X R t h))).re
  have hh' (t : ℝ) (ht : t∈Icc 0 y) := hbox X R t h hX hR (by rw [abs_of_nonneg ht.1]; exact ht.2.trans_lt hyδ) hh
  have hg (t : ℝ) (ht : t∈Icc 0 y) : HasDerivAt F (F' t) t := inside_damping_vertical_deriv (hh' t ht).1
  rcases eq_or_lt_of_le hy with hy|hy
  · subst y; simp
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope F F' hy
    (fun t ht => (hg t ht).continuousAt.continuousWithinAt) (fun t ht => hg t (Ioo_subset_Icc_self ht))
  have hlt := (hh' t (Ioo_subset_Icc_self ht)).2
  rw [sub_zero,eq_div_iff hy.ne'] at he
  change F y+a*y≤F 0
  nlinarith [mul_lt_mul_of_pos_right hlt hy]

end
end LinIsing.ISO
