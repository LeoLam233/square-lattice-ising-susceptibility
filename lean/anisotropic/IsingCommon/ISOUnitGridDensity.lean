import IsingCommon.ISOInverseEnergy

/-! Every unit-circle neighborhood contains a nonaxis point lying over
an allowed energy, on its correct signed mesh. The omitted axes are
included by density at the end. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric
open scoped Topology

theorem off_axes_near_unit {z : ℂ} (hz : ‖z‖=1) {U : Set ℂ} (hU : U∈𝓝 z) :
    ∃ w∈U,offUnitAxes w := by
  by_cases hn : z^4=1
  · let u := fun t : ℝ => z*anglePoint (t:ℂ)
    have hc : Continuous u := by unfold u anglePoint; fun_prop
    have ht : Tendsto u (𝓝[>] (0:ℝ)) (𝓝 z) := by
      simpa [u,anglePoint] using (hc.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    have hs : ∀ᶠ (t : ℝ) in 𝓝[>] (0:ℝ),t<Real.pi/4 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity))
    have hp : ∀ᶠ (t : ℝ) in 𝓝[>] (0:ℝ),0<t := self_mem_nhdsWithin
    obtain ⟨t,⟨hm,ht0⟩,ht1⟩ := (((ht.eventually hU).and hp).and hs).exists
    have hunit : ‖anglePoint (t:ℂ)‖=1 := by simp [anglePoint]
    refine ⟨u t,hm,by simp only [u,norm_mul,hz,hunit,one_mul],?_⟩
    intro h
    change (z*anglePoint (t:ℂ))^4=1 at h
    rw [mul_pow,hn,one_mul] at h
    have hθ : (anglePoint (t:ℂ))^4=Complex.exp ((4*t:ℝ)*I) := by
      unfold anglePoint
      rw [←Complex.exp_nat_mul]
      congr 1
      push_cast; ring
    rw [hθ] at h
    have hs' : 0<Real.sin (4*t) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hi := congrArg Complex.im h
    rw [Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin] at hi
    simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,Complex.I_re,Complex.I_im,mul_one,mul_zero,zero_add,add_zero,Complex.one_im] at hi
    linarith
  · exact ⟨z,mem_of_mem_nhds hU,hz,hn⟩

theorem admitted_near_energy (p : Phase) (σ : Sign) (hσ : admittedSign p σ) {x : ℝ} (hx : 0<x) (h₂ : x<2)
    {P : ℝ → Prop} (hP : ∀ᶠ y in 𝓝 x,P y) : ∃ y,P y ∧ admittedGridEnergy p σ y := by
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hP
  let d := min r (min x (2-x))/2
  have hd : 0<d := half_pos (lt_min hr (lt_min hx (sub_pos.mpr h₂)))
  have hᵣ : d<r := (half_lt_self (lt_min hr (lt_min hx (sub_pos.mpr h₂)))).trans_le (min_le_left _ _)
  have h₀ : d<x := (half_lt_self (lt_min hr (lt_min hx (sub_pos.mpr h₂)))).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have h₂' : d<2-x := (half_lt_self (lt_min hr (lt_min hx (sub_pos.mpr h₂)))).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨y,hy,_,hg⟩ := grid_hits_avoiding_finite p σ hσ ∅ (a:=x-d) (b:=x+d) (by linarith) (by linarith) (by linarith)
  refine ⟨y,hball ?_,hg⟩
  rw [mem_ball,Real.dist_eq,abs_lt]
  constructor <;> linarith [hy.1,hy.2]

theorem true_grid_in_unit_neighborhood (p : Phase) {s : ℂ} (hs : ‖s‖=1) {U : Set ℂ} (hU : IsOpen U) (hsU : s∈U) :
    ∃ z∈U,offUnitAxes z ∧ ∃ (neg : Bool) (x : ℝ),
      admittedGridEnergy p (criticalCharacter p neg) x ∧ energy z=(signedBoundaryEnergy neg x:ℂ) := by
  obtain ⟨s₀,hs₀,ha⟩ := off_axes_near_unit hs (hU.mem_nhds hsU)
  let r := 2*s₀.re
  let neg : Bool := decide (r<0)
  let x := |r|
  have hsg : signedBoundaryEnergy neg x=r := by by_cases h : r<0 <;> simp [signedBoundaryEnergy,neg,x,h,abs_of_neg,abs_of_nonneg,le_of_not_gt]
  obtain ⟨φ,hφ,hφ₀,hφR,_⟩ := inverse_energy_chart ha
  let β := fun y : ℝ => (signedBoundaryEnergy neg y:ℂ)
  have hb : Continuous β := by cases h : neg <;> simp [β,signedBoundaryEnergy,h] <;> fun_prop
  have hβ₀ : β x=energy s₀ := by rw [energy_on_unit ha.1]; dsimp [β]; rw [hsg]; simp [r]
  have hβ : Tendsto β (𝓝 x) (𝓝 (energy s₀)) := hβ₀ ▸ hb.continuousAt.tendsto
  let w := fun y => φ (β y)
  have hw : Tendsto w (𝓝 x) (𝓝 s₀) := hφ₀ ▸ hφ.continuousAt.tendsto.comp hβ
  have hneq : {z : ℂ | z^4≠1 ∧ z.im≠0}∈𝓝 s₀ :=
    ((isOpen_ne_fun (continuous_id.pow 4) continuous_const).inter (isOpen_ne_fun continuous_im continuous_const)).mem_nhds ⟨ha.2,off_axes_im ha⟩
  have H : ∀ᶠ y in 𝓝 x,w y∈U ∧ offUnitAxes (w y) ∧ energy (w y)=β y := by
    filter_upwards [hw.eventually (hU.mem_nhds hs₀),hw.eventually hneq,hβ.eventually hφR] with y hu hq he
    have hsign := energy_im_sign (s:=w y) hq.2
    have hi : (energy (w y)).im=0 := by rw [show energy (w y)=β y from he]; exact Complex.ofReal_im _
    rw [hi,zero_mul] at hsign
    have h1 : ‖w y‖=1 := le_antisymm (le_of_not_gt (fun h => (lt_irrefl 0) (hsign.2.mpr h))) (le_of_not_gt (fun h => (lt_irrefl 0) (hsign.1.mpr h)))
    exact ⟨hu,⟨h1,hq.1⟩,he⟩
  obtain ⟨hy,h₂⟩ := off_axes_energy_data ha
  obtain ⟨y,⟨hu,hw',he⟩,hgrid⟩ := admitted_near_energy p _ (critical_character_admitted p neg) (x:=x) hy h₂ H
  exact ⟨w y,hu,hw',neg,y,hgrid,he⟩

end
end LinIsing.ISO
