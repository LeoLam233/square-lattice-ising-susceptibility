import IsingCommon.UISDCMixedSignAngles

/-! The two nearest-angle segments keep the strict mixed signs. At the
endpoint the first coefficient of the representing square is zero. -/
noncomputable section
namespace LinIsing.UISDC.WholeSpectrum
open Set Real
open scoped Topology

def point (x y u v : ℝ) : Coupling :=
  (((x:ℂ)+(y:ℂ)*Complex.I)/2,((u:ℂ)+(v:ℂ)*Complex.I)/2)

@[simp] theorem z_point (x y u v : ℝ) : z (point x y u v)=(x:ℂ)+(y:ℂ)*Complex.I := by
  unfold z point
  ring
@[simp] theorem w_point (x y u v : ℝ) : w (point x y u v)=(u:ℂ)+(v:ℂ)*Complex.I := by
  unfold w point
  ring

@[simp] theorem point_coordinates (K : Coupling) : point (z K).re (z K).im (w K).re (w K).im=K := by
  unfold point
  rw [Complex.re_add_im,Complex.re_add_im]
  ext1 <;> simp [z,w]

@[simp] theorem coordinates_re (a b : ℝ) : ((a:ℂ)+(b:ℂ)*Complex.I).re=a := by simp
@[simp] theorem coordinates_im (a b : ℝ) : ((a:ℂ)+(b:ℂ)*Complex.I).im=b := by simp

theorem positive_ratio {x y u : ℝ} (h : 0<cosh u^2*cos y^2-cosh x^2*sinh u^2) :
    |cosh x*tanh u|<1 := by
  have hcos : cos y^2≤1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) (abs_cos_le_one y) 2
  have hsq : (cosh x*sinh u)^2 < (cosh u)^2 := by
    nlinarith only [h,mul_le_mul_of_nonneg_left hcos (sq_nonneg (cosh u))]
  rw [tanh_eq_sinh_div_cosh,←mul_div_assoc,abs_div,abs_of_pos (cosh_pos _),div_lt_one (cosh_pos _)]
  exact (sq_lt_sq.mp hsq).trans_eq (abs_of_pos (cosh_pos _))

theorem endpoint_representation {x u y v : ℝ} (h : |cosh x*tanh u|<1) :
    point x (nearestPeak y) u (nearestZero v)∈spectrum := by
  let Y := nearestPeak y
  let V := nearestZero v
  let b := cos Y*(cosh x*tanh u)
  have hb : |b|≤1 := by
    dsimp only [b,Y]
    rw [abs_mul,abs_cos_peak,one_mul]
    exact h.le
  refine ⟨0,by norm_num,b,abs_le.mp hb,?_⟩
  have h₁ : sin Y=0 := sin_peak y
  have h₂ : cos V=0 := cos_zero v
  have he : cosh u*tanh u=sinh u := by rw [tanh_eq_sinh_div_cosh];field_simp
  simp only [A,S,T,z_point,w_point]
  change Complex.cosh ((x:ℂ)+Y*Complex.I)*Complex.cosh ((u:ℂ)+V*Complex.I) =
    Complex.sinh ((x:ℂ)+Y*Complex.I)*(0:ℝ)+Complex.sinh ((u:ℂ)+V*Complex.I)*(b:ℂ)
  simp only [Complex.cosh_add,Complex.sinh_add,Complex.cosh_mul_I,Complex.sinh_mul_I,
    ←Complex.ofReal_cos,←Complex.ofReal_sin,←Complex.ofReal_sinh,←Complex.ofReal_cosh,
    h₁,h₂,Complex.ofReal_zero,mul_zero,zero_mul,zero_add,add_zero]
  have he' := congrArg Complex.ofReal he
  dsimp only [b]
  simp only [Complex.ofReal_mul] at he' ⊢
  rw [←he']
  ring

/-- A connected strict-sign path cannot leave the spectral set. -/
theorem connected_no_frontier {s : Set Coupling} (hc : IsPreconnected s)
    (hn : ∀ K∈s,F₁ K*F₂ K≠0) {K : Coupling} (hm : K∈s) (hs : K∈spectrum) :
    s⊆spectrum := by
  have cover : s⊆interior spectrum ∪ spectrumᶜ := by
    intro J hJ
    by_cases hj : J∈spectrum
    · left
      by_contra hi
      exact hn J hJ (Frontier.frontier_endpoint ⟨subset_closure hj,hi⟩)
    · exact Or.inr hj
  have hd : Disjoint (interior spectrum) spectrumᶜ :=
    Set.disjoint_left.mpr (fun _ h h' => h' (interior_subset h))
  have hh := (IsPreconnected.subset_or_subset isOpen_interior Frontier.spectrum_isClosed.isOpen_compl
    hd cover hc).resolve_right (fun hh=>hh hm hs)
  exact hh.trans interior_subset

theorem positive_negative_mem (K : Coupling) (hp : 0<F₁ K) (hn : F₂ K<0) : K∈spectrum := by
  let x := (z K).re
  let y := (z K).im
  let u := (w K).re
  let v := (w K).im
  let c := fun t : ℝ=>point x (interp (nearestPeak y) y t) u (interp (nearestZero v) v t)
  have hc : Continuous c := by dsimp [c,point,interp];fun_prop
  have hs : ∀ t∈Icc (0:ℝ) 1,0<F₁ (c t) ∧ F₂ (c t)<0 := by
    intro t ht
    simp only [F₁,F₂,c,z_point,w_point,coordinates_re,coordinates_im]
    constructor
    · exact lt_of_lt_of_le hp (sub_le_sub_right
        (mul_le_mul_of_nonneg_left (peak_monotone y ht) (sq_nonneg (cosh u))) _)
    · exact lt_of_le_of_lt (sub_le_sub_right
        (mul_le_mul_of_nonneg_left (zero_monotone v ht) (sq_nonneg (cosh x))) _) hn
  have hpath : IsPreconnected (c '' Icc 0 1) := isPreconnected_Icc.image c hc.continuousOn
  have h₀ : c 0∈spectrum := by
    simpa only [c,interp_zero] using (endpoint_representation (y:=y) (v:=v) (positive_ratio hp))
  have hsubset := connected_no_frontier hpath (fun J ⟨t,ht,he⟩=>he ▸ mul_ne_zero (hs t ht).1.ne' (hs t ht).2.ne)
    (mem_image_of_mem c (left_mem_Icc.mpr (by norm_num : (0:ℝ)≤1))) h₀
  have he := hsubset (mem_image_of_mem c (right_mem_Icc.mpr (by norm_num : (0:ℝ)≤1)))
  simpa only [c,interp_one,x,y,u,v,point_coordinates] using he

theorem swap_spectral (K : Coupling) : K.swap∈spectrum ↔ K∈spectrum := by
  have ha : A K.swap=A K := mul_comm _ _
  constructor
  · rintro ⟨a,ha',b,hb,h⟩
    exact ⟨b,hb,a,ha',(ha.symm.trans h).trans (add_comm _ _)⟩
  · rintro ⟨a,ha',b,hb,h⟩
    exact ⟨b,hb,a,ha',(ha.trans h).trans (add_comm _ _)⟩

theorem mixed_sign_spectral (K : Coupling) (h : F₁ K*F₂ K≤0) : K∈spectrum := by
  rcases lt_or_eq_of_le h with h|h
  · rcases mul_neg_iff.mp h with h|h
    · exact positive_negative_mem K h.1 h.2
    · exact (swap_spectral K).mp (positive_negative_mem K.swap h.2 h.1)
  · exact Endpoint.endpoint_mem_spectrum K h

end LinIsing.UISDC.WholeSpectrum
