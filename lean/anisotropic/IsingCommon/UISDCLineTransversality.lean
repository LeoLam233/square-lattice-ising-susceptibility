import IsingCommon.UISDCRegularIncidence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The logarithmic derivative on the prescribed physical line, including
the distinct dimensional factors for the two choices of transfer axis. -/
noncomputable section
namespace LinIsing.UISDC.Lines
open Set Complex Filter
open scoped Topology

def lineRatio (c d e : ℝ) (t : ℂ) :=
  Endpoint.ratio ((c:ℂ)*t) (((e*d:ℝ):ℂ)*t)

def lineEdge (c d e : ℝ) (t : ℂ) :=
  (Complex.cosh ((c:ℂ)*t)*Complex.cosh ((d:ℂ)*t)-
    (e:ℂ)*Complex.sinh ((d:ℂ)*t))/Complex.sinh ((c:ℂ)*t)

private theorem exp_shift_ne {s : ℂ} (h : Complex.sinh s≠0) :
    Complex.exp s-1≠0 ∧ Complex.exp s+1≠0 := by
  have hh := Endpoint.ratio_ne_zero h 0
  constructor <;> intro hx <;> apply hh <;> simp [Endpoint.ratio,hx]

theorem line_ratio_derivative (c d e : ℝ) {t : ℂ}
    (ht : Complex.sinh ((c:ℂ)*t)≠0) :
    HasDerivAt (lineRatio c d e)
      (lineRatio c d e t*(((e*d:ℝ):ℂ)+(c:ℂ)/Complex.sinh ((c:ℂ)*t))) t := by
  let k : ℂ := (e*d:ℝ)
  let u : ℂ := Complex.exp ((c:ℂ)*t)
  have h₁ : HasDerivAt (fun x : ℂ=>Complex.exp ((c:ℂ)*x)) (u*c) t := by
    simpa [u] using ((hasDerivAt_id t).const_mul (c:ℂ)).cexp
  have h₂ : HasDerivAt (fun x : ℂ=>Complex.exp (k*x)) (Complex.exp (k*t)*k) t := by
    simpa using ((hasDerivAt_id t).const_mul k).cexp
  have hu : u≠0 := Complex.exp_ne_zero _
  obtain ⟨hm,hp⟩ := exp_shift_ne ht
  change u-1≠0 at hm
  change u+1≠0 at hp
  have hs : Complex.sinh ((c:ℂ)*t)=(u-1)*(u+1)/(2*u) := by
    rw [Complex.sinh,Complex.exp_neg]
    change (u-u⁻¹)/2=_
    field_simp
    ring
  have hd := h₂.mul ((h₁.sub_const 1).div (h₁.add_const 1) hp)
  convert hd using 1
  · rfl
  change Complex.exp (k*t)*((u-1)/(u+1))*(k+(c:ℂ)/Complex.sinh ((c:ℂ)*t))=_
  rw [hs]
  change _=Complex.exp (k*t)*k*((u-1)/(u+1))+
    Complex.exp (k*t)*((u*c*(u+1)-(u-1)*(u*c))/(u+1)^2)
  field_simp
  ring

theorem joukowski_on_line {e : ℝ} (he : |e|=1) (c d : ℝ) {t : ℂ}
    (ht : Complex.sinh ((c:ℂ)*t)≠0) :
    (lineRatio c d e t+(lineRatio c d e t)⁻¹)/2=lineEdge c d e t := by
  rcases abs_choice e with hee|hee
  · have : e=1 := hee.symm.trans he
    subst e
    simpa [lineRatio,lineEdge] using Endpoint.ratio_joukowski ht ((d:ℂ)*t)
  · have : e= -1 := by linarith
    subst e
    simpa [lineRatio,lineEdge] using Endpoint.ratio_joukowski ht (-((d:ℂ)*t))

theorem line_edge_derivative {e : ℝ} (he : |e|=1) (c d : ℝ) {t : ℂ}
    (ht : Complex.sinh ((c:ℂ)*t)≠0) :
    HasDerivAt (lineEdge c d e)
      (((lineRatio c d e t-(lineRatio c d e t)⁻¹)/2)*
       (((e*d:ℝ):ℂ)+(c:ℂ)/Complex.sinh ((c:ℂ)*t))) t := by
  let R := lineRatio c d e
  let w : ℂ := ((e*d:ℝ):ℂ)+(c:ℂ)/Complex.sinh ((c:ℂ)*t)
  have hn : R t≠0 := Endpoint.ratio_ne_zero ht _
  have h : HasDerivAt R (R t*w) t := line_ratio_derivative c d e ht
  have hd := (h.add (h.inv hn)).div_const 2
  have hc : Continuous (fun x : ℂ=>Complex.sinh ((c:ℂ)*x)) := by fun_prop
  have hn' : ∀ᶠ x in 𝓝 t, Complex.sinh ((c:ℂ)*x)≠0 := hc.continuousAt.eventually_ne ht
  have heq : lineEdge c d e =ᶠ[𝓝 t] (fun x=>(R x+(R x)⁻¹)/2) :=
    hn'.mono fun _ hx=>(joukowski_on_line he c d hx).symm
  have hh := hd.congr_of_eventuallyEq heq
  convert hh using 1
  change (R t-(R t)⁻¹)/2*w = _
  field_simp
  ring

private theorem realpart_sinh (z : ℂ) :
    (Complex.sinh z).re=Real.sinh z.re * Real.cos z.im := by
  have h : Complex.sinh z=Complex.sinh ((z.re:ℂ)+z.im*Complex.I) :=
    congrArg _ (Complex.re_add_im z).symm
  rw [h,Complex.sinh_add,Complex.cosh_mul_I,Complex.sinh_mul_I]
  simp only [← Complex.ofReal_sinh,← Complex.ofReal_cosh,← Complex.ofReal_sin,← Complex.ofReal_cos]
  simp [Complex.mul_re,Complex.mul_im]
  exact congrArg₂ (· * ·) (Complex.sinh_ofReal_re _) (Complex.cos_ofReal_re _)

theorem signed_inverse_real {c d a b e : ℝ} (hc : 0<c) (hd : 0<d) (he : |e|=1)
    (hface : Real.cos (c*b)=e*Real.cosh (c*a)*Real.tanh (d*a)) :
    let z := (c:ℂ)*⟨a,b⟩
    e*(1/Complex.sinh z).re=
      Real.sinh (c*a)*Real.cosh (c*a)*Real.tanh (d*a)/‖Complex.sinh z‖^2 ∧
      0≤e*(1/Complex.sinh z).re := by
  dsimp only
  have hsq : e^2=1 := by simpa [he] using (sq_abs e).symm
  have eqn : e*(1/Complex.sinh ((c:ℂ)*⟨a,b⟩)).re=
      Real.sinh (c*a)*Real.cosh (c*a)*Real.tanh (d*a)/‖Complex.sinh ((c:ℂ)*⟨a,b⟩)‖^2 := by
    rw [one_div,Complex.inv_re,Complex.normSq_eq_norm_sq,realpart_sinh,
      Complex.re_ofReal_mul,Complex.im_ofReal_mul]
    change e*(Real.sinh (c*a)*Real.cos (c*b)/_)=_
    rw [hface]
    linear_combination (Real.sinh (c*a)*Real.cosh (c*a)*Real.tanh (d*a)/‖Complex.sinh ((c:ℂ)*⟨a,b⟩)‖^2)*hsq
  refine ⟨eqn,?_⟩
  rw [eqn,Real.tanh_eq_sinh_div_cosh]
  apply div_nonneg _ (sq_nonneg _)
  rcases le_total 0 a with ha|ha
  · exact mul_nonneg (mul_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg hc.le ha)) (Real.cosh_pos _).le)
      (div_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg hd.le ha)) (Real.cosh_pos _).le)
  · have n₁ := Real.sinh_nonpos_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hc.le ha)
    have n₂ := Real.sinh_nonpos_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hd.le ha)
    exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg n₁ (Real.cosh_pos _).le)
      (div_nonpos_of_nonpos_of_nonneg n₂ (Real.cosh_pos _).le)

theorem unit_angular_norm {u : ℂ} (hu : ‖u‖=1) {a : ℝ} (he : (u+u⁻¹)/2=(a:ℂ)) :
    ‖(u-u⁻¹)/2‖=Real.sqrt (1-a^2) := by
  rw [Complex.inv_eq_conj hu,Complex.add_conj] at he
  have hr : u.re=a := by
    apply Complex.ofReal_injective
    push_cast at he
    linear_combination he
  have hsq : u.im^2=1-a^2 := by
    have h := Complex.sq_norm u
    rw [hu,Complex.normSq_apply,hr] at h
    nlinarith only [h]
  rw [←hsq,Real.sqrt_sq_eq_abs,Complex.inv_eq_conj hu,Complex.sub_conj]
  simp

theorem line_transverse_bound {c d e a : ℝ} (hc : 0<c) (hd : 0<d) (he : |e|=1)
    {t : ℂ} (ht : Complex.sinh ((c:ℂ)*t)≠0) (ha : a∈Icc (-1:ℝ) 1)
    (hedge : lineEdge c d e t=(a:ℂ))
    (hface : Real.cos (c*t.im)=e*Real.cosh (c*t.re)*Real.tanh (d*t.re)) :
    d*Real.sqrt (1-a^2)≤‖deriv (lineEdge c d e) t‖ := by
  have hj := (joukowski_on_line he c d ht).trans hedge
  have hu := (joukowski_unit_iff _ (Endpoint.ratio_ne_zero ht _)).1 ⟨a,ha,hj⟩
  change ‖lineRatio c d e t‖=1 at hu
  have hs := (signed_inverse_real hc hd he hface).2
  change 0≤e*(1/Complex.sinh ((c:ℂ)*t)).re at hs
  let v : ℂ := 1/Complex.sinh ((c:ℂ)*t)
  change 0≤e*v.re at hs
  have hw : d≤‖((e*d:ℝ):ℂ)+(c:ℂ)/Complex.sinh ((c:ℂ)*t)‖ := by
    rw [div_eq_mul_inv]
    rw [show (Complex.sinh ((c:ℂ)*t))⁻¹=v from (one_div _).symm]
    apply le_trans _ (Complex.abs_re_le_norm _)
    rw [Complex.add_re,Complex.ofReal_re,Complex.re_ofReal_mul]
    rcases abs_choice e with he₁|he₁
    · have ee : e=1 := he₁.symm.trans he
      subst e
      rw [one_mul] at hs ⊢
      exact (le_add_of_nonneg_right (mul_nonneg hc.le hs)).trans (le_abs_self _)
    · have ee : e= -1 := by linarith
      subst e
      simp only [neg_one_mul] at hs ⊢
      have hh : c*v.re≤0 := mul_nonpos_of_nonneg_of_nonpos hc.le (by linarith)
      linarith [neg_le_abs (-d+c*v.re)]
  rw [(line_edge_derivative he c d ht).deriv,norm_mul,unit_angular_norm hu hj,mul_comm d]
  exact mul_le_mul_of_nonneg_left hw (Real.sqrt_nonneg _)

end LinIsing.UISDC.Lines
