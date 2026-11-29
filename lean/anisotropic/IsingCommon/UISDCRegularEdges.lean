import IsingCommon.UISDCRegularIncidence

/-! On a face with one active endpoint, collinearity would let the real
kernel line through that endpoint leave the square at a second endpoint. -/
noncomputable section
namespace LinIsing.UISDC.RegularFace
open Set Real Complex
open scoped ComplexConjugate

theorem strict_free {K : Coupling} (h₂ : F₂ K≠0) {a b : ℝ} (ha : a∈Icc (-1:ℝ) 1)
    (hb : |b|=1) (hr : represents K a b) : |a|<1 :=
  lt_of_le_of_ne (abs_le.mpr ha) (fun he=>h₂ (other_factor_of_corner he (abs_le.mp hb.le) hr))

theorem noncollinear_on_first {K : Coupling} (hx : (z K).re≠0) (hu : (w K).re≠0)
    (h₂ : F₂ K≠0) {a b : ℝ} (ha : a∈Icc (-1:ℝ) 1) (hb : |b|=1)
    (hr : represents K a b) : (Frontier.ratioB K).im≠0 := by
  intro hz
  have hs : S K≠0 := nonzero_amplitude hx
  let q := (Frontier.ratioB K).re
  have hratio : (q:ℂ)=Frontier.ratioB K := Complex.ext (by simp [q]) (by simpa using hz.symm)
  have hT : T K=(q:ℂ)*S K := by
    rw [hratio,Frontier.ratioB,div_mul_cancel₀ _ hs]
  obtain ⟨t,ht,ha₂,he⟩ := continue_kernel_line (strict_free h₂ ha hb hr) (b*q)
  let a' := a+t*(b*q)
  let b' := b*(1-t)
  have hbr : b'∈Icc (-1:ℝ) 1 := by
    apply abs_le.mp
    rw [show b'=b*(1-t) from rfl,abs_mul,hb,one_mul]
    exact abs_le.mpr ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hp : represents K a' b' := by
    change A K=_
    rw [hr,hT]
    dsimp [a',b']
    push_cast
    ring
  rcases he with he|he
  · have eb : b'= -b := by dsimp [b'];rw [he];ring
    exact opposite_impossible hu hb ⟨a,ha,hr⟩ ⟨a',abs_le.mp ha₂,eb ▸ hp⟩
  · exact h₂ (other_factor_of_corner he hbr hp)

theorem physical_area (K : Coupling) (hs : S K≠0) :
    (conj (S K)*T K).im=‖S K‖^2*(Frontier.ratioB K).im := by
  have ht : T K=S K*Frontier.ratioB K := by unfold Frontier.ratioB;field_simp
  conv_lhs => rw [ht,←mul_assoc,Complex.conj_mul']
  simp [←Complex.ofReal_pow]

theorem no_corner_product {K : Coupling} (h₂ : F₂ K≠0) : p K^2≠1 := by
  intro h
  have hp : p K=1 ∨ p K= -1 := sq_eq_one_iff.mp h
  have hc' := corner_identity K (p K) h
  have hc : A K=S K+p K*T K ∨ A K= -(S K+p K*T K) := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    linear_combination hc'
  apply h₂
  rcases hp with hp|hp <;> rcases hc with e|e
  · exact other_factor_of_corner (a:=1) (b:=1) (by norm_num) (by norm_num)
      (by simpa [represents,hp] using e)
  · exact other_factor_of_corner (a:=-1) (b:=-1) (by norm_num) (by norm_num)
      (by simpa [represents,hp,add_comm] using e)
  · exact other_factor_of_corner (a:=1) (b:=-1) (by norm_num) (by norm_num)
      (by simpa [represents,hp] using e)
  · exact other_factor_of_corner (a:=-1) (b:=1) (by norm_num) (by norm_num)
      (by simpa [represents,hp,add_comm] using e)

theorem representation_unique {K : Coupling} (hs : S K≠0) (hi : (Frontier.ratioB K).im≠0)
    {a b a' b' : ℝ} (he : represents K a b) (he' : represents K a' b') : a=a' ∧ b=b' := by
  have id (x y : ℝ) (hr : represents K x y) : Frontier.ratioC K=(x:ℂ)+Frontier.ratioB K*(y:ℂ) := by
    unfold Frontier.ratioC Frontier.ratioB
    rw [hr]
    field_simp
  have e := (id a b he).symm.trans (id a' b' he')
  have im := congrArg Complex.im e
  simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
    mul_zero,zero_add] at im
  have be := mul_left_cancel₀ hi im
  subst b'
  exact ⟨Complex.ofReal_injective (add_right_cancel e),rfl⟩

theorem regular_first_face (K : Coupling) (hx : (z K).re≠0) (hu : (w K).re≠0)
    (h₁ : F₁ K=0) (h₂ : F₂ K≠0) :
    S K≠0 ∧ T K≠0 ∧ (conj (S K)*T K).im≠0 ∧ p K^2≠1 ∧
    ∃ b : ℝ,|b|=1 ∧ ∃ a : ℝ,|a|<1 ∧ represents K a b ∧
      ∀ a' b',represents K a' b' → a'=a ∧ b'=b := by
  obtain ⟨b,hb,a,ha,hr⟩ := (first_factor_incidence K).mp h₁
  have hs : S K≠0 := nonzero_amplitude hx
  have hi := noncollinear_on_first hx hu h₂ ha hb hr
  refine ⟨hs,nonzero_amplitude hu,?_,no_corner_product h₂,b,hb,a,strict_free h₂ ha hb hr,hr,?_⟩
  · rw [physical_area K hs]
    exact mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr hs)) hi
  · exact fun _ _ hh=>representation_unique hs hi hh hr

end LinIsing.UISDC.RegularFace
