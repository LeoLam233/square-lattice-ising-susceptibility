import IsingCommon.UISDCWholeSpectrum

/-! Source 525–536. The signed endpoint selected by a vanishing factor is
unique when both real parts are nonzero; all other coordinates are strict. -/
noncomputable section
namespace LinIsing.UISDC.RegularFace
open Set Real

def represents (K : Coupling) (a b : ℝ) := A K=S K*(a:ℂ)+T K*(b:ℂ)

theorem nonzero_amplitude {U : ℂ} (hx : U.re≠0) : Complex.sinh U≠0 := by
  intro hz
  have ha := norm_sinh_sq U
  rw [hz,norm_zero,zero_pow (by decide)] at ha
  have hc : cos U.im^2≤1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) (abs_cos_le_one U.im) 2
  nlinarith [one_lt_cosh.mpr hx,cosh_pos U.re]

theorem signed_axis {K : Coupling} {b : ℝ} (hb : |b|=1) :
    (∃ a∈Icc (-1:ℝ) 1,represents K a b) ↔
      cos (z K).im=b*cosh (z K).re*tanh (w K).re := by
  have hh : b=1 ∨ b= -1 := by
    rcases abs_choice b with hs|hs
    · exact Or.inl (hs.symm.trans hb)
    · exact Or.inr (by linarith)
  rcases hh with rfl|rfl
  · simpa [represents,A,S,T] using Endpoint.positive_incidence (z K) (w K)
  · simpa [represents,A,S,T,sub_eq_add_neg] using Endpoint.positive_incidence (z K) (-(w K))

theorem opposite_impossible {K : Coupling} (hu : (w K).re≠0) {b : ℝ} (hb : |b|=1)
    (hrep : ∃ a∈Icc (-1:ℝ) 1,represents K a b) :
    ¬∃ a∈Icc (-1:ℝ) 1,represents K a (-b) := by
  intro ho
  have h1 := (signed_axis hb).mp hrep
  have h2 := (signed_axis (b:=-b) (by simpa only [abs_neg] using hb)).mp ho
  have ht : tanh (w K).re≠0 := by
    intro he
    exact hu (Profiles.tanh_strictMono.injective (he.trans tanh_zero.symm))
  have nb : b≠0 := by rintro rfl;norm_num at hb
  have hn := mul_ne_zero (mul_ne_zero nb (cosh_pos (z K).re).ne') ht
  apply hn
  linarith only [h1,h2]

theorem swapped_representation (K : Coupling) (a b : ℝ) :
    represents K a b ↔ represents K.swap b a := by
  have e : A K.swap=A K := mul_comm _ _
  change A K=S K*(a:ℂ)+T K*(b:ℂ) ↔ A K.swap=T K*(b:ℂ)+S K*(a:ℂ)
  rw [e,add_comm (T K*_)]

theorem first_factor_incidence (K : Coupling) :
    F₁ K=0 ↔ ∃ b : ℝ, |b|=1 ∧ ∃ a∈Icc (-1:ℝ) 1,represents K a b := by
  unfold F₁
  rw [←Endpoint.signed_incidence]
  constructor
  · rintro (⟨a,ha,he⟩|⟨a,ha,he⟩)
    · exact ⟨1,by norm_num,a,ha,by simpa [represents,A,S,T] using he⟩
    · exact ⟨-1,by norm_num,a,ha,by simpa [represents,A,S,T,sub_eq_add_neg] using he⟩
  · rintro ⟨b,hb,a,ha,h⟩
    rcases abs_choice b with he|he
    · have hb' : b=1 := he.symm.trans hb
      exact Or.inl ⟨a,ha,by simpa [represents,A,S,T,hb'] using h⟩
    · have hb' : b= -1 := by linarith
      exact Or.inr ⟨a,ha,by simpa [represents,A,S,T,hb',sub_eq_add_neg] using h⟩

theorem other_factor_of_corner {K : Coupling} {a b : ℝ} (ha : |a|=1) (hb : b∈Icc (-1:ℝ) 1)
    (hr : represents K a b) : F₂ K=0 :=
  (first_factor_incidence K.swap).mpr ⟨a,ha,b,hb,(swapped_representation _ _ _).mp hr⟩

theorem continue_kernel_line {a : ℝ} (ha : |a|<1) (q : ℝ) :
    ∃ t∈Ioc (0:ℝ) 2, |a+t*q|≤1 ∧ (t=2 ∨ |a+t*q|=1) := by
  by_cases hend : |a+2*q|≤1
  · exact ⟨2,⟨by norm_num,le_rfl⟩,hend,Or.inl rfl⟩
  let f := fun t : ℝ=>|a+t*q|
  have hc : Continuous f := by dsimp [f];fun_prop
  have h0 : f 0<1 := by simpa [f] using ha
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (show (0:ℝ)≤2 by norm_num) hc.continuousOn
    (show (1:ℝ)∈Icc (f 0) (f 2) from ⟨h0.le,(lt_of_not_ge hend).le⟩)
  have ht' : 0<t := lt_of_le_of_ne ht.1 (fun e=>h0.ne (e.symm ▸ he))
  exact ⟨t,⟨ht',ht.2⟩,he.le,Or.inr he⟩
end LinIsing.UISDC.RegularFace
