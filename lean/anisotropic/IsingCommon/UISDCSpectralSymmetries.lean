import IsingCommon.UISDCMixedSpectrum

/-! Imaginary period translations and independent coordinate reflections
act on the modeling square by individual signs. -/
noncomputable section
namespace LinIsing.UISDC.WholeSpectrum
open Set Real

def translated (m k : ℤ) (K : Coupling) : Coupling :=
  (K.1+((m:ℝ)*π:ℝ)*Complex.I/2,K.2+((k:ℝ)*π:ℝ)*Complex.I/2)

def reflected (e f : Bool) (K : Coupling) : Coupling :=
  (if e then -K.1 else K.1,if f then -K.2 else K.2)

@[simp] theorem translated_undo (m k : ℤ) (K : Coupling) : translated (-m) (-k) (translated m k K)=K := by
  ext1 <;> dsimp only [translated] <;> push_cast <;> ring

@[simp] theorem reflected_undo (e f : Bool) (K : Coupling) : reflected e f (reflected e f K)=K := by
  cases e <;> cases f <;> simp [reflected]

@[simp] theorem z_translated (K : Coupling) (m k : ℤ) :
    z (translated m k K)=z K+((m:ℝ)*π:ℝ)*Complex.I := by dsimp [z,translated];ring
@[simp] theorem w_translated (K : Coupling) (m k : ℤ) :
    w (translated m k K)=w K+((k:ℝ)*π:ℝ)*Complex.I := by dsimp [w,translated];ring

theorem square_sign {r : ℝ} (h : |r|=1) : (r:ℂ)^2=1 := by
  exact_mod_cast (show r^2=1 by rw [←sq_abs r,h];norm_num)

private theorem spectral_signs {K J : Coupling} {a s t : ℝ} (ha : |a|=1) (hs : |s|=1) (ht : |t|=1)
    (hA : A J=(a:ℂ)*A K) (hS : S J=(s:ℂ)*S K) (hT : T J=(t:ℂ)*T K) (h : K∈spectrum) : J∈spectrum := by
  obtain ⟨x,hx,y,hy,he⟩ := h
  have bound (b : ℝ) (hb : |b|=1) (v : ℝ) (hv : v∈Icc (-1:ℝ) 1) : a*b*v∈Icc (-1:ℝ) 1 := by
    apply abs_le.mp
    simp only [abs_mul,ha,hb,one_mul]
    exact abs_le.mpr hv
  refine ⟨a*s*x,bound s hs x hx,a*t*y,bound t ht y hy,?_⟩
  rw [hA,hS,hT,he]
  push_cast
  linear_combination -(a:ℂ)*(x:ℂ)*S K*(square_sign hs)-(a:ℂ)*(y:ℂ)*T K*(square_sign ht)

theorem period_hyperbolic (z : ℂ) (m : ℤ) :
    Complex.cosh (z+((m:ℝ)*π:ℝ)*Complex.I)=(cos ((m:ℝ)*π):ℂ)*Complex.cosh z ∧
    Complex.sinh (z+((m:ℝ)*π:ℝ)*Complex.I)=(cos ((m:ℝ)*π):ℂ)*Complex.sinh z := by
  simp only [Complex.cosh_add,Complex.sinh_add,Complex.cosh_mul_I,Complex.sinh_mul_I,
    ←Complex.ofReal_sin,←Complex.ofReal_cos,sin_int_mul_pi,Complex.ofReal_zero,zero_mul,mul_zero,
    add_zero]
  exact ⟨mul_comm _ _,mul_comm _ _⟩

private theorem translate_mem {K : Coupling} (m k : ℤ) (h : K∈spectrum) : translated m k K∈spectrum := by
  let a := cos ((m:ℝ)*π)
  let b := cos ((k:ℝ)*π)
  have ha : |a|=1 := abs_cos_int_mul_pi _
  have hb : |b|=1 := abs_cos_int_mul_pi _
  apply spectral_signs (a:=a*b) (s:=a) (t:=b) (by rw [abs_mul,ha,hb,one_mul]) ha hb _ _ _ h
  · unfold A
    rw [z_translated,w_translated,(period_hyperbolic (z K) m).1,(period_hyperbolic (w K) k).1]
    dsimp [a,b]
    push_cast
    ring
  · simp only [S,z_translated,a,(period_hyperbolic _ _).2]
  · simp only [T,w_translated,b,(period_hyperbolic _ _).2]

theorem translated_spectrum (m k : ℤ) (K : Coupling) : translated m k K∈spectrum ↔ K∈spectrum := by
  exact ⟨fun h=>translated_undo m k K ▸ translate_mem (-m) (-k) h,translate_mem m k⟩

private theorem reflect_mem {K : Coupling} (e f : Bool) (h : K∈spectrum) : reflected e f K∈spectrum := by
  let s : ℝ := if e then -1 else 1
  let t : ℝ := if f then -1 else 1
  apply spectral_signs (a:=1) (s:=s) (t:=t) (by norm_num)
    (by cases e <;> norm_num [s]) (by cases f <;> norm_num [t]) _ _ _ h
  · cases e <;> cases f <;> simp [reflected,A,z,w]
  · cases e <;> simp [reflected,S,z,s]
  · cases f <;> simp [reflected,T,w,t]

theorem reflected_spectrum (e f : Bool) (K : Coupling) : reflected e f K∈spectrum ↔ K∈spectrum := by
  exact ⟨fun h=>reflected_undo e f K ▸ reflect_mem e f h,reflect_mem e f⟩

end LinIsing.UISDC.WholeSpectrum
