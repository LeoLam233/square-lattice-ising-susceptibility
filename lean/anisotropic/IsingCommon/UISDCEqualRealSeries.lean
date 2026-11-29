import IsingCommon.UISDCEqualCoefficient
import IsingCommon.ISOOrigin

/-! Recovery of the complete coefficient and both binomially normalized
particle series directly from the published-branch, actual angular integrals. -/
noncomputable section
namespace LinIsing.UISDC.EqualRatio
open Set Targets

def shortPhase : Phase → ISO.Phase
  | .high => .high
  | .low => .low

theorem real_square_half_power {a : ℝ} (ha : 0<a) (n : ℕ) :
    ((a:ℂ)^2)^((n:ℂ)/2)=(a:ℂ)^n := by
  have h : (a^2)^((n:ℝ)/2) = a^n := by
    calc _=(a^(2:ℝ))^((n:ℝ)/2) := by rw [Real.rpow_two]
         _=a^(2*((n:ℝ)/2)) := (Real.rpow_mul ha.le _ _).symm
         _=a^(n:ℝ) := by congr 1;ring
         _=a^n := Real.rpow_natCast _ _
  have h' := congrArg Complex.ofReal h
  simpa only [Complex.ofReal_cpow (sq_nonneg a),Complex.ofReal_pow,Complex.ofReal_div,
    Complex.ofReal_natCast,Complex.ofReal_ofNat] using h'

theorem real_diagonal_data {a : ℝ} (ha : 0<a) (phase : Phase)
    (hd : (a:ℂ)∈ISO.complexDomain (shortPhase phase)) :
    realPhase phase (Real.arsinh a/2) (Real.arsinh a/2) := by
  have hpos := half_pos (Real.arsinh_pos_iff.mpr ha)
  have he : 2*(Real.arsinh a/2)=Real.arsinh a := by ring
  cases phase with
  | high =>
    change ‖(a:ℂ)‖<1 at hd
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha] at hd
    exact ⟨hpos,hpos,by rw [he,Real.sinh_arsinh];exact ⟨mul_pos ha ha,(mul_lt_mul_of_pos_left hd ha).trans (by simpa using hd)⟩⟩
  | low =>
    change 1<‖(a:ℂ)‖ at hd
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha] at hd
    exact ⟨hpos,hpos,by rw [he,Real.sinh_arsinh];nlinarith [mul_lt_mul_of_pos_left hd ha]⟩

theorem real_diagonal_coefficient {a : ℝ} (ha : 0<a) (phase : Phase)
    (hd : (a:ℂ)∈ISO.complexDomain (shortPhase phase)) (n : ℕ) (hn : 0<n) :
    (a:ℂ)^n*fullSiteSum (slice 1 (Real.arsinh a:ℂ)) n=
    Angular.signedIsotropicCoefficient n false ((a:ℂ)+(a:ℂ)⁻¹) := by
  have h := RealLattice.complete_real_angular phase (real_diagonal_data ha phase hd) n hn
  let t := (Real.arsinh a:ℂ)
  let K := slice 1 t
  have hK : (((Real.arsinh a/2:ℝ):ℂ),((Real.arsinh a/2:ℝ):ℂ))=K := by simp [K,t,slice]
  have hS : Complex.sinh t=(a:ℂ) := by rw [←Complex.ofReal_sinh,Real.sinh_arsinh]
  have h₁ : S K=(a:ℂ) := (diagonal_coefficients t).1.trans hS
  have h₂ : T K=(a:ℂ) := (diagonal_coefficients t).2.1.trans hS
  have h₃ : A K=1+(a:ℂ)^2 := by dsimp only [K];rw [(diagonal_coefficients t).2.2.1,hS]
  have hp : p K=(a:ℂ)^2 := by dsimp only [K];rw [(diagonal_coefficients t).2.2.2,hS]
  have ha' : (a:ℂ)≠0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hE : angularEnergy K=fun q=>(a:ℂ)+(a:ℂ)⁻¹-(Real.cos q:ℂ) := by
    funext q
    rw [angularEnergy,angularNumerator,h₁,h₂,h₃]
    field_simp
    ring
  rw [hK,hp,real_square_half_power ha,h₁,h₂,div_self ha',Complex.log_one,hE] at h
  exact h

theorem real_diagonal_particle {a : ℝ} (ha : 0<a) (phase : Phase)
    (hd : (a:ℂ)∈ISO.complexDomain (shortPhase phase)) (k : ℕ) :
    globalParticle phase k (slice 1 (Real.arsinh a:ℂ)) =
      ISO.prefactor (shortPhase phase) a *
        ISO.particleCoefficient .plus (particleIndex phase k) (ISO.energy a) := by
  let n := particleIndex phase k
  have hn : 0<n := by cases phase <;> simp [n,particleIndex]
  have ha' : (a:ℂ)≠0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hB : ‖(a:ℂ)‖≠1 := by
    cases phase with
    | high => exact (show ‖(a:ℂ)‖<1 from hd).ne
    | low => exact (show 1<‖(a:ℂ)‖ from hd).ne'
  have he := (real_diagonal_coefficient ha phase hd n hn).trans (common_coefficient (ISO.energy_mem_slit ha' hB) n)
  have hs : Complex.sinh (Real.arsinh a:ℂ)=(a:ℂ) := by rw [←Complex.ofReal_sinh,Real.sinh_arsinh]
  have hp := (diagonal_coefficients (Real.arsinh a:ℂ)).2.2.2
  rw [hs] at hp
  rw [←he]
  cases phase with
  | high =>
    simp only [globalParticle,globalPrefix,n,particleIndex,shortPhase,ISO.prefactor,hp,one_div]
    rw [←pow_mul,←pow_mul,pow_succ]
    field_simp
    rw [pow_succ (a:ℂ) (2*k)]
    ring
  | low =>
    simp only [globalParticle,globalPrefix,n,particleIndex,shortPhase,ISO.prefactor,hp,one_div,inv_pow]
    rw [←pow_mul,←pow_mul]
    ring

theorem real_reduced_identity {a : ℝ} (ha : 0<a) (phase : Phase)
    (hd : (a:ℂ)∈ISO.complexDomain (shortPhase phase)) :
    descendedSum phase a=ISO.reduced (shortPhase phase) a := by
  have hs : Complex.sinh (Real.arsinh a:ℂ)=(a:ℂ) := by rw [←Complex.ofReal_sinh,Real.sinh_arsinh]
  have ha' : (a:ℂ)≠0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have h := sum_sinh phase (Real.arsinh a:ℂ)
  rw [hs] at h
  rw [h]
  unfold lineSusceptibility susceptibility
  simp_rw [real_diagonal_particle ha phase hd]
  rw [tsum_mul_left]
  simp only [ISO.reduced,ha',and_false,ite_false,ISO.fullEnergy]
  congr 2
  funext k
  cases phase <;> simp [ISO.particleNumber,shortPhase,particleIndex,Nat.mul_add]

end LinIsing.UISDC.EqualRatio
