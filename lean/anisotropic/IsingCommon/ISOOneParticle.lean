import IsingCommon.ISOSlitRoot
import IsingCommon.ISOTotalAngle

/-! True zero-dimensional constrained integral at particle order one,
on both sheets selected by σ, ISO 221–224 and 330–331. -/
namespace LinIsing.ISO

noncomputable section
open MeasureTheory Set
open scoped BigOperators

theorem particle_one_quotient {E u : ℂ} (σ : Sign) (hu : solvesDispersion (E-signValue σ) u) (hn : ‖u‖<1) :
    (1+signValue σ*u)/(1-signValue σ*u)*oneBody u=(E-2*signValue σ)⁻¹ := by
  have hs : signValue σ ^ 2=1 := by cases σ <;> norm_num [signValue]
  have hsN : ‖signValue σ‖=1 := by cases σ <;> simp [signValue]
  have hsu : ‖signValue σ*u‖<1 := by simpa [norm_mul,hsN] using hn
  have hg : 1-signValue σ*u≠0 := by intro h; rw [←sub_eq_zero.mp h,norm_one] at hsu; exact (lt_irrefl _ hsu)
  have hg' : 1+signValue σ*u≠0 := by
    intro h
    have h' : signValue σ*u=-1 := by linear_combination h
    rw [h',norm_neg,norm_one] at hsu
    exact lt_irrefl _ hsu
  have hU : u≠0 := dispersion_ne_zero hu
  have hd : (1-signValue σ*u)^2=2*u*(E-2*signValue σ) := by
    unfold solvesDispersion at hu
    linear_combination u^2*hs+hu
  have hE : E-2*signValue σ≠0 := by intro h; rw [h,mul_zero] at hd; exact (pow_ne_zero 2 hg) hd
  have he : 1-u^2=(1-signValue σ*u)*(1+signValue σ*u) := by linear_combination u^2*hs
  unfold oneBody
  rw [he]
  calc
    _ = 2*u/(1-signValue σ*u)^2 := by field_simp [hg,hg']
    _ = _ := by
      rw [hd,←one_div]
      apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) hU) hE) hE).mpr
      ring

theorem one_particle_exact {E : ℂ} (hE : E.im≠0 ∨ 2 < |E.re|) (σ : Sign) :
    particleCoefficient σ 1 E=(E-2*signValue σ)⁻¹ := by
  let t := signAngle σ
  have hcos : Complex.cos (t:ℂ)=signValue σ := by cases σ <;> simp [t,signAngle,signValue]
  have hW := energy_angle_offSegment hE t
  rw [Complex.ofReal_cos,hcos] at hW
  have hu : angleRoot E (t:ℂ)=diskRoot (E-signValue σ) := by simp [angleRoot,hcos]
  have hq (a : Fin 0 → ℝ) : (constrainedAngles σ a) 0=t := by simp [constrainedAngles,t,Fin.snoc]
  have hset : angularCube 0=univ := by ext x; simp [angularCube]
  rw [particleCoefficient,hset,setIntegral_univ,Measure.volume_pi_eq_dirac (0:Fin 0 → ℝ),integral_dirac]
  simp [haarFactor,bulkDensity,actualPairs,pairProduct]
  rw [hq,hu]
  exact particle_one_quotient σ (diskRoot_spec hW).1 (diskRoot_spec hW).2

end
end LinIsing.ISO
