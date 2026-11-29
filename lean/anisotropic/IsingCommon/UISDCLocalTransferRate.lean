import IsingCommon.UISDCLocalTransferAnalytic

/-! Collecting the derivative, affine shape and winding factors in (3019–3021).
The square root of the particle number in the all-winding comparison cancels
against the first-coordinate Gaussian normalization. -/
namespace BoundaryJets.Tails
noncomputable section
open Set Filter Metric MeasureTheory BoundaryJets.Appendix LinIsing.UISDC.Winding
open scoped BigOperators

def transferExponent (d ell : ℕ) : ℝ := ((d:ℝ)+(ell:ℝ)*((ell:ℝ)-1))/2

def retainedExponent (ell : ℕ) : ℝ := (ell:ℝ)*((ell:ℝ)-1)/2

private theorem winding_count_bound (d : ℕ) {c : ℝ} (hc : 0<c) {L : ℕ} (hL : 1≤L) :
    1+Real.sqrt (Real.pi/((c*L/((d+1:ℕ):ℝ))*Real.pi^2/2)) ≤
    (1+Real.sqrt (2/(c*Real.pi)))*Real.sqrt ((d+1:ℕ):ℝ) := by
  let N : ℝ := (d+1:ℕ)
  have hN : 0<N := by dsimp [N]; positivity
  have hN1 : 1≤N := by dsimp [N]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le d)
  have hLr : (1:ℝ)≤L := by exact_mod_cast hL
  have hL0 : (0:ℝ)<L := by linarith
  have hpi := Real.pi_pos
  have hden : 0<(c*L/N)*Real.pi^2/2 := by positivity
  have hterm : Real.pi/((c*L/N)*Real.pi^2/2) ≤ (2/(c*Real.pi))*N := by
    apply (div_le_iff₀ hden).mpr
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hLr hpi.le]
  have hroot := Real.sqrt_le_sqrt hterm
  rw [Real.sqrt_mul (by positivity : 0≤2/(c*Real.pi))] at hroot
  have hsN : 1≤Real.sqrt N := (Real.one_le_sqrt).mpr hN1
  change 1+Real.sqrt (Real.pi/((c*L/N)*Real.pi^2/2))≤(1+Real.sqrt (2/(c*Real.pi)))*Real.sqrt N
  linarith

private theorem shape_split (d ell : ℕ) {c : ℝ} (hc : 0<c) {L : ℕ} (hL : 1≤L) :
    shapeConstant d ell (c*L) =
      ((ell.factorial:ℝ)*partialMehtaProduct ell*c^(-retainedExponent ell))/Real.sqrt ((d+1:ℕ):ℝ) *
      (Real.sqrt Real.pi*(Real.sqrt c)⁻¹)^d*(L:ℝ)^(-transferExponent d ell) := by
  have hL0 : (0:ℝ)<L := by exact_mod_cast hL
  have hpow : c^(-transferExponent d ell)=((Real.sqrt c)⁻¹)^d*c^(-retainedExponent ell) := by
    have he : -transferExponent d ell = -((d:ℝ)/2)+(-retainedExponent ell) := by
      unfold transferExponent retainedExponent; ring
    rw [he,Real.rpow_add hc,Real.rpow_neg hc.le, inv_pow, sqrt_power_as_rpow hc.le]
  unfold shapeConstant
  rw [show -((d:ℝ)+(ell:ℝ)*((ell:ℝ)-1))/2 = -transferExponent d ell by unfold transferExponent; ring]
  rw [Real.mul_rpow hc.le hL0.le,hpow,←sqrt_power_as_rpow Real.pi_pos.le d,mul_pow]
  ring

private theorem cauchy_radius_power {rho : ℝ} (hrho : 0<rho) {L : ℕ} (hL : 1≤L) (j : ℕ) :
    ((rho/((L:ℝ)+1))^j)⁻¹≤(2/rho)^j*(L:ℝ)^j := by
  have hLn : (1:ℝ)≤L := by exact_mod_cast hL
  rw [←inv_pow,inv_div,←mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith) hrho.le

private theorem gaussian_and_cauchy_shape (ell j : ℕ) {c rho : ℝ} (hc : 0<c) (hr : 0<rho) :
    ∃ D> (0:ℝ), ∀ d : ℕ, ∀ L : ℕ, 1≤L →
      (((j.factorial:ℝ)*(2*Real.pi)⁻¹^d)*shapeConstant d ell (c*L) *
        (1+Real.sqrt (Real.pi/((c*L/((d+1:ℕ):ℝ))*Real.pi^2/2)))) *
        ((rho/((L:ℝ)+1))^j)⁻¹ ≤ D^(d+1)*(L:ℝ)^((j:ℝ)-transferExponent d ell) := by
  let K := (j.factorial:ℝ)*(2/rho)^j*(ell.factorial:ℝ)*partialMehtaProduct ell*
    c^(-retainedExponent ell)*(1+Real.sqrt (2/(c*Real.pi)))
  let v := (2*Real.pi)⁻¹*(Real.sqrt Real.pi*(Real.sqrt c)⁻¹)
  let D := max 1 (max K v)
  have hP : 0<partialMehtaProduct ell := by
    unfold partialMehtaProduct
    exact Finset.prod_pos fun i _ => div_pos (by exact_mod_cast i.val.factorial_pos) (by positivity)
  have hK : 0≤K := by dsimp [K]; positivity
  have hv : 0≤v := by dsimp [v]; positivity
  have hD : 0<D := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨D,hD,?_⟩
  intro d L hL
  have hLp : (0:ℝ)<L := by exact_mod_cast hL
  have hsc : 0≤shapeConstant d ell (c*L) := by unfold shapeConstant; positivity
  have hR := cauchy_radius_power hr hL j
  have hW := winding_count_bound d hc hL
  have hN := (Real.sqrt_pos.mpr (show (0:ℝ)<(d+1:ℕ) by positivity)).ne'
  have haux := mul_le_mul hW hR (by positivity : 0≤((rho/((L:ℝ)+1))^j)⁻¹)
    (by positivity : 0≤(1+Real.sqrt (2/(c*Real.pi)))*Real.sqrt ((d+1:ℕ):ℝ))
  have hpow : (L:ℝ)^((j:ℝ)-transferExponent d ell)=(L:ℝ)^j*(L:ℝ)^(-transferExponent d ell) := by
    rw [sub_eq_add_neg,Real.rpow_add hLp,Real.rpow_natCast]
  have hb := mul_le_mul_of_nonneg_left haux (by positivity : 0≤((j.factorial:ℝ)*(2*Real.pi)⁻¹^d)*shapeConstant d ell (c*L))
  have hef := shape_split d ell hc hL
  have hsmall : K*v^d≤D^(d+1) := by
    rw [pow_succ']
    exact mul_le_mul ((le_max_left K v).trans (le_max_right _ _))
      (pow_le_pow_left₀ hv ((le_max_right K v).trans (le_max_right _ _)) _) (pow_nonneg hv _) hD.le
  calc
    _ ≤ (((j.factorial:ℝ)*(2*Real.pi)⁻¹^d)*shapeConstant d ell (c*L)) *
      (((1+Real.sqrt (2/(c*Real.pi)))*Real.sqrt ((d+1:ℕ):ℝ))*((2/rho)^j*(L:ℝ)^j)) := by
        simpa only [mul_assoc] using hb
    _ = (K*v^d)*(L:ℝ)^((j:ℝ)-transferExponent d ell) := by
      rw [hef,hpow]
      dsimp [K,v]
      rw [mul_pow]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hLp.le _)

/-- The rate in (3019–3021), with all global constants fixed before the
particle number, winding power, center and actual analytic input. -/
theorem quantitative_transfer_rate (ell j : ℕ) {C M rho c : ℝ}
    (hC : 0<C) (_hM : 0≤M) (hr : 0<rho) (hc : 0<c) :
    ∃ D>(0:ℝ), ∀ (κ : ℝ) {d : ℕ}, 0<d → ∀ {θ : ℝ} {z : ℂ} (a : TransferDiskInput d θ z),
    a.rho=rho → a.c=c → a.E≤C^(d+1)*Real.exp (-κ*((d+1:ℕ):ℝ)^2) →
    a.M≤((d+1:ℕ):ℝ)*M → ∀ (hl : ell≤d+1) (L : ℕ), 1≤L → |θ|≤Real.pi →
      ‖iteratedDeriv j (a.coefficient ell hl L) z‖ ≤
        D^(d+1)/((d+1).factorial:ℝ)*Real.exp (-κ*((d+1:ℕ):ℝ)^2)*
        (L:ℝ)^((j:ℝ)-transferExponent d ell)*
        Real.exp (-(c/2)*(L:ℝ)*(((d+1:ℕ):ℝ)*a.y+(windingDistance θ)^2/((d+1:ℕ):ℝ))) := by
  obtain ⟨K,hK,hshape⟩ := gaussian_and_cauchy_shape ell j hc hr
  refine ⟨C*Real.exp (M*rho)*K,mul_pos (mul_pos hC (Real.exp_pos _)) hK,?_⟩
  intro κ d hd θ z a har hac hE hM hl L hL hθ
  let N : ℝ := ((d+1:ℕ):ℝ)
  let A := a.E*Real.exp (a.M*rho)/((d+1).factorial:ℝ)
  let S := ((j.factorial:ℝ)*(2*Real.pi)⁻¹^d)*shapeConstant d ell (c*L) *
        (1+Real.sqrt (Real.pi/((c*L/N)*Real.pi^2/2)))*((rho/((L:ℝ)+1))^j)⁻¹
  let X := Real.exp (-c*(L:ℝ)*N*a.y)*Real.exp (-(c*L/N)*(windingDistance θ)^2/2)
  have hj := a.coefficient_jet_explicit hd ell hl hL hθ j
  have hraw : ‖iteratedDeriv j (a.coefficient ell hl L) z‖≤A*S*X := by
    apply hj.trans_eq
    unfold TransferDiskInput.explicitBound A S X N
    rw [har,hac]
    ring
  have hA : A≤(C*Real.exp (M*rho))^(d+1)/((d+1).factorial:ℝ)*Real.exp (-κ*N^2) := by
    have hme : Real.exp (a.M*rho)≤Real.exp (N*M*rho) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hM hr.le)
    have hp := mul_le_mul hE hme (Real.exp_pos _).le (by positivity)
    have hfact : (0:ℝ)≤(d+1).factorial := Nat.cast_nonneg _
    have he : Real.exp (N*M*rho)=Real.exp (M*rho)^(d+1) := by
      rw [mul_assoc, ←Real.exp_nat_mul]
    rw [he] at hp
    calc
      A ≤ (C^(d+1)*Real.exp (-κ*N^2)*Real.exp (M*rho)^(d+1))/((d+1).factorial:ℝ) :=
        div_le_div_of_nonneg_right hp hfact
      _ = _ := by rw [mul_pow]; ring
  have hLp : (0:ℝ)<L := by exact_mod_cast hL
  have hX : X≤Real.exp (-(c/2)*(L:ℝ)*(N*a.y+(windingDistance θ)^2/N)) := by
    unfold X
    rw [←Real.exp_add,Real.exp_le_exp]
    have hy : 0≤c*(L:ℝ)*N*a.y := mul_nonneg (mul_nonneg (mul_nonneg hc.le hLp.le) (by dsimp [N]; positivity)) a.y_nonneg
    ring_nf at hy ⊢
    linarith
  have hsc : 0≤S := by
    have hsc' : 0≤shapeConstant d ell (c*L) := by
      have hP : 0<partialMehtaProduct ell := by
        unfold partialMehtaProduct
        exact Finset.prod_pos fun i _ => div_pos (by exact_mod_cast i.val.factorial_pos) (by positivity)
      unfold shapeConstant; positivity
    dsimp [S]; positivity
  have hAU : 0≤(C*Real.exp (M*rho))^(d+1)/((d+1).factorial:ℝ)*Real.exp (-κ*N^2) := by positivity
  have hSU : 0≤K^(d+1)*(L:ℝ)^((j:ℝ)-transferExponent d ell) := by positivity
  have hh := mul_le_mul (mul_le_mul hA (hshape d L hL) hsc hAU) hX
    (show 0≤X by dsimp [X]; positivity) (mul_nonneg hAU hSU)
  apply (hraw.trans hh).trans_eq
  dsimp [N]
  rw [mul_pow (C*Real.exp (M*rho)) K]
  ring

end
end BoundaryJets.Tails
