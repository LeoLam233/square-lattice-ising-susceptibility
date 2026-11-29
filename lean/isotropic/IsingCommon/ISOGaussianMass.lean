import IsingCommon.ISOGraphCube
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-! The actual shifted one-angle Gaussian integral and its product.
The bound is uniform in the center and includes A=0. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology BigOperators

theorem gaussian_window {k : ℝ} (hk : 0<k) :
    ∃ L>0, ∀ A : ℕ, ∀ c : ℝ,
      (∫ r in angleWindow,Real.exp (-k*(A:ℝ)*(r-c)^2))≤L*(1+(A:ℝ))^(-(1/2:ℝ)) := by
  let L := max (2*Real.pi) (Real.sqrt (2*Real.pi/k))
  have hL : 0<L := (by positivity : 0<2*Real.pi).trans_le (le_max_left _ _)
  refine ⟨L,hL,?_⟩
  intro A c
  by_cases ha : A=0
  · subst A
    have hvol : (volume : Measure ℝ).real angleWindow=2*Real.pi := by
      rw [angleWindow,Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]; ring
    simpa [hvol] using (show 2*Real.pi≤L from le_max_left _ _)
  have hA : 0<(A:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ha
  have hA1 : 1≤(A:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ha
  let B := k*(A:ℝ)
  have hB : 0<B := mul_pos hk hA
  let g := fun r : ℝ => Real.exp (-B*r^2)
  let T := fun r : ℝ => r+(-c)
  have hT : MeasurePreserving T (volume : Measure ℝ) volume := measurePreserving_add_right volume (-c)
  have he : MeasurableEmbedding T := (Homeomorph.addRight (-c)).measurableEmbedding
  have hI : Integrable (g ∘ T) := (hT.integrable_comp_emb he).mpr (integrable_exp_neg_mul_sq hB)
  have hcomp := hT.integral_comp he g
  have hInt : (∫ r in angleWindow,g (T r))≤Real.sqrt (Real.pi/B) := by
    calc _ ≤ ∫ r in (univ : Set ℝ),g (T r) := setIntegral_mono_set hI.integrableOn
             (Eventually.of_forall (fun r => (Real.exp_pos _).le)) (Eventually.of_forall (fun _ _ => mem_univ _))
         _ = ∫ r : ℝ,g r := by rw [setIntegral_univ]; exact hcomp
         _ = _ := integral_gaussian B
  have hs : Real.sqrt (Real.pi/B)*Real.sqrt (1+(A:ℝ))≤L := by
    apply le_trans _ (le_max_right _ _)
    rw [←Real.sqrt_mul (by positivity : 0≤Real.pi/B)]
    apply Real.sqrt_le_sqrt
    dsimp [B]; field_simp [hk.ne',hA.ne']; nlinarith [Real.pi_pos,mul_le_mul_of_nonneg_left hA1 Real.pi_pos.le]
  have ht : Real.sqrt (Real.pi/B)≤L*(1+(A:ℝ))^(-(1/2:ℝ)) := by
    rw [Real.rpow_neg (by positivity : 0≤1+(A:ℝ)),←Real.sqrt_eq_rpow,←div_eq_mul_inv]
    exact (le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr hs
  simpa only [g,T,B,neg_mul,sub_eq_add_neg] using hInt.trans ht

theorem cube_separated_mass {n : ℕ} (f : ℝ → ℝ) :
    (∫ r in angularCube n,∏ i,f (r i)) = (∫ t in angleWindow,f t)^n := by
  change (∫ r,∏ i,f (r i) ∂(volume.restrict (pi univ (fun _ : Fin n => angleWindow))))=_
  rw [show (volume : Measure (Fin n → ℝ))=Measure.pi (fun _ => volume) from rfl,Measure.restrict_pi_pi]
  simpa using integral_fintype_prod_eq_pow (ι:=Fin n) (μ:=volume.restrict angleWindow) f

theorem gaussian_cube {k : ℝ} (hk : 0<k) :
    ∃ L>0, ∀ A n : ℕ, ∀ c : ℝ,
      (∫ r in angularCube n,∏ i,Real.exp (-k*(A:ℝ)*(r i-c)^2))≤(L*(1+(A:ℝ))^(-(1/2:ℝ)))^n := by
  obtain ⟨L,hL,hb⟩ := gaussian_window hk
  refine ⟨L,hL,?_⟩
  intro A n c
  rw [cube_separated_mass (fun r : ℝ => Real.exp (-k*(A:ℝ)*(r-c)^2))]
  exact pow_le_pow_left₀ (integral_nonneg fun _ => (Real.exp_pos _).le) (hb A c) n

end
end LinIsing.ISO
