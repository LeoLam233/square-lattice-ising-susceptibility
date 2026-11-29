import IsingCommon.UISDCLocalOddKernel
import IsingCommon.UISDCLocalOddTorusMeasure
import IsingCommon.UISDCLocalTransferSeries

/-! Analytic germs and all individual angular-integral Taylor
coefficients on the parameter-uniform inward disks of §9. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric MeasureTheory BoundaryJets.Tails
open scoped Topology BigOperators

theorem physical_particle_integral_disks {s : ℕ} {F : Family s} (hF : Admissible F)
    {K : Set (Fin s→ℂ)} (hK : IsCompact K) (hsub : K⊆parameterSet F) :
    ∃ e₀>0,∃ a>0,∃ A>0,∃ κ>0,∃ L>0,∀ η∈K,∀ d : ℕ,Odd (d+1) →
      let n : ℕ := d+1
      ∀ e∈Icc (0:ℝ) e₀,
        let c := -(e:ℂ)
        let r := a*(e+1/(n:ℝ)^2)
        AnalyticOnNhd ℂ (oddTorusTerm F η d) (ball c r) ∧
          ∀ z∈closedBall c r,‖oddTorusTerm F η d z‖≤L*(n:ℝ)*(A^n*Real.exp (-κ*(n:ℝ)^2)) := by
  obtain ⟨E,hE,a,ha,A,hA,κ,hκ,L,hL,hw⟩ := odd_torus_kernel_disk hF hK hsub
  let V := 2*Real.pi
  have hV : 1≤V := by dsimp only [V];linarith only [Real.pi_gt_three]
  have hV' := zero_lt_one.trans_le hV
  refine ⟨E,hE,a,ha,A*V,mul_pos hA hV',κ,hκ,L,hL,?_⟩
  intro η hη d ho
  let n := d+1
  let μ := volume.restrict (fundamentalCube d)
  let : IsFiniteMeasure μ := fundamentalCube_finite d
  let H := fun (z:ℂ) (x : Fin d→ℝ)=>oddTorusDensity F η z x
  let M := L*(n:ℝ)*(A^n*Real.exp (-κ*(n:ℝ)^2))
  have hM : 0≤M := by dsimp only [M];positivity
  dsimp only
  intro e he
  let c := -(e:ℂ)
  let r := a*(e+1/(n:ℝ)^2)
  have hg (x : Fin d→ℝ) (z : ℂ) (hz : z∈closedBall c r) : AnalyticAt ℂ (fun t=>H t x) z ∧ ‖H z x‖≤M := hw η hη d ho x e he z hz
  constructor
  · exact analyticOn_integral_of_common_bounded_disk (mu:=μ) (F:=H) (M:=M)
      (fun z _ => (physical_torus_measurable F η z d).aestronglyMeasurable)
      (Eventually.of_forall (fun x z hz => (hg x z hz).1))
      (Eventually.of_forall (fun x z hz => (hg x z hz).2))
  · intro z hz
    have h := norm_integral_le_of_norm_le_const (μ:=μ) (f:=H z) (C:=M) (Eventually.of_forall (fun x => (hg x z hz).2))
    change ‖oddTorusTerm F η d z‖≤M*(volume.restrict (fundamentalCube d)).real univ at h
    rw [angular_cube_volume] at h
    calc ‖oddTorusTerm F η d z‖≤M*V^d := h
      _≤M*V^n := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hV (Nat.le_succ d)) hM
      _=L*(n:ℝ)*((A*V)^n*Real.exp (-κ*(n:ℝ)^2)) := by dsimp only [M];rw [mul_pow];ring

theorem physical_particle_jet_estimate {s : ℕ} {F : Family s} (hF : Admissible F)
    {K : Set (Fin s→ℂ)} (hK : IsCompact K) (hsub : K⊆parameterSet F) :
    ∃ e₀>0,∃ B>0,∃ A>0,∃ κ>0,∃ L>0,∀ η∈K,∀ d : ℕ,Odd (d+1) →
      let n : ℕ := d+1
      ∀ e∈Icc (0:ℝ) e₀,AnalyticAt ℂ (oddTorusTerm F η d) (-(e:ℂ)) ∧ ∀ j : ℕ,
        ‖iteratedDeriv j (oddTorusTerm F η d) (-(e:ℂ))/(j.factorial:ℂ)‖≤
        (B*(n:ℝ)^2)^j*(L*(n:ℝ)*(A^n*Real.exp (-κ*(n:ℝ)^2))) := by
  obtain ⟨E,hE,a,ha,A,hA,κ,hκ,L,hL,hh⟩ := physical_particle_integral_disks hF hK hsub
  refine ⟨E,hE,2/a,div_pos (by norm_num) ha,A,hA,κ,hκ,L,hL,?_⟩
  intro η hη d ho
  let n := d+1
  let f := oddTorusTerm F η d
  have hN : (0:ℝ)<n := by positivity
  let M := L*(n:ℝ)*(A^n*Real.exp (-κ*(n:ℝ)^2))
  have hM : 0≤M := by dsimp only [M];positivity
  dsimp only
  intro e he
  let c := -(e:ℂ)
  let r := a*(e+1/(n:ℝ)^2)
  have hr : 0<r := by dsimp only [r];exact mul_pos ha (add_pos_of_nonneg_of_pos he.1 (by positivity))
  obtain ⟨hf,hb⟩ := hh η hη d ho e he
  refine ⟨hf c (mem_ball_self hr),?_⟩
  intro j
  have hjet := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (f:=f) (c:=c) j (half_pos hr) (C:=M)
    (DifferentiableOn.diffContOnCl (fun z hz => (hf z ((closedBall_subset_ball (half_lt_self hr)) ((by rwa [closure_ball _ (half_pos hr).ne'] at hz) : z∈closedBall c (r/2)))).differentiableAt.differentiableWithinAt))
    (fun z hz => hb z (closedBall_subset_closedBall (half_le_self hr.le) (sphere_subset_closedBall hz)))
  have hfac : (0:ℝ)<j.factorial := by exact_mod_cast j.factorial_pos
  have hrate : (r/2)⁻¹≤(2/a)*(n:ℝ)^2 := by
    apply (inv_le_iff_one_le_mul₀ (half_pos hr)).mpr
    have hp : 0≤e*(n:ℝ)^2 := mul_nonneg he.1 (sq_nonneg _)
    have heq : (r/2)*(2/a*(n:ℝ)^2)=e*(n:ℝ)^2+1 := by dsimp only [r];field_simp
    linarith only [heq,hp]
  change ‖iteratedDeriv j f c/(j.factorial:ℂ)‖≤(2/a*(n:ℝ)^2)^j*M
  rw [norm_div,Complex.norm_natCast]
  calc _≤((j.factorial:ℝ)*M/(r/2)^j)/(j.factorial:ℝ) := div_le_div_of_nonneg_right hjet hfac.le
    _=((r/2)⁻¹)^j*M := by rw [inv_pow];field_simp
    _≤_ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.mpr (half_pos hr).le) hrate j) hM

end
end LinIsing.UISDC.Negative
