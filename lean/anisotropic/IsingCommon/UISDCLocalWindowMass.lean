import IsingCommon.UISDCLocalOtherMass
import IsingCommon.UISDCLocalUniformMiddle

/-! The scale chosen by the discarded-sector estimate can be smaller
than 1/16. The identical rounded saddle and the actual adjacent models
control the entire enlarged retained window, manuscript lines 2541–2546
and 2602–2614. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter BoundaryJets.NegativeEdge
open scoped Topology BigOperators

theorem middle_window_scales {θ : ℝ} (hθ : 0<θ) (M : ℕ) :
    ∀ᶠ j : ℕ in atTop, 1≤j ∧ 16≤Real.log (j:ℝ) ∧ ∀ n : ℕ, middle θ n j →
      M≤n ∧ (n:ℝ)^2≤j ∧ (j:ℝ)≤(n:ℝ)^3 := by
  have hL := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop
    (max 16 (M:ℝ))
  have h3 := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_le_const (pow_pos hθ 3)
  filter_upwards [middle_winding_scales hθ zero_lt_one,hL,h3] with j hg hLM h3
  let J : ℝ := j
  let L := Real.log J
  have hJ : 0<J := by dsimp only [J];exact_mod_cast hg.1
  have h16 : 16≤L := (le_max_left _ _).trans hLM
  have hL' : 0<L := by linarith only [h16]
  have hL3 : L^3≤θ^3*J := (div_le_iff₀ hJ).mp (by
    simpa only [Function.comp_apply,one_mul,add_zero] using h3)
  refine ⟨hg.1,h16,?_⟩
  intro n hn
  let N : ℝ := n
  have hN : 0≤N := Nat.cast_nonneg n
  have hM : (M:ℝ)≤N := ((le_max_right _ _).trans hLM).trans (hg.2 n hn).2.le
  have hscale := (hg.2 n hn).1
  have hsmall : N≤Real.sqrt J := by
    have H := (div_le_iff₀ (Real.sqrt_pos.mpr hJ)).mp hscale
    simpa only [one_mul] using H
  have hN2 : N^2≤J := (pow_le_pow_left₀ hN hsmall 2).trans_eq (Real.sq_sqrt hJ.le)
  have hlo : θ*J≤N^2*L := (div_le_iff₀ hL').mp (by
    rw [mul_div_assoc]
    exact hn.1)
  have hLN : L≤θ*N := by
    apply le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hθ.le hN)
    apply (mul_le_mul_iff_left₀ hL').mp
    nlinarith only [hL3,mul_le_mul_of_nonneg_left hlo (sq_nonneg θ)]
  change (M:ℝ)≤(n:ℝ) at hM
  refine ⟨Nat.cast_le.mp hM,hN2,?_⟩
  apply (mul_le_mul_iff_right₀ hθ).mp
  calc
    θ*J≤N^2*L := hlo
    _≤N^2*(θ*N) := mul_le_mul_of_nonneg_left hLN (sq_nonneg N)
    _=θ*N^3 := by ring

theorem middle_thinner_cutoff {θ : ℝ} (hθ : 0<θ) (hle : θ≤1/16)
    {n j : ℕ} (hj : 1≤j) (h : middle (1/16) n j) : middle θ n j := by
  let X := (j:ℝ)/Real.log j
  have hX : 0≤X := div_nonneg (Nat.cast_nonneg j) (Real.log_nonneg (by exact_mod_cast hj))
  exact ⟨(mul_le_mul_of_nonneg_right hle hX).trans h.1,
    h.2.trans (div_le_div_of_nonneg_left hX hθ hle)⟩

theorem prescribed_quadratic_loss_window {d : ℕ} {F : Family d} (hF : Admissible F)
    {η : Fin d→ℂ} (hη : η∈parameterSet F) {θ : ℝ} (hθ : 0<θ) (hle : θ≤1/16) :
    let n := resonantParticle F.denominator
    let J := fun k => nearestSaddleOrder (centerConstant F η) (n k)
    ∃ C : ℝ, ∀ᶠ k in atTop, ∀ m : ℕ, Odd m → F.denominator∣m → middle θ m (J k) →
      logModel F η m (J k)-logModel F η (n k) (J k) ≤
        -(1/4)*((m:ℝ)-(n k:ℝ))^2*Real.log (J k)+C*|(m:ℝ)-(n k:ℝ)| := by
  let p := F.denominator
  let n := resonantParticle p
  let c := centerConstant F η
  let J := fun k => nearestSaddleOrder c (n k)
  have hp : 0<p := by have h := hF.1; change 0<F.denominator;omega
  have hodd : Odd p := hF.2.1
  have hmono : StrictMono n := resonant_strict hp
  obtain ⟨E,_,hbound⟩ := physical_adjacent_model_midpoint hF hη p hp
  obtain ⟨N,hN⟩ := eventually_atTop.mp hbound
  obtain ⟨hJ,hcenter,_⟩ := prescribed_order_on_every_odd_multiple F hF η
  have hsc := hJ.eventually (middle_window_scales hθ N)
  have hg := ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).comp hJ).eventually_ge_atTop
    (2*(Real.log 2+2+2*c))
  refine ⟨1+E,?_⟩
  filter_upwards [hsc,hg,hcenter] with k hsc hlog hc m hm hpDiv hmM
  obtain ⟨t,ht⟩ := all_odd_multiples hm hpDiv
  change m=n t at ht
  subst m
  let j := J k
  let x := fun i => (n i:ℝ)
  let f := fun i => logModel F η (n i) j
  have hj : (0:ℝ)<j := by exact_mod_cast hsc.1
  have hxs : StrictMono x := fun a b hab => Nat.cast_lt.mpr (hmono hab)
  have hpos (i) : 0<x i := by dsimp only [x,n,resonantParticle];positivity
  have hone : 1≤x k := by
    change (1:ℝ)≤(n k:ℝ)
    have hnpos : 0<n k := Nat.cast_pos.mp (show (0:ℝ)<(n k:ℝ) from hpos k)
    exact_mod_cast Nat.succ_le_of_lt hnpos
  have hC : |realSlope c j (x k)|≤1 := hc.2.2.1.trans ((div_le_iff₀ (hpos k)).mpr (by linarith))
  have hcen : middle θ (n k) j := middle_thinner_cutoff hθ hle hsc.1 hc.2.2.2
  have hsucc (i : ℕ) : n (i+1)=n i+2*p := resonant_step _ _
  have hsuccR (i : ℕ) : x (i+1)=x i+2*(p:ℝ) := by
    change (n (i+1):ℝ)=(n i:ℝ)+2*(p:ℝ)
    exact_mod_cast hsucc i
  have step {a b i : ℕ} (ha : middle θ (n a) j) (hb : middle θ (n b) j)
      (hai : a ≤ i) (hib : i < b) :
      |(f (i+1)-f i)/(x (i+1)-x i)-realSlope c j ((x i+x (i+1))/2)|≤E := by
    have hi := hsc.2.2 (n i) (middle_between ha hb (hmono.monotone hai) (hmono.monotone hib.le))
    have hi' := hsc.2.2 (n (i+1)) (middle_between ha hb (hmono.monotone (by omega)) (hmono.monotone (by omega)))
    have hshape := integer_shape_le_square hi'.2.1
    rw [hsucc] at hshape
    have H := hN (n i) hi.1 (resonant_odd hodd i) j hsc.1 hshape hi.2.2
    rw [show x (i+1)-x i=2*p by rw [hsuccR];ring,
      show (x i+x (i+1))/2=x i+p by rw [hsuccR];ring]
    simpa only [f,x,hsucc,c] using H
  rcases le_total k t with hkt|htk
  · have hh := right_grid_chain x f hxs hkt hj (hpos k) (hsc.2.2 _ hmM).2.1 hlog hC (fun _ => step hcen hmM)
    have hd : 0≤x t-x k := sub_nonneg.mpr (hxs.monotone hkt)
    change f t-f k≤ -(1/4)*(x t-x k)^2*Real.log (j:ℝ)+(1+E)*|x t-x k|
    rw [abs_of_nonneg hd]
    linear_combination hh
  · have hh := left_grid_chain x f hxs htk hj (hpos t) (hsc.2.2 _ hcen).2.1 hlog hC (fun _ => step hmM hcen)
    have hd : x t-x k≤0 := sub_nonpos.mpr (hxs.monotone htk)
    change f t-f k≤ -(1/4)*(x t-x k)^2*Real.log (j:ℝ)+(1+E)*|x t-x k|
    rw [abs_of_nonpos hd]
    linear_combination hh


theorem all_other_physical_model_mass_window {d : ℕ} {F : Family d} (hF : Admissible F)
    {η : Fin d→ℂ} (hη : η∈parameterSet F) {θ : ℝ} (hθ : 0<θ) (hle : θ≤1/16) :
    let n := resonantParticle F.denominator
    let J := fun k => nearestSaddleOrder (centerConstant F η) (n k)
    Tendsto (fun k => otherMiddleMass F η θ (n k) (J k)/‖model F η (n k) (J k)‖)
      atTop (𝓝 0) := by
  classical
  let p := F.denominator
  let n := resonantParticle p
  let J := fun k => nearestSaddleOrder (centerConstant F η) (n k)
  obtain ⟨C,hq⟩ := prescribed_quadratic_loss_window hF hη hθ hle
  have hJ := (prescribed_order_on_every_odd_multiple F hF η).1
  have hjR : Tendsto (fun k => (J k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hJ
  have hinv := (tendsto_inv_atTop_zero.comp hjR)
  have hsum := hinv.add (hinv.pow 2)
  have hlimit : Tendsto (fun k => ((J k:ℝ)+1)/(J k:ℝ)^2) atTop (𝓝 0) := by
    apply (show Tendsto (fun k => (J k:ℝ)⁻¹+((J k:ℝ)⁻¹)^2) atTop (𝓝 0) by simpa using hsum).congr'
    filter_upwards [hJ.eventually_ge_atTop 1] with k hk
    have hpos : (0:ℝ)<J k := by dsimp only [J];exact_mod_cast hk
    field_simp
  apply squeeze_zero' _ _ hlimit
  · exact Eventually.of_forall (fun k => div_nonneg (tsum_nonneg (fun m => by split_ifs <;> positivity)) (norm_nonneg _))
  have hg := (Real.tendsto_log_atTop.comp hjR).eventually_ge_atTop (8*|C|)
  filter_upwards [hq,hJ.eventually (middle_window_scales hθ 0),hg] with k hL hsc hlog
  let j := J k
  let D := ‖model F η (n k) j‖
  let w := fun m : ℕ =>
    if m ≠ n k ∧ Odd m ∧ p∣m ∧ middle θ m j then ‖model F η m j‖ else 0
  have hj : (1:ℝ)≤j := by exact_mod_cast hsc.1
  have hjp : (0:ℝ)<j := zero_lt_one.trans_le hj
  have hfinite : ∑' m,w m=∑ m∈Finset.range (j+1),w m := by
    apply tsum_eq_sum
    intro m hm
    apply ite_eq_right
    rintro ⟨_,_,_,hM⟩
    have hsq : m^2≤j := by exact_mod_cast (hsc.2.2 m hM).2.1
    have hle : m≤m^2 := by
      by_cases hz : m=0
      · simp [hz]
      · rw [pow_two]
        exact Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero hz)
    exact hm (Finset.mem_range.mpr (by omega))
  have hw (m : ℕ) : w m/D≤1/(j:ℝ)^2 := by
    dsimp only [w]
    split_ifs with ht
    · rcases ht with ⟨hm,ho,hDiv,hM⟩
      obtain ⟨l,hl⟩ := all_odd_multiples ho hDiv
      have hne : l≠k := by intro h;apply hm;simpa [h,n,p] using hl
      have hgap := resonant_gap hF.1 hne
      change (6:ℝ)≤|(n l:ℝ)-(n k:ℝ)| at hgap
      change m=n l at hl
      rw [←hl] at hgap
      exact off_center_ratio_bound hj hgap hlog (hL m ho hDiv hM)
    · simpa only [zero_div] using (show (0:ℝ)≤1/(j:ℝ)^2 by positivity)
  change (∑' m,w m)/D≤((j:ℝ)+1)/(j:ℝ)^2
  rw [hfinite,Finset.sum_div]
  calc
    _ ≤ ∑ _m∈Finset.range (j+1), 1/(j:ℝ)^2 := Finset.sum_le_sum (fun m _ => hw m)
    _ = _ := by simp [div_eq_mul_inv]


end
end LinIsing.UISDC.Negative
