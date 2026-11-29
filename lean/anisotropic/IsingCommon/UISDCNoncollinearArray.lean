import IsingCommon.UISDCNoncollinearBranch
import IsingCommon.UISDCLocalGaussianWeight

/-! The actual transfer-curve arrays in §5 at independent complex angles.
A single imaginary translation resolves every reciprocal angular pair,
including when only some of the original angles are real. -/
noncomputable section
namespace LinIsing.UISDC.Noncollinear
open Set Complex Filter PhysicalResidues Cluster Negative
open scoped Topology BigOperators

def pair (neg : Bool) (h B q w : ℂ) : ℂ :=
  filledPair B (rho neg h B q) (rho neg h B w) (ISO.anglePoint q) (ISO.anglePoint w)

def dividedPair (neg : Bool) (h B q w : ℂ) : ℂ :=
  (4*B*rho neg h B q*rho neg h B w)/(1-rho neg h B q*rho neg h B w)^2

theorem sine_pair (neg : Bool) (h B q w : ℂ) :
    pair neg h B q w = sin ((q-w)/2)^2 * dividedPair neg h B q w := by
  let u := rho neg h B q
  let v := rho neg h B w
  have hq : ISO.anglePoint q≠0 := Complex.exp_ne_zero _
  have hw : ISO.anglePoint w≠0 := Complex.exp_ne_zero _
  change B*ISO.pairSquared u v (ISO.anglePoint q) (ISO.anglePoint w) =
    sin ((q-w)/2)^2 * (4*B*u*v/(1-u*v)^2)
  unfold ISO.pairSquared
  by_cases hd : 1-u*v=0
  · simp [hd]
  have hs := ISO.sine_half_difference q w
  field_simp [hq,hw,hd] at hs ⊢
  linear_combination -B*u*v*hs

theorem dispersion (neg : Bool) (h B q : ℂ) :
    ISO.solvesDispersion (transferW (h+B*(endpoint neg:ℂ)) B (ISO.anglePoint q)) (rho neg h B q) := by
  have e : transferW (h+B*(endpoint neg:ℂ)) B (ISO.anglePoint q)=W neg h B q := by
    unfold transferW ISO.spectralTrace W
    rw [ISO.anglePoint_trace]
    ring
  rw [e]
  exact ISO.upperRoot_solves _

theorem translated_character_norm (q : ℂ) (e : ℝ) :
    ‖ISO.anglePoint (q+(e:ℂ)*I)‖=Real.exp (-q.im-e) := by
  unfold ISO.anglePoint
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]
  ring

theorem eventual_angular_gap (q w : ℂ) : ∀ᶠ e : ℝ in 𝓝[>] 0,
    1-ISO.anglePoint (q+(e:ℂ)*I)*ISO.anglePoint (w+(e:ℂ)*I)≠0 := by
  suffices hh : ∀ᶠ e : ℝ in 𝓝[>] 0,-q.im-e+(-w.im-e)≠0 by
    filter_upwards [hh] with e he
    intro h
    have hx := congrArg norm (sub_eq_zero.mp h)
    rw [norm_one,norm_mul,translated_character_norm,translated_character_norm,←Real.exp_add,eq_comm,Real.exp_eq_one_iff] at hx
    exact he hx
  by_cases h : -q.im-w.im=0
  · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with e he
    have he' : 0<e := he
    linarith
  · have hc : Continuous (fun e : ℝ => -q.im-e+(-w.im-e)) := by fun_prop
    have hn : -q.im-(0:ℝ)+(-w.im-0)≠0 := by intro hz;apply h;linarith
    exact ((hc.continuousAt (x:=0)).eventually_ne hn).filter_mono nhdsWithin_le_nhds

theorem physical_pair_limit {n : ℕ} (neg : Bool) (h B : ℂ) (q : Fin n→ℂ) {M δ : ℝ}
    (hδ : 0<δ) (hU : ∀ i,‖rho neg h B (q i)‖≤M)
    (hD : ∀ i j,δ≤‖1-rho neg h B (q i)*rho neg h B (q j)‖)
    (hP : ∀ i j,i≠j→‖pair neg h B (q i) (q j)‖≤M)
    (ha : ∀ i,AnalyticAt ℂ arcoshLift (W neg h B (q i))) :
    isPairLimit M δ (fun i j => pair neg h B (q i) (q j)) := by
  let u := rho neg h B
  let P := pair neg h B
  let a := fun (e : ℝ) (i : Fin n) => q i+(e:ℂ)*I
  let U := fun e i => u (a e i)
  let Z := fun e i => ISO.anglePoint (a e i)
  let H := fun e i j => P (a e i) (a e j)
  have hshift (i : Fin n) : Tendsto (fun e : ℝ => a e i) (𝓝 0) (𝓝 (q i)) := by
    have hh : Continuous (fun e : ℝ => a e i) := by dsimp [a];fun_prop
    simpa only [a,ofReal_zero,zero_mul,add_zero] using (hh.continuousAt (x:=0)).tendsto
  have hu (i : Fin n) : Tendsto (fun e => U e i) (𝓝 0) (𝓝 (u (q i))) := by
    have hc : Continuous (W neg h B) := by unfold W;fun_prop
    exact ((upperRoot_analytic_of_germ (ha i)).continuousAt.comp hc.continuousAt).tendsto.comp (hshift i)
  have hz (i : Fin n) : Tendsto (fun e => Z e i) (𝓝 0) (𝓝 (ISO.anglePoint (q i))) := by
    have hc : Continuous ISO.anglePoint := by unfold ISO.anglePoint;fun_prop
    exact hc.continuousAt.tendsto.comp (hshift i)
  have ht (i j : Fin n) : Tendsto (fun e => 1-U e i*U e j) (𝓝 0) (𝓝 (1-u (q i)*u (q j))) :=
    tendsto_const_nhds.sub ((hu i).mul (hu j))
  have hne (i j : Fin n) : 1-u (q i)*u (q j)≠0 := norm_pos_iff.mp (hδ.trans_le (hD i j))
  have hp (i j : Fin n) : Tendsto (fun e => H e i j) (𝓝 0) (𝓝 (P (q i) (q j))) := by
    have hdZ := mul_ne_zero (Complex.exp_ne_zero (q i*I)) (Complex.exp_ne_zero (q j*I))
    exact ((((hu i).mul (hu j)).neg.div ((hz i).mul (hz j)) hdZ).mul
      ((((hz i).sub (hz j)).div (ht i j) (hne i j)).pow 2)).const_mul B
  let Q := (fun e : ℝ => (U e,H e))
  have hlim : Tendsto Q (𝓝[>] 0) (𝓝 ((fun i=>u (q i)),fun i j=>P (q i) (q j))) :=
    ((tendsto_pi_nhds.mpr hu).prodMk_nhds (tendsto_pi_nhds.mpr (fun i=>tendsto_pi_nhds.mpr (hp i)))).mono_left nhdsWithin_le_nhds
  refine ⟨fun i=>u (q i),hU,hD,hP,mem_closure_of_tendsto hlim ?_⟩
  have hgap : ∀ᶠ e : ℝ in 𝓝[>] 0,∀ i j,1-U e i*U e j≠0 := by
    apply eventually_all.mpr;intro i
    apply eventually_all.mpr;intro j
    exact ((ht i j).eventually_ne (hne i j)).filter_mono nhdsWithin_le_nhds
  have hZ : ∀ᶠ e : ℝ in 𝓝[>] 0,∀ i j,1-Z e i*Z e j≠0 := by
    exact eventually_all.mpr (fun i=>eventually_all.mpr (fun j=>eventual_angular_gap (q i) (q j)))
  filter_upwards [hgap,hZ] with e he hz'
  exact ⟨Z e,hz',fun i j _ => weighted_pair_factor (dispersion neg h B (a e i)) (dispersion neg h B (a e j))
    (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) (he i j) (hz' i j)⟩

end LinIsing.UISDC.Noncollinear
