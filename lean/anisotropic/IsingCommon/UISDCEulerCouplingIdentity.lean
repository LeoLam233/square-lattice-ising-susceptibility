import IsingCommon.UISDCEulerNormalPolynomial
import IsingCommon.UISDCBoundaryTargets
import IsingCommon.UISDCRealRectangleIdentity
import IsingCommon.UISDCFrechetCircle
import IsingCommon.UISDCLineInterior

/-! Lines 2825–2831. The actual Euler iterates are holomorphic on the
original domain. A germ polynomial identity propagates throughout that
connected domain. After division off the fixed line, continuity in the
second coupling restores the normalized identity on the line itself. -/

noncomputable section
namespace LinIsing.UISDC.Euler
open Targets MvPolynomial Set Filter
open scoped Topology

def radialJets (f : Coupling → ℂ) (n : ℕ) (k : Coupling) (i : Fin n) : ℂ :=
  (eulerDeriv^[i.val]) f k

theorem euler_holomorphic {D : Set Coupling} (ho : IsOpen D) {f : Coupling → ℂ}
    (hf : DifferentiableOn ℂ f D) : DifferentiableOn ℂ (eulerDeriv f) D := by
  let e₁ : Coupling := (1,0)
  let e₂ : Coupling := (0,1)
  have h₁ := Noncollinear.holomorphic_partial ho hf (v:=e₁) (by simp [e₁, Prod.norm_def])
  have h₂ := Noncollinear.holomorphic_partial ho hf (v:=e₂) (by simp [e₂, Prod.norm_def])
  apply ((differentiable_fst.differentiableOn.mul h₁).add
    (differentiable_snd.differentiableOn.mul h₂)).congr
  intro k _
  have hk : k.1 • e₁ + k.2 • e₂ = k := by ext <;> simp [e₁,e₂]
  calc
    fderiv ℂ f k k = fderiv ℂ f k (k.1 • e₁+k.2 • e₂) := congrArg _ hk.symm
    _ = _ := by simp only [map_add, map_smul, smul_eq_mul, Pi.add_apply, Pi.mul_apply]

theorem euler_iterate_holomorphic {D : Set Coupling} (ho : IsOpen D) {f : Coupling → ℂ}
    (hf : DifferentiableOn ℂ f D) (j : ℕ) :
    DifferentiableOn ℂ ((eulerDeriv^[j]) f) D := by
  induction j with
  | zero => exact hf
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact euler_holomorphic ho ih

theorem joint_polynomial_holomorphic {ι : Type*} {D : Set Coupling} {a : Coupling → ι → ℂ}
    (ha : ∀ i, DifferentiableOn ℂ (fun k => a k i) D) (P : MvPolynomial ι ℂ) :
    DifferentiableOn ℂ (fun k => eval (a k) P) D := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa only [eval_C] using (differentiableOn_const (c:=c))
  | add p q hp hq => simpa only [map_add] using! hp.add hq
  | mul_X p i hp => simpa only [map_mul, eval_X] using! hp.mul (ha i)

def radialTuple (f : Coupling → ℂ) (n : ℕ) (k : Coupling) : Fin (n+2) → ℂ :=
  Fin.cons k.1 (Fin.cons k.2 (radialJets f n k))

theorem propagate_radial_polynomial {D : Set Coupling} (ho : IsOpen D) (hc : IsConnected D)
    {f : Coupling → ℂ} (hf : DifferentiableOn ℂ f D) {q : Coupling} (hq : q ∈ D)
    {n : ℕ} {P : MvPolynomial (Fin (n+2)) ℂ}
    (h : ∀ᶠ k in 𝓝 q, eval (radialTuple f n k) P = 0) :
    ∀ k ∈ D, eval (radialTuple f n k) P = 0 := by
  have hv (i : Fin (n+2)) : DifferentiableOn ℂ (fun k => radialTuple f n k i) D := by
    induction i using Fin.cases with
    | zero => exact differentiable_fst.differentiableOn
    | succ i =>
      induction i using Fin.cases with
      | zero => exact differentiable_snd.differentiableOn
      | succ i => exact euler_iterate_holomorphic ho hf i.val
  have he := RealLattice.bidisk_propagation ho hc.isPreconnected
    (joint_polynomial_holomorphic hv P) (differentiableOn_const (c:=0)) hq h
  exact fun _ hk => he hk

def normalEvaluation {n : ℕ} (ratio : ℂ) (f : Coupling → ℂ) (Q : Polynomial (JetRing n))
    (k : Coupling) : ℂ :=
  Q.eval₂ (eval (Fin.cons (2*k.1) (radialJets f n k))) (k.2-ratio*k.1)

theorem normal_evaluation_holomorphic {D : Set Coupling} (ho : IsOpen D) {f : Coupling → ℂ}
    (hf : DifferentiableOn ℂ f D) (ratio : ℂ) {n : ℕ} (Q : Polynomial (JetRing n)) :
    DifferentiableOn ℂ (normalEvaluation ratio f Q) D := by
  let v := fun k : Coupling => (Fin.cons (2*k.1) (radialJets f n k) : Fin (n+1) → ℂ)
  have hv (i : Fin (n+1)) : DifferentiableOn ℂ (fun k => v k i) D := by
    induction i using Fin.cases with
    | zero => exact (differentiableOn_const (c:=(2:ℂ))).mul differentiable_fst.differentiableOn
    | succ i => exact euler_iterate_holomorphic ho hf i.val
  have hn : DifferentiableOn ℂ (fun k : Coupling => k.2-ratio*k.1) D :=
    differentiable_snd.differentiableOn.sub ((differentiableOn_const (c:=ratio)).mul differentiable_fst.differentiableOn)
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    change DifferentiableOn ℂ (fun k => (p+q).eval₂ (eval (v k)) (k.2-ratio*k.1)) D
    simp only [Polynomial.eval₂_add]
    exact hp.add hq
  | monomial m a =>
    change DifferentiableOn ℂ (fun k => (Polynomial.monomial m a).eval₂ (eval (v k)) (k.2-ratio*k.1)) D
    simp only [Polynomial.eval₂_monomial]
    exact (joint_polynomial_holomorphic hv a).mul (hn.pow m)

/-- Nonzero transverse coordinates form a dense set on each open slice
in the second coupling. This is also valid at its intersection with the
axis and for arbitrary order of the common factor. -/
theorem restore_on_prescribed_line {D : Set Coupling} (ho : IsOpen D) (ratio : ℂ)
    {b : Coupling → ℂ} (hb : ContinuousOn b D)
    (hz : ∀ k ∈ D, k.2-ratio*k.1 ≠ 0 → b k = 0) :
    ∀ k ∈ D, b k = 0 := by
  intro k hk
  by_cases he : k.2-ratio*k.1=0
  · let c := fun u : ℂ => (k.1,k.2+u)
    have hc : Tendsto c (𝓝 0) (𝓝 k) := by
      have cc : Continuous c := continuous_const.prodMk (continuous_const.add continuous_id)
      simpa [c] using (cc.continuousAt (x:=0)).tendsto
    have hd := (hc.eventually (ho.mem_nhds hk)).filter_mono (nhdsWithin_le_nhds (s:={0}ᶜ))
    have hz' : (fun u => b (c u)) =ᶠ[𝓝[≠] (0 : ℂ)] fun _ => 0 := by
      filter_upwards [hd, self_mem_nhdsWithin] with u hu hne
      apply hz _ hu
      have hcoord : (c u).2-ratio*(c u).1=u := by dsimp [c]; linear_combination he
      rw [hcoord]
      exact hne
    have ht : Tendsto (fun u => b (c u)) (𝓝[≠] (0:ℂ)) (𝓝 (b k)) :=
      ((hb.continuousAt (ho.mem_nhds hk)).tendsto.comp hc).mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' hz'.symm)
  · exact hz k hk he

theorem primitive_identity_on_domain {D : Set Coupling} (ho : IsOpen D) (hc : IsConnected D)
    {f : Coupling → ℂ} (hf : DifferentiableOn ℂ f D) {q : Coupling} (hq : q ∈ D)
    {n : ℕ} {P : MvPolynomial (Fin (n+2)) ℂ} (hP : P ≠ 0) (ratio : ℂ)
    (h : ∀ᶠ k in 𝓝 q, eval (radialTuple f n k) P = 0) :
    ∃ Q : Polynomial (JetRing n), Q.coeff 0 ≠ 0 ∧
      ∀ k ∈ D, normalEvaluation ratio f Q k = 0 := by
  obtain ⟨Q, hfactor, hcoeff⟩ := primitive_normal_polynomial ratio hP
  refine ⟨Q, hcoeff, restore_on_prescribed_line ho ratio
    (normal_evaluation_holomorphic ho hf ratio Q).continuousOn ?_⟩
  intro k hk hne
  have H := propagate_radial_polynomial ho hc hf hq h k hk
  have HE := evaluate_normal_polynomial ratio (k.2-ratio*k.1) (2*k.1) (radialJets f n k) P
  have hx : 2*k.1/2=k.1 := by ring
  have hy : k.2-ratio*k.1+ratio*(2*k.1)/2=k.2 := by ring
  rw [hx, hy, ←show radialTuple f n k=Fin.cons k.1 (Fin.cons k.2 (radialJets f n k)) from rfl,
    H, hfactor, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X] at HE
  exact (mul_eq_zero.mp HE).resolve_left (pow_ne_zero _ hne)

theorem primitive_identity_on_slice {D : Set Coupling} (ho : IsOpen D) (hc : IsConnected D)
    {f : Coupling → ℂ} (hf : DifferentiableOn ℂ f D) {q : Coupling} (hq : q ∈ D)
    {n : ℕ} {P : MvPolynomial (Fin (n+2)) ℂ} (hP : P ≠ 0) (ratio : ℝ)
    (h : ∀ᶠ k in 𝓝 q, eval (radialTuple f n k) P = 0) :
    ∃ Q : JetRing n, Q ≠ 0 ∧ ∀ t, slice ratio t ∈ D →
      eval (Fin.cons t (radialJets f n (slice ratio t))) Q = 0 := by
  obtain ⟨Q,hn,hz⟩ := primitive_identity_on_domain ho hc hf hq hP (ratio:ℂ) h
  refine ⟨Q.coeff 0, hn, ?_⟩
  intro t ht
  have he := hz _ ht
  change Q.eval₂ (eval (Fin.cons (2*(t/2)) (radialJets f n (slice ratio t))))
    ((ratio:ℂ)*t/2-(ratio:ℂ)*(t/2)) = 0 at he
  rw [show 2*(t/2)=t by ring, show (ratio:ℂ)*t/2-(ratio:ℂ)*(t/2)=0 by ring,
    evaluate_normal_zero] at he
  exact he

end LinIsing.UISDC.Euler
