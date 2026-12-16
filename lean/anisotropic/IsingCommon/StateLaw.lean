import IsingCommon.StateHole

/-! Finite-window functionals: the actual free box or a homogeneous Gibbs law restricted to it. -/

namespace LinIsing.UISDC.RealSpin.Equality
noncomputable section
open RealPlane BoundaryJets.Physical Graph Two Gibbs Filter External MeasureTheory Edges
open scoped BigOperators Topology
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

inductive Scheme (x y : ℝ)
  | free
  | gibbs (μ : Measure Configuration) (h : homogeneousGibbs x y μ)

variable {x y : ℝ} {D : Finset Λ}

def av (H : Obs D) : Obs D →ₗ[ℝ] ℝ where
  toFun := avg H
  map_add' := avg_add' H
  map_smul' c f := avg_scale H f c

def Scheme.law (s : Scheme x y) (D : Finset Λ) : Obs D →ₗ[ℝ] ℝ :=
  match s with
  | .free => av (energy D none x y)
  | .gibbs μ h => let _:=h.1; infiniteLaw μ D

theorem avg_some (x y : ℝ) (D : Finset Λ) (A : Obs D) (ξ : Configuration) :
    avg (energy D (some ξ) x y) A = ∑ a, A a * conditionalWeight x y D ξ a := by
  rw [energy_some]
  apply Finset.sum_congr rfl
  intro a _
  exact mul_comm _ _

theorem Scheme.law_const (s : Scheme x y) (D : Finset Λ) (c : ℝ) :
    s.law D (fun _=>c) = c := by
  cases s with
  | free => exact avg_const _ c
  | gibbs μ h =>
    let _:=h.1
    change (∫ _:Configuration,c ∂μ)=_
    rw [integral_const,probReal_univ,one_smul]

theorem Scheme.law_le (s : Scheme x y) (A : Obs D) {c : ℝ}
    (hc : ∀ b : Exterior,avg (energy D b x y) A ≤ c) : s.law D A ≤ c := by
  cases s with
  | free => exact hc none
  | gibbs μ h =>
    let _:=h.1
    change (∫ σ,A (localSpins D σ) ∂μ) ≤ c
    rw [gibbs_local_expectation h]
    have hi : Integrable (fun ξ=>∑ a,A a * conditionalWeight x y D ξ a) μ :=
      integrable_finsetSum _ (fun a _=>(conditional_integrable x y D a).const_mul _)
    have g:=integral_mono hi (integrable_const c) (fun ξ=>by rw [←avg_some]; exact hc _)
    rwa [integral_const,probReal_univ,one_smul] at g

theorem Scheme.le_law (s : Scheme x y) (A : Obs D) {c : ℝ}
    (hc : ∀ b : Exterior,c≤avg (energy D b x y) A) : c≤s.law D A := by
  have h:=s.law_le (-A) (c:= -c) (fun b=>by
    change av (energy D b x y) (-A)≤ -c
    rw [map_neg]
    exact neg_le_neg (hc b))
  simpa only [map_neg,neg_le_neg_iff] using h

theorem Scheme.le_plus (s : Scheme x y) (hx : 0≤x) (hy : 0≤y)
    {A : Obs D} (hA : Positive A) :
    s.law D A ≤ avg (energy D top x y) A :=
  s.law_le A (fun b=>comparison_box hx hy b hA)

def certificate (J a b e : ℝ) (A B E : Obs D) :=
  (alpha J-beta J*e) • (alpha J • A-beta J • B) -
    (alpha J*a-beta J*b) • ((fun _=>alpha J)-beta J • E)

theorem certificate_iff {L : Obs D →ₗ[ℝ] ℝ} (hL : ∀ c:ℝ,L (fun _=>c)=c)
    {J a b e : ℝ} {A B E : Obs D} :
    L (certificate J a b e A B E)≤0 ↔ cutIneq J (L A) (L B) (L E) a b e := by
  rw [certificate,map_sub,map_smul,map_smul,map_sub,map_sub,map_smul,map_smul,map_smul,hL]
  simp only [smul_eq_mul,sub_nonpos,cutIneq]
  rw [mul_comm (alpha J-beta J*e)]

theorem Scheme.law_hole (s : Scheme x y) (hx : 0≤x) (hy : 0≤y)
    {i d : Λ} (hd : direction d) (hi : i∈D) (hj : i+d∈D) {A : Obs D} (ha : Positive A) :
    let E:=bondAt D i d
    let B:=A*E
    let L:=s.law D
    let H:=energy D top x y
    cutIneq (Edges.strength x y d) (L A) (L B) (L E) (avg H A) (avg H B) (avg H E) := by
  dsimp only
  rw [←certificate_iff (s.law_const D)]
  apply s.law_le
  intro b
  exact (certificate_iff (L:=av (energy D b x y)) (avg_const _)).mpr
    (comparison_hole hx hy b hd hi hj ha)

end
end LinIsing.UISDC.RealSpin.Equality

