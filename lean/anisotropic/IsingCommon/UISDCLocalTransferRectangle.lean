import IsingCommon.UISDCLocalTransferCollar
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Topology.MetricSpace.Thickening

/-! The original open rectangle and its actual boundary. Compactness
extracts one parameter radius. The real-part inequalities are assumed
only on the open physical side and proved on the full closure. -/
namespace LinIsing.UISDC.Transfer
noncomputable section
open Set Filter Metric MeasureTheory BoundaryJets.Tails
open scoped Topology BigOperators

def closedRectangle (a b h : ℝ) : Set ℂ := Complex.reProdIm (Icc a b) (Icc 0 h)
def openRectangle (a b h : ℝ) : Set ℂ := Complex.reProdIm (Ioo a b) (Ioo 0 h)

theorem interior_closedRectangle (a b h : ℝ) :
    interior (closedRectangle a b h)=openRectangle a b h := by
  simp only [closedRectangle,openRectangle,Complex.interior_reProdIm,interior_Icc]

theorem closure_openRectangle {a b h : ℝ} (hab : a<b) (hh : 0<h) :
    closure (openRectangle a b h)=closedRectangle a b h := by
  simp only [openRectangle,closedRectangle,Complex.closure_reProdIm,closure_Ioo hab.ne,closure_Ioo hh.ne]

theorem compact_closedRectangle (a b h : ℝ) : IsCompact (closedRectangle a b h) :=
  Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_Icc.reProdIm isClosed_Icc, isCompact_Icc.isBounded.reProdIm isCompact_Icc.isBounded⟩

theorem convex_closedRectangle (a b h : ℝ) : Convex ℝ (closedRectangle a b h) :=
  ((convex_Icc a b).linear_preimage Complex.reCLM.toLinearMap).inter
    ((convex_Icc 0 h).linear_preimage Complex.imCLM.toLinearMap)

def sourceTheta (N : ℕ) (total q₀ : ℝ) : ℝ := Winding.centeredAngle (total-(N:ℝ)*q₀)

/-- Every torus configuration under this parametrization has exactly the
prescribed total momentum modulo 2π, including both tie choices. -/
theorem total_momentum_lift (d : ℕ) (total q₀ : ℝ) (x : Fin d → ℝ) :
    ∃ k : ℤ, ∑ i,inputAngles d q₀ (sourceTheta (d+1) total q₀) x i=total+2*Real.pi*k := by
  let a := total-((d+1:ℕ):ℝ)*q₀
  let θ := Winding.centeredAngle a
  refine ⟨transferLiftIndex θ x-round (a/(2*Real.pi)),?_⟩
  change (∑ i, (q₀+transferConstrainedAngles d θ x i))=_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    transferConstrainedAngles_lift, transferAffineAngles_sum]
  dsimp only [θ,a,Winding.centeredAngle]
  push_cast
  ring

theorem sine_weight_physical (d n : ℕ) (hn : n≤d+1) (q₀ θ : ℝ) (x : Fin d → ℝ) :
    transferSineWeight d n hn θ x=retainedSines (fun i : Fin n =>
      inputAngles d q₀ θ x (Fin.castLE hn i)) := by
  unfold transferSineWeight retainedSines inputAngles
  simp only [add_sub_add_left_eq_sub]

theorem windingDistance_centered (x : ℝ) : Winding.windingDistance (Winding.centeredAngle x)=
    Winding.windingDistance x := by
  have he : Set.range (fun k : ℤ => |Winding.centeredAngle x+2*Real.pi*k|)=
      Set.range (fun k : ℤ => |x+2*Real.pi*k|) := by
    ext u
    constructor
    · rintro ⟨k,rfl⟩
      refine ⟨k-round (x/(2*Real.pi)),?_⟩
      simp only [Winding.centeredAngle,Int.cast_sub]
      congr 1; ring
    · rintro ⟨k,rfl⟩
      refine ⟨k+round (x/(2*Real.pi)),?_⟩
      simp only [Winding.centeredAngle,Int.cast_add]
      congr 1; ring
  exact (he ▸ Winding.windingDistance_isLeast (Winding.centeredAngle x)).unique (Winding.windingDistance_isLeast x)

/-- Quantification is over the common open complex neighborhood and over
individual logarithms. No term estimate or boundary extension is input. -/
structure SourceData (m : ℕ) (a b h : ℝ) where
  q₀ : ℝ
  total : ℝ
  factors : (r : ℕ) → Factors (m+r)
  neighborhood : Set ℂ
  neighborhood_open : IsOpen neighborhood
  contains_rectangle : closedRectangle a b h ⊆ neighborhood
  c : ℝ
  C : ℝ
  κ : ℝ
  M : ℝ
  c_pos : 0<c
  C_pos : 0<C
  κ_pos : 0<κ
  M_nonneg : 0≤M
  amplitude_analytic : ∀ r,∀ x∈fundamentalCube (m+r),∀ z∈neighborhood,
    AnalyticAt ℂ (fun u => (factors r).amplitude u (inputAngles (m+r) q₀ (sourceTheta (m+r+1) total q₀) x)) z
  gamma_analytic : ∀ r i,∀ x∈fundamentalCube (m+r),∀ z∈neighborhood,
    AnalyticAt ℂ (fun u => (factors r).gamma i u (inputAngles (m+r) q₀ (sourceTheta (m+r+1) total q₀) x i)) z
  amplitude_measurable : ∀ r z,z∈neighborhood → AEStronglyMeasurable
    (fun x => (factors r).amplitude z (inputAngles (m+r) q₀ (sourceTheta (m+r+1) total q₀) x)) (transferMeasure (m+r))
  gamma_measurable : ∀ r i z,z∈neighborhood → AEStronglyMeasurable
    (fun x => (factors r).gamma i z (inputAngles (m+r) q₀ (sourceTheta (m+r+1) total q₀) x i)) (transferMeasure (m+r))
  amplitude_bound : ∀ r,∀ x∈fundamentalCube (m+r),∀ z∈neighborhood,
    ‖(factors r).amplitude z (inputAngles (m+r) q₀ (sourceTheta (m+r+1) total q₀) x)‖≤
      C^(m+r+1)*Real.exp (-κ*((m+r+1:ℕ):ℝ)^2)
  gamma_derivative : ∀ r i,∀ x∈fundamentalCube (m+r),∀ z∈neighborhood,
    ‖deriv (fun u => (factors r).gamma i u (inputAngles (m+r) q₀ (sourceTheta (m+r+1) total q₀) x i)) z‖≤M
  open_attenuation : ∀ r i,∀ x∈fundamentalCube (m+r),∀ z∈openRectangle a b h,
    c*(z.im+(transferConstrainedAngles (m+r) (sourceTheta (m+r+1) total q₀) x i)^2)≤
      ((factors r).gamma i z (inputAngles (m+r) q₀ (sourceTheta (m+r+1) total q₀) x i)).re

namespace SourceData
variable {m : ℕ} {a b h : ℝ} (F : SourceData m a b h)

/-- Common radius at every closed-collar center and for all N and all angles. -/
theorem common_radius : ∃ ρ>(0:ℝ), ∀ z∈closedRectangle a b h, closedBall z ρ ⊆ F.neighborhood := by
  obtain ⟨ρ,hρ,hsub⟩ := (compact_closedRectangle a b h).exists_cthickening_subset_open
    F.neighborhood_open F.contains_rectangle
  exact ⟨ρ,hρ,fun _ hz => (closedBall_subset_cthickening hz ρ).trans hsub⟩

theorem boundary_attenuation (hab : a<b) (hh : 0<h) (r : ℕ) (i : Fin (m+r+1))
    {x : Fin (m+r) → ℝ} (hx : x∈fundamentalCube (m+r)) {z : ℂ} (hz : z∈closedRectangle a b h) :
    F.c*(z.im+(transferConstrainedAngles (m+r) (sourceTheta (m+r+1) F.total F.q₀) x i)^2)≤
      ((F.factors r).gamma i z (inputAngles (m+r) F.q₀ (sourceTheta (m+r+1) F.total F.q₀) x i)).re := by
  let θ := sourceTheta (m+r+1) F.total F.q₀
  let G := fun u : ℂ => (F.factors r).gamma i u (inputAngles (m+r) F.q₀ θ x i)
  have hz' : z∈closure (openRectangle a b h) := (closure_openRectangle hab hh).symm ▸ hz
  have : (𝓝[openRectangle a b h] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz'
  have hA : ContinuousAt G z := (F.gamma_analytic r i x hx z (F.contains_rectangle hz)).continuousAt
  have hL : Continuous (fun u : ℂ => F.c*(u.im+(transferConstrainedAngles (m+r) θ x i)^2)) :=
    continuous_const.mul (Complex.continuous_im.add continuous_const)
  exact le_of_tendsto_of_tendsto hL.continuousAt.continuousWithinAt
    ((Complex.continuous_re.continuousAt.comp hA).continuousWithinAt) <|
      (eventually_mem_nhdsWithin.mono (fun u hu => F.open_attenuation r i x hx u hu))

def collar (hm : 1≤m) (hab : a<b) (hh : 0<h) : TransferCollarInput m (closedRectangle a b h) where
  positiveBlock := hm
  rho := F.common_radius.choose
  c := F.c
  C := F.C
  kappa := F.κ
  M := F.M
  rho_pos := F.common_radius.choose_spec.1
  c_pos := F.c_pos
  C_pos := F.C_pos
  kappa_pos := F.κ_pos
  M_nonneg := F.M_nonneg
  im_nonneg := fun _ hz => hz.2.1
  q₀ := F.q₀
  total := F.total
  factors := F.factors
  inputs := by
    intro r z hz
    have hs := F.common_radius.choose_spec.2 z hz
    exact {
      amplitude_analytic := fun x hx u hu => F.amplitude_analytic r x hx u (hs hu)
      gamma_analytic := fun i x hx u hu => F.gamma_analytic r i x hx u (hs hu)
      amplitude_measurable := fun u hu => F.amplitude_measurable r u (hs hu)
      gamma_measurable := fun i u hu => F.gamma_measurable r i u (hs hu)
      amplitude_bound := fun x hx u hu => F.amplitude_bound r x hx u (hs hu)
      first_derivative := fun i x hx u hu => F.gamma_derivative r i x hx u (hs hu)
      attenuation := fun i x hx => F.boundary_attenuation hab hh r i hx hz }

end SourceData
end
end LinIsing.UISDC.Transfer
