import Mathlib.Analysis.InnerProductSpace.MeanErgodic

/-! Centered integer translation averages on a Hilbert space. The fixed
projection and the coboundary argument use the standard von Neumann
theorem; the moving negative endpoint is carried by a genuine isometry. -/
noncomputable section
namespace LinIsing.UISDC.Gibbs
open Filter Function Finset
open scoped Topology BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A representation of the integer translations by linear isometries. -/
structure IntegerShift (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  translate : ℤ → E →ₗᵢ[ℝ] E
  zero_apply : ∀ x,translate 0 x=x
  add_apply : ∀ i j x,translate (i+j) x=translate i (translate j x)

namespace IntegerShift

def forward (U : IntegerShift E) := (U.translate 1).toContinuousLinearMap

def fixed (U : IntegerShift E) := U.forward.eqLocus (1:E→L[ℝ]E)

def projection [CompleteSpace E] (U : IntegerShift E) (x : E) : E :=
  (U.forward.eqLocus (1:E→L[ℝ]E)).orthogonalProjectionOnto x

def centered (U : IntegerShift E) (L : ℕ) (x : E) : E :=
  ((2*L+1:ℕ):ℝ)⁻¹ • ∑ i∈Finset.range (2*L+1),U.translate ((i:ℤ)-L) x

theorem iterations (U : IntegerShift E) (n : ℕ) (x : E) :
    U.forward^[n] x=U.translate (n:ℤ) x := by
  induction n with
  | zero => exact (U.zero_apply x).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,Nat.cast_succ,add_comm (n:ℤ),U.add_apply]
    rfl

theorem all_translates_fixed (U : IntegerShift E) (x : E) (hx : U.forward x=x) (j : ℤ) :
    U.translate j x=x := by
  have hnat (n : ℕ) : U.translate (n:ℤ) x=x := by
    rw [←U.iterations]
    exact (show IsFixedPt U.forward x from hx).iterate n
  cases j with
  | ofNat n => exact hnat n
  | negSucc n =>
    have hz := U.add_apply (-((n+1:ℕ):ℤ)) ((n+1:ℕ):ℤ) x
    rw [neg_add_cancel,U.zero_apply,hnat] at hz
    exact hz.symm

theorem projection_fixed [CompleteSpace E] (U : IntegerShift E) (x : E) (j : ℤ) :
    U.translate j (U.projection x)=U.projection x := by
  apply U.all_translates_fixed _ _ j
  exact ((U.forward.eqLocus (1:E→L[ℝ]E)).orthogonalProjectionOnto x).property

theorem centered_as_forward (U : IntegerShift E) (L : ℕ) (x : E) :
    U.centered L x=U.translate (-(L:ℤ)) (birkhoffAverage ℝ U.forward id (2*L+1) x) := by
  unfold centered birkhoffAverage birkhoffSum
  rw [map_smul,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [id,iterations,←U.add_apply]
  exact congrArg (fun a => U.translate a x) (by ring)

theorem centered_contraction (U : IntegerShift E) (L : ℕ) (x y : E) :
    dist (U.centered L x) (U.centered L y) ≤ dist x y := by
  rw [U.centered_as_forward,U.centered_as_forward,(U.translate _).isometry.dist_eq]
  apply (dist_birkhoffAverage_birkhoffAverage_le ℝ U.forward id (2*L+1) x y).trans
  simp only [id,iterations,(U.translate _).isometry.dist_eq,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hn : 0<((2*L+1:ℕ):ℝ) := by positivity
  rw [div_le_iff₀ hn]
  exact le_of_eq (mul_comm _ _)

theorem centered_tendsto [CompleteSpace E] (U : IntegerShift E) (x : E) :
    Tendsto (fun L : ℕ => U.centered L x) atTop (𝓝 (U.projection x)) := by
  have hn : Tendsto (fun L : ℕ => 2*L+1) atTop atTop :=
    tendsto_atTop_mono (f:=fun L : ℕ => L) (fun _ => by omega) tendsto_id
  have hnorm : ‖U.forward‖≤1 := U.forward.opNorm_le_bound zero_le_one (fun v => by
    change ‖U.translate 1 v‖≤1*‖v‖
    rw [(U.translate 1).norm_map,one_mul])
  have h := (U.forward.tendsto_birkhoffAverage_orthogonalProjection hnorm x).comp hn
  rw [tendsto_iff_dist_tendsto_zero] at h ⊢
  apply h.congr
  intro L
  change dist (birkhoffAverage ℝ U.forward id (2*L+1) x) (U.projection x)=dist (U.centered L x) (U.projection x)
  rw [U.centered_as_forward]
  calc
    _ = dist (U.translate (-(L:ℤ)) (birkhoffAverage ℝ U.forward id (2*L+1) x))
        (U.translate (-(L:ℤ)) (U.projection x)) := ((U.translate _).isometry.dist_eq _ _).symm
    _ = _ := by rw [U.projection_fixed]

end IntegerShift
end LinIsing.UISDC.Gibbs
