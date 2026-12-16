import IsingCommon.RealScalarSeed
import IsingCommon.ManuscriptIsotropicResponse

namespace LinIsing.UISDC.RealSpin
noncomputable section
open RealPlane IsotropicResponse EqualRatio BoundaryJets.Physical Filter External MeasureTheory
open scoped BigOperators Topology

theorem diagonal_phase {q : Phase} {s : ℝ} (h : s ∈ ISO.realInterval (shortPhase q)) :
    realPhase q (ISO.reducedCoupling s) (ISO.reducedCoupling s) := by
  have hp := (diagonal_interval h).1
  have hx : 0 < ISO.reducedCoupling s := half_pos (Real.arsinh_pos_iff.mpr hp)
  have he := (diagonal_spectral_data h).2.1
  unfold realPhase
  refine ⟨hx,hx,?_⟩
  unfold realP at he
  rw [he]
  cases q with
  | high =>
    have hr : s ∈ Set.Ioo (0:ℝ) 1 := h
    exact ⟨sq_pos_of_pos hr.1,by nlinarith [hr.1,hr.2]⟩
  | low =>
    have hr : (1:ℝ) < s := h
    nlinarith

theorem iso_ff (F : ScalarExpansion) : PeriodicExpansion :=
  fun q _ h => F q _ _ (diagonal_phase h)

theorem iso_boundary (F : ScalarExpansion) : IsotropicBoundaryValues := by
  intro p s hs
  let q : Phase := match p with | .high => .high | .low => .low
  have hq : shortPhase q = p := by cases p <;> rfl
  have h' : s ∈ ISO.realInterval (shortPhase q) := by rwa [hq]
  have h := diagonal_phase h'
  have hmag := (diagonal_spectral_data h').2.2.2.2
  rw [hq] at hmag
  refine ⟨fun v => ?_,?_⟩
  · rw [Edges.all_pairs h (scalar_ff F q)]
    exact (Plus.plus_pair_limit h.1.le h.2.1.le v).congr'
      (Eventually.of_forall (fun n => (diagonal_finite_pair s v n).symm))
  · rw [← hmag]
    exact (physical_seed F q _ _ h).1

theorem short_of_scalar (F : ScalarExpansion) :
    (∀ p s, s ∈ ISO.realInterval p → Summable (ISO.realConnected p s) ∧
      (ISO.realSusceptibility p s : ℂ) = ISO.reduced p s) ∧
    (∀ J : ℝ, 0<J → ∀ p s, s ∈ ISO.realInterval p →
      (ISO.realFieldResponse p J s : ℂ) = ISO.highBeta J s * ISO.reduced p s) ∧
    ISO.MainContract :=
  IsotropicResponse.manuscript_from_sources (iso_ff F) (iso_boundary F) Four.simple_graph_ghs


end
end LinIsing.UISDC.RealSpin
