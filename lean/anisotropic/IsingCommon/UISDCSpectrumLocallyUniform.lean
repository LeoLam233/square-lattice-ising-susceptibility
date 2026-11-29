import IsingCommon.UISDCSpectrumGridIndices
import IsingCommon.UISDCSpectrumSet
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.CompactConvergence

/-! UISDC 801–808. The entire equation at a convergent sequence of actual
cosine pairs converges locally uniformly in its complex argument. -/
noncomputable section
namespace LinIsing.UISDC.SliceSpectrum
open Filter Set
open scoped Topology

theorem equation_locally_uniform {ι : Type*} {l : Filter ι} (r : ℝ)
    {uv : ι → ℝ × ℝ} {ab : ℝ × ℝ} (huv : Tendsto uv l (𝓝 ab)) :
    TendstoLocallyUniformly (fun i => equation r (uv i)) (equation r ab) l := by
  let F : C((ℝ × ℝ) × ℂ, ℂ) := ⟨fun x => equation r x.1 x.2, equation_continuous r⟩
  exact ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp
    ((F.curry.continuous.tendsto ab).comp huv)

theorem grid_equations_approximate (r : ℝ) {d : ℕ} (hd : 0 < d) {ab : ℝ × ℝ}
    (hab : ab ∈ cosineSquare) :
    ∃ uv : ℕ → ℝ × ℝ, (∀ n, uv n ∈ gridParameters d) ∧ Tendsto uv atTop (𝓝 ab) ∧
      TendstoLocallyUniformly (fun n => equation r (uv n)) (equation r ab) atTop ∧
      ∀ K : Set ℂ, IsCompact K →
        TendstoUniformlyOn (fun n => equation r (uv n)) (equation r ab) atTop K := by
  obtain ⟨uv,hgrid,huv⟩ := mem_closure_iff_seq_limit.mp (literal_grid_dense hd hab)
  have h := equation_locally_uniform r huv
  exact ⟨uv,hgrid,huv,h,fun K hK =>
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp h.tendstoLocallyUniformlyOn⟩

end LinIsing.UISDC.SliceSpectrum
