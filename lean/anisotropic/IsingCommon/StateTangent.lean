import IsingCommon.StateLipschitz
import IsingCommon.RealExpansion

/-! Bulk directional derivative on any signed-boundary square, down to a lower coupling. -/

namespace LinIsing.UISDC.RealSpin.Equality
noncomputable section
open RealPlane BoundaryJets.Physical Graph Two Gibbs Filter External MeasureTheory Edges
open scoped BigOperators Topology
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {q : Phase} {x y u v δ : ℝ} {d : Λ}

def width (n : ℕ) := ((squareBox n).card:ℝ)
def gain (x y u v : ℝ) := 2*(x+y+(u+v))

theorem energy_err (hx : 0≤x) (hy : 0≤y)
    (n : ℕ) (b : Exterior) (σ : squareBox (n+1)→Bool) :
    |energy (squareBox (n+1)) b x y σ-(x*bulk n east σ+y*bulk n north σ)| ≤
    (x+y)*band n := by
  have h₁ := strip_bound (d:=east) (.inl rfl) n b σ
  have h₂ := strip_bound (d:=north) (.inr rfl) n b σ
  rw [energy,show ∀ a b c d:ℝ,x*a+y*b-(x*c+y*d)=x*(a-c)+y*(b-d) by intros;ring,add_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hx,abs_of_nonneg hy]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ hx) (mul_le_mul_of_nonneg_left h₂ hy)

theorem bulk_lower (hu : 0≤u) (hv : 0≤v) (hd : direction d) (n : ℕ) :
    width n * Plus.pair u v d ≤ avg (energy (squareBox (n+1)) top u v) (bulk n d) := by
  unfold bulk
  rw [energy_top,avg_sum]
  have h (i : Λ) (hi : i∈squareBox n) : Plus.pair u v d ≤
      avg (fixed (squareBox (n+1)) u v) (link (squareBox (n+1)) top i d) := by
    have g := pair_le_atPlus hu hv (squareBox (n+1))
      (inside_collar _ (box_mono (Nat.le_succ _) hi)) (inside_collar _ (interior hi hd))
    rw [add_sub_cancel_left,atPlus_eq] at g
    unfold link
    simpa only [site_top] using g
  simpa only [width,Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum h

def weaker (d : Λ) (x y δ : ℝ) := increased d x y (-δ)

theorem pressure_box (hx : 0≤x) (hy : 0≤y) (hu : 0≤u) (hv : 0≤v)
    (hp : 0<δ) (hd : direction d) (hr : (u,v)=weaker d x y δ) (n : ℕ) (b : Exterior) :
    δ * (width n * Plus.pair u v d) ≤
      δ * avg (energy (squareBox (n+1)) b x y) (bulk n d) + gain x y u v*band n := by
  refine (mul_le_mul_of_nonneg_left (bulk_lower hu hv hd n) hp.le).trans ?_
  rw [gain,mul_assoc 2]
  apply tangent_comparison
  intro σ
  have ha : x*bulk n east σ+y*bulk n north σ - δ*bulk n d σ =
      u*bulk n east σ+v*bulk n north σ := by
    have hn : north≠east := by simp [north,east]
    rcases hd with rfl|rfl <;> simp only [weaker,increased,hn,ite_true,ite_false,Prod.mk.injEq] at hr
      <;> rw [hr.1,hr.2] <;> ring
  have h₁ := abs_le.mp (energy_err hx hy n b σ)
  have h₂ := abs_le.mp (energy_err hu hv n top σ)
  rw [add_mul,abs_le]
  constructor <;> linarith only [ha,h₁.1,h₁.2,h₂.1,h₂.2]

theorem width_pos (n : ℕ) : 0<width n := by
  rw [width,box_cardinality]
  positivity

theorem width_fin : Tendsto (fun n=>band n / width n) atTop (𝓝 0) := by
  have t : Tendsto (fun n : ℕ=>2*(n:ℝ)+1) atTop atTop := by
    apply tendsto_atTop_mono (f:=fun n : ℕ=>(n:ℝ)) _ tendsto_natCast_atTop_atTop
    intro n
    linarith [(Nat.cast_nonneg (α:=ℝ) n)]
  have ht : Tendsto (fun n : ℕ=>4/(2*(n:ℝ)+1)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop t
  have h := ((ht.const_add 1).pow 2).sub_const 1
  rw [add_zero,one_pow,sub_self] at h
  apply h.congr'
  filter_upwards with n
  rw [band,width,box_cardinality,box_cardinality]
  push_cast
  field_simp
  ring

theorem pressure_limit {w : ℝ} (h : realPhase q x y) (hd : direction d)
    (hh : ∀ δ,0<δ → ∀ u v, (u,v)=weaker d x y δ → realPhase q u v →
      ∀ n,δ*(width n*Plus.pair u v d) ≤ δ*(width n*w)+gain x y u v*band n) :
    Plus.pair x y d ≤ w := by
  have ht : Tendsto (weaker d x y) (𝓝[>] (0:ℝ)) (𝓝 (x,y)) := by
    have he : weaker d x y 0 = (x,y) := by simp [weaker,increased]
    have hc : Continuous (weaker d x y) := by
      unfold weaker increased
      by_cases hd' : d = east <;> simp only [hd', ite_true, ite_false] <;> fun_prop
    exact he ▸ (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [←edge_eq h (real_plane_expansion q) hd]
  apply le_of_tendsto ((Plane.scalar_continuity h (real_plane_expansion q) d).tendsto.comp ht)
  filter_upwards [self_mem_nhdsWithin, ht.eventually ((Plane.real_open q).mem_nhds h)]
    with δ hδ hh'
  let u:=(weaker d x y δ).1
  let v:=(weaker d x y δ).2
  change realPhase q u v at hh'
  change planePair u v d ≤ w
  rw [edge_eq hh' (real_plane_expansion q) hd]
  apply le_of_mul_le_mul_left _ (show 0<δ from hδ)
  have ht' := (width_fin.const_mul (gain x y u v)).const_add (δ*w)
  rw [mul_zero,add_zero] at ht'
  apply ge_of_tendsto ht'
  filter_upwards with n
  rw [←mul_div_assoc,←sub_le_iff_le_add',le_div_iff₀ (width_pos n)]
  linarith only [hh δ hδ u v rfl hh' n]

end
end LinIsing.UISDC.RealSpin.Equality

