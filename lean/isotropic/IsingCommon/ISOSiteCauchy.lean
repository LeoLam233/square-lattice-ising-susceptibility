import IsingCommon.ISOSiteDiskBound
import Mathlib.Analysis.Complex.Liouville

/-! Cauchy's formula applied to the physical site disk. Its loss is exactly
j! H^{-j}(1+A)^j, including at the boundary via the upper-site jet. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric
open scoped Topology

theorem site_cauchy_envelope {D H : ℝ} (hD : 0<D) (hH : 0<H) {n : ℕ} (hn : 1≤n) (j A : ℕ) :
    (j.factorial:ℝ)*(D^n*(n:ℝ)^(3*(n:ℝ)/4)/(n.factorial:ℝ)*(1+(A:ℝ))^(-(n:ℝ)/2))/(H/(1+(A:ℝ)))^j
    ≤(D*max 1 ((j.factorial:ℝ)/H^j))^n*(n:ℝ)^(3*(n:ℝ)/4)/(n.factorial:ℝ)*(1+(A:ℝ))^((j:ℝ)-(n:ℝ)/2) := by
  let K := max 1 ((j.factorial:ℝ)/H^j)
  let Q := D^n*(n:ℝ)^(3*(n:ℝ)/4)/(n.factorial:ℝ)*(1+(A:ℝ))^((j:ℝ)-(n:ℝ)/2)
  have hA : 0<1+(A:ℝ) := by positivity
  have hj : (1+(A:ℝ))^((j:ℝ)-(n:ℝ)/2)=(1+(A:ℝ))^j*(1+(A:ℝ))^(-(n:ℝ)/2) := by
    rw [show (j:ℝ)-(n:ℝ)/2=(j:ℝ)+(-(n:ℝ)/2) by ring,Real.rpow_add hA,Real.rpow_natCast]
  have hQ : 0≤Q := by dsimp [Q]; positivity
  have hK : (j.factorial:ℝ)/H^j≤K^n := (le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) (by omega))
  calc
    _ = ((j.factorial:ℝ)/H^j)*Q := by dsimp [Q]; rw [hj,div_pow]; field_simp [hH.ne',hA.ne']
    _ ≤ K^n*Q := mul_le_mul_of_nonneg_right hK hQ
    _ = _ := by dsimp [K,Q]; rw [mul_pow]; ring

theorem physical_site_derivative_bound {a b : ℝ} (ha : 0<a) (hb : b<2) :
    ∃ H>0, ∀ j : ℕ, ∃ C>0, ∀ x∈Icc a b, ∀ y∈Icc 0 H, ∀ n A B : ℕ, 1≤n → B≤A →
      ∃ w : ℂ, siteJetValue n A B j x y w ∧
        ‖w‖≤C^n*(n:ℝ)^(3*(n:ℝ)/4)/(n.factorial:ℝ)*(1+(A:ℝ))^((j:ℝ)-(n:ℝ)/2) := by
  obtain ⟨v,_,H,hH,D,hD,h⟩ := physical_site_disk_bound ha hb
  refine ⟨H,hH,?_⟩
  intro j
  refine ⟨D*max 1 ((j.factorial:ℝ)/H^j),mul_pos hD (zero_lt_one.trans_le (le_max_left _ _)),?_⟩
  intro x hx y hy n A B hn hBA
  obtain ⟨c,_,hC⟩ := h x hx A B hBA
  obtain ⟨hAn,hTrace,hBound⟩ := hC n
  let f := siteGraphCoefficient n A B x c v
  let e := energyHeight x y
  let R := H/(1+(A:ℝ))
  have hR : 0<R := by dsimp [R]; positivity
  have hRH : R≤H := div_le_self hH.le (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hd : dist e (x:ℂ)=y := by change dist (energyHeight x y) (x:ℂ)=y; rw [←energyHeight_zero x,dist_energyHeight,sub_zero,abs_of_nonneg hy.1]
  have hinside : closedBall e R ⊆ ball (x:ℂ) (3*H) := by
    intro z hz
    have hze : dist z e≤R := hz
    have ht := dist_triangle z e (x:ℂ)
    change dist z (x:ℂ)<3*H
    rw [hd] at ht; linarith [hy.2]
  have hS (z : ℂ) (hz : z∈sphere e R) := hBound y hy (z-e) ((mem_sphere_iff_norm.mp hz).le)
  refine ⟨iteratedDeriv j f e,hTrace j y hy,?_⟩
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hR
    (hAn.differentiableOn.diffContOnCl_ball hinside)
    (fun z hz => by simpa only [show energyHeight x y+(z-e)=z by dsimp [e]; abel] using hS z hz)
  exact hc.trans (site_cauchy_envelope hD hH hn j A)

end
end LinIsing.ISO
