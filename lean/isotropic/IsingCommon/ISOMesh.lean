import IsingCommon.ISOSeparant
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite

/-! Full signed angular meshes, finiteness of the *two-angle* energies at every
bounded range of orders, and dense first resonances of unbounded critical order.
Source 388–394 and 498–508. -/
namespace LinIsing.ISO

noncomputable section
open Filter Set
open scoped Topology

theorem particleNumber_is_physical (p : Phase) (m : ℕ) : physicalOrder p (particleNumber p m) := by
  cases p <;> simp [physicalOrder, particleNumber]

theorem onGrid_of_integer_angle (σ : Sign) (N : ℕ) (k : ℤ) (α : ℝ)
    (ha : (N : ℝ) * α = (k : ℝ) * (2*Real.pi) + signAngle σ) : onGrid σ N α := by
  rw [onGrid_exp_iff]
  have hco : (N : ℂ) * (α : ℂ) = (k : ℂ) * (2*(Real.pi : ℂ)) + (signAngle σ : ℂ) := by
    exact_mod_cast ha
  rw [← mul_assoc, hco, add_mul, mul_assoc, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  cases σ <;> simp [signAngle, signValue, Complex.exp_pi_mul_I]

theorem every_angle_interval_hits (p : Phase) (σ : Sign) {a b : ℝ} (hab : a < b) :
    ∃ (N : ℕ) (α : ℝ), physicalOrder p N ∧ a < α ∧ α < b ∧ onGrid σ N α := by
  have hπ : 0 < 2*Real.pi := by positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (2*Real.pi / (b-a))
  let N := particleNumber p m
  have hN := particleNumber_is_physical p m
  have hNm : m ≤ N := by cases p <;> dsimp [N, particleNumber] <;> omega
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN.1
  have hmesh : 2*Real.pi < (N : ℝ)*(b-a) :=
    (div_lt_iff₀ (sub_pos.mpr hab)).mp (hm.trans_le (by exact_mod_cast hNm))
  let l := ((N : ℝ)*a - signAngle σ)/(2*Real.pi)
  let k := ⌊l⌋ + 1
  have hk : l < (k : ℝ) := by simp [k]
  have hk' : (k : ℝ) ≤ l + 1 := by dsimp [k]; push_cast; linarith [Int.floor_le l]
  have hleft := (div_lt_iff₀ hπ).mp hk
  have hright : (k : ℝ) * (2*Real.pi) ≤ (N : ℝ)*a - signAngle σ + 2*Real.pi := calc
    _ ≤ (l+1)*(2*Real.pi) := mul_le_mul_of_nonneg_right hk' hπ.le
    _ = _ := by unfold l; field_simp
  let α := ((k : ℝ)*(2*Real.pi) + signAngle σ) / N
  have hval : (N : ℝ) * α = (k : ℝ)*(2*Real.pi) + signAngle σ := by
    unfold α
    field_simp
  refine ⟨N, α, hN, ?_, ?_, onGrid_of_integer_angle σ N k α hval⟩
  · unfold α
    apply (lt_div_iff₀ hNpos).mpr
    linarith
  · unfold α
    apply (div_lt_iff₀ hNpos).mpr
    nlinarith

theorem every_energy_interval_hits (p : Phase) (σ : Sign) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (hb : b < 2) :
    ∃ x ∈ Ioo a b, ∃ (N : ℕ) (α : ℝ), physicalOrder p N ∧
      0 < α ∧ α < Real.pi/2 ∧ onGrid σ N α ∧ x = 2*Real.cos α := by
  have hleft := Real.arccos_lt_arccos (x := a/2) (y := b/2) (by linarith) (by linarith) (by linarith)
  obtain ⟨N, α, hN, hα₀, hα₁, hg⟩ := every_angle_interval_hits p σ hleft
  have hlo := (Real.arccos_pos (x := b/2)).mpr (by linarith)
  have hhi : Real.arccos (a/2) < Real.pi/2 := by
    rw [← Real.arccos_zero]
    exact Real.arccos_lt_arccos (by norm_num) (by linarith) (by linarith)
  have hαpos := hlo.trans hα₀
  have hαpi := hα₁.trans hhi
  have hl := Real.cos_lt_cos_of_nonneg_of_le_pi hαpos.le (Real.arccos_le_pi _) hα₁
  have hr := Real.cos_lt_cos_of_nonneg_of_le_pi hlo.le (by linarith [Real.pi_pos]) hα₀
  rw [Real.cos_arccos (by linarith) (by linarith)] at hl hr
  exact ⟨2*Real.cos α, ⟨by linarith, by linarith⟩, N, α, hN, hαpos, hαpi, hg, rfl⟩

def finiteOrderEnergies (σ : Sign) (N : ℕ) : Finset ℝ :=
  let u := Polynomial.nthRootsFinset N (signValue σ)
  (u ×ˢ u).image fun w => w.1.re + w.2.re

theorem collision_mem_finite_energies {σ : Sign} {N : ℕ} {x q : ℝ}
    (hN : 0 < N) (h₀ : 0 < x) (h₂ : x < 2) (hc : isCollision σ x N q) :
    x ∈ finiteOrderEnergies σ N := by
  obtain ⟨_, _, he⟩ := interior_phase h₀ h₂ hc.1
  unfold finiteOrderEnergies
  apply Finset.mem_image.mpr
  refine ⟨(Complex.exp ((q : ℂ)*Complex.I), Complex.exp ((boundaryPhase x q : ℂ)*Complex.I)),
    Finset.mem_product.mpr ⟨(Polynomial.mem_nthRootsFinset hN _).mpr hc.2.1,
      (Polynomial.mem_nthRootsFinset hN _).mpr hc.2.2⟩, ?_⟩
  simp only [Complex.exp_ofReal_mul_I_re]
  linarith

def exceptionalEnergies (σ : Sign) (M : ℕ) : Finset ℝ :=
  insert 1 ((Finset.range (M+1)).biUnion (finiteOrderEnergies σ))

theorem grid_hits_avoiding_finite (p : Phase) (σ : Sign) (hσ : admittedSign p σ)
    (F : Finset ℝ) {a b : ℝ} (h₀ : 0 < a) (hab : a < b) (h₂ : b < 2) :
    ∃ x ∈ Ioo a b, x ∉ F ∧ admittedGridEnergy p σ x := by
  classical
  let G := insert 1 F
  let S := Ioo a b \ (G : Set ℝ)
  obtain ⟨c, hc⟩ : S.Nonempty := ((Set.Ioo_infinite hab).sdiff G.finite_toSet).nonempty
  have hS : IsOpen S := isOpen_Ioo.sdiff G.finite_toSet.isClosed
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS c hc
  let l := max ((a+c)/2) (c-ε/2)
  let u := min ((b+c)/2) (c+ε/2)
  have hc' : a < c ∧ c < b := hc.1
  have hlc : l < c := max_lt (by linarith [hc'.1]) (by linarith)
  have hcu : c < u := lt_min (by linarith [hc'.2]) (by linarith)
  have hal : a < l := (show a < (a+c)/2 by linarith [hc'.1]).trans_le (le_max_left _ _)
  have hub : u < b := (min_le_left _ _).trans_lt (by linarith [hc'.2])
  obtain ⟨x, hx, N, α, hN, hα₀, hα₁, hg, hval⟩ := every_energy_interval_hits p σ (h₀.trans hal)
    (hlc.trans hcu) (hub.trans h₂)
  have hxball : x ∈ Metric.ball c ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hxl := (le_max_right ((a+c)/2) (c-ε/2)).trans_lt hx.1
    have hxu := hx.2.trans_le (min_le_right ((b+c)/2) (c+ε/2))
    constructor <;> linarith
  have hG : x ∉ G := (hball hxball).2
  have hnot : x ≠ 1 ∧ x ∉ F := by simpa [G] using hG
  exact ⟨x, ⟨hal.trans hx.1, hx.2.trans hub⟩, hnot.2,
    hσ, hnot.1, N, α, hN, hα₀, hα₁, hg, hval⟩

theorem dense_arbitrarily_high_first_order (p : Phase) (r : ℕ) {a b : ℝ}
    (ha : 0 < a) (hb : b < 2) : denseHighOrderEnergies p r a b := by
  intro l u hL hlu hU
  let M := 2*r+4
  obtain ⟨x, hx, hfin, hxgrid⟩ := grid_hits_avoiding_finite p .plus (Or.inr rfl)
    (exceptionalEnergies .plus M) (ha.trans_le hL) hlu (hU.trans_lt hb)
  obtain ⟨n, hn⟩ := admitted_grid_has_least_order hxgrid
  obtain ⟨hx₀, hx₂⟩ := admitted_energy_interval hxgrid
  obtain ⟨q, hq⟩ := hn.1.2
  have hbig : M < n := by
    by_contra! h
    apply hfin
    apply Finset.mem_insert_of_mem
    exact Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr (by omega),
      collision_mem_finite_energies hn.1.1.1 hx₀ hx₂ hq⟩
  exact ⟨x, hx, hxgrid, n, hn, criticalOrder_exceeds hbig.le⟩

end
end LinIsing.ISO
