import IsingCommon.ISOChartIntegral
import IsingCommon.ISOMesh

/-! The chart set is genuinely finite and includes every double-grid
collision of an arbitrary admitted energy at its least particle order.
The integral in each chart uses the same ray and the same phase rotation. -/
namespace LinIsing.ISO

noncomputable section
open Filter Set
open scoped Topology BigOperators

theorem finite_collision_angles (σ : Sign) (x : ℝ) {n : ℕ} (hn : 0 < n) :
    {q : ℝ | isCollision σ x n q}.Finite := by
  let E (q : ℝ) := Complex.exp ((q : ℂ)*Complex.I)
  have hfin : (E '' {q : ℝ | isCollision σ x n q}).Finite := by
    apply (Polynomial.nthRootsFinset n (signValue σ)).finite_toSet.subset
    rintro _ ⟨q,hq,rfl⟩
    exact (Polynomial.mem_nthRootsFinset hn _).mpr hq.2.1
  apply hfin.of_finite_image
  intro a ha b hb hab
  have hangle (q : ℝ) (hq : isCollision σ x n q) : -(Real.pi) < q ∧ q ≤ Real.pi := by
    have hlt := hq.1.trans_le (Real.arccos_le_pi (x-1))
    exact ⟨(abs_lt.mp hlt).1,(abs_lt.mp hlt).2.le⟩
  have ha' := hangle a ha
  have hb' := hangle b hb
  have eq := Complex.exp_inj_of_neg_pi_lt_of_le_pi (x := (a : ℂ)*Complex.I) (y := (b : ℂ)*Complex.I)
    (by simpa using ha'.1) (by simpa using ha'.2) (by simpa using hb'.1) (by simpa using hb'.2) hab
  exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero eq)

theorem nonempty_finite_sum_diverges {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℝ}
    (hs : s.Nonempty) (h : ∀ i ∈ s, Tendsto (f i) (𝓝[>] 0) atTop) :
    Tendsto (fun t => ∑ i ∈ s, f i t) (𝓝[>] 0) atTop := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert i s hi ih =>
    have hh := h i (Finset.mem_insert_self _ _)
    by_cases hn : s.Nonempty
    · have hs' := ih hn (fun j hj => h j (Finset.mem_insert_of_mem hj))
      simpa only [Finset.sum_insert hi] using hh.atTop_add_atTop hs'
    · have he := Finset.not_nonempty_iff_eq_empty.mp hn
      simpa [he] using hh

/-- All collision charts, including the non-diagonal ones, contribute
positively divergent annular integrals on the same energy ray. Radii may
be made separately and arbitrarily smaller (as required by disjoint cutoffs). -/
theorem all_collision_annuli {m : ℕ} (hm : 0 < m) {σ : Sign} {x : ℝ} {L : ℂ}
    (hL : L ≠ 0) (h₀ : 0 < x) (h₂ : x < 2) (hex : ∃ q, isCollision σ x (m+1) q) :
    ∃ S : Finset ℝ, (∀ q, q ∈ S ↔ isCollision σ x (m+1) q) ∧ S.Nonempty ∧
    ∃ δ₀ : ℝ → ℝ, (∀ q ∈ S, 0 < δ₀ q) ∧ ∀ δ : ℝ → ℝ, (∀ q ∈ S, 0 < δ q ∧ δ q ≤ δ₀ q) →
      Tendsto (fun t => ∑ q ∈ S, physicalTopAnnulus m σ x q L (criticalOrder (m+1)) (δ q) t) (𝓝[>] 0) atTop := by
  classical
  let S := (finite_collision_angles σ x (Nat.succ_pos m)).toFinset
  have hS (q) : q ∈ S ↔ isCollision σ x (m+1) q := Set.Finite.mem_toFinset _
  obtain ⟨q,hq⟩ := hex
  have hne : S.Nonempty := ⟨q,(hS q).mpr hq⟩
  have hrad (q : ℝ) : ∃ a : ℝ, 0 < a ∧ (q ∈ S → ∀ δ : ℝ, 0 < δ → δ ≤ a →
      Tendsto (physicalTopAnnulus m σ x q L (criticalOrder (m+1)) δ) (𝓝[>] 0) atTop) := by
    by_cases hc : q ∈ S
    · obtain ⟨a,ha,hr⟩ := physical_top_annulus_diverges hm hL h₀ h₂ ((hS q).mp hc)
      exact ⟨a,ha,fun _ => hr⟩
    · exact ⟨1,zero_lt_one,fun h => (hc h).elim⟩
  choose a ha hp using hrad
  refine ⟨S,hS,hne,a,fun q _ => ha q,?_⟩
  intro δ hδ
  exact nonempty_finite_sum_diverges hne (fun q hq => hp q hq _ (hδ q hq).1 (hδ q hq).2)

/-- Assemble the general minimum and every chart for an arbitrary physical
signed mesh energy. The common tilt is exactly the paper's 1+iε; the positive
radial parameter t is shared by all summands. -/
theorem least_resonance_all_annuli {p : Phase} {σ : Sign} {x ε : ℝ}
    (hx : admittedGridEnergy p σ x) (he : 0 < ε) :
    ∃ (m : ℕ) (S : Finset ℝ) (δ : ℝ → ℝ), leastResonantOrder p σ x (m+1) ∧
      (∀ q, q ∈ S ↔ isCollision σ x (m+1) q) ∧ S.Nonempty ∧ (∀ q ∈ S, 0 < δ q) ∧
      Tendsto (fun t => ∑ q ∈ S, physicalTopAnnulus m σ x q (1+(ε : ℂ)*Complex.I)
        (criticalOrder (m+1)) (δ q) t) (𝓝[>] 0) atTop := by
  obtain ⟨n,hn⟩ := admitted_grid_has_least_order hx
  have htwo := least_order_at_least_two hx hn
  obtain ⟨h₀, h₂⟩ := admitted_energy_interval hx
  have hL : 1+(ε : ℂ)*Complex.I ≠ 0 := by
    intro hz
    have hi := congrArg Complex.im hz
    simp at hi
    linarith
  cases n with
  | zero => omega
  | succ m =>
    obtain ⟨S,hS,hne,δ,hδ,hsum⟩ := all_collision_annuli (m := m) (by omega) hL h₀ h₂ hn.1.2
    exact ⟨m,S,δ,hn,hS,hne,hδ,hsum δ (fun q hq => ⟨hδ q hq,le_rfl⟩)⟩

end
end LinIsing.ISO
