import IsingCommon.UISDCEqualProofFejer
import IsingCommon.UISDCEqualProofSquare
import IsingCommon.ISOSiteGerm
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import IsingCommon.UISDCLocalLiftedTorus
import IsingCommon.ISOSiteGaussian

/-! UISDC 1525–1540. A half-weighted physical sector is partitioned by
triangular translates, with each interior group evaluated on one actual
complex graph. The cancellations take place before estimating its norm. -/
namespace LinIsing.UISDC.EqualRatio.Fourier
noncomputable section
open scoped BigOperators
set_option maxHeartbeats 1200000

theorem fejerHat_vanish_outside_window {L m B : ℕ} (hL : 0<L) (hLm : L≤m)
    (hB : B∉Finset.Icc (m-L) (m+L)) :
    fejerHat L ((B : ℝ)-(m : ℝ))=0 := by
  apply fejerHat_zero_of_le hL
  simp only [Finset.mem_Icc,not_and_or,not_le] at hB
  rcases hB with hleft | hright
  · have h : B+L<m := by omega
    have h' : (B : ℝ)+(L : ℝ)<(m : ℝ) := by exact_mod_cast h
    exact (show (L : ℝ)≤-((B : ℝ)-(m : ℝ)) by linarith).trans (neg_le_abs _)
  · have h' : (m : ℝ)+(L : ℝ)<(B : ℝ) := by exact_mod_cast hright
    exact (show (L : ℝ)≤(B : ℝ)-(m : ℝ) by linarith).trans (le_abs_self _)

/-- Every interior group contains the entire window and no other
nonzero terms. -/
theorem fejer_interior_group_window {A L m : ℕ} (hL : 0<L) (hLm : L≤m)
    (hmA : m+L≤A) (F : ℕ → ℂ) :
    (∑ B∈Finset.range (A+1),(fejerHat L ((B : ℝ)-(m : ℝ)) : ℂ)*F B)=
      ∑ b∈Finset.range (2*L+1),
        (fejerHat L ((b : ℝ)-(L : ℝ)) : ℂ)*F (m-L+b) := by
  have hs : Finset.Icc (m-L) (m+L)⊆Finset.range (A+1) := by
    intro B hB
    exact Finset.mem_range.mpr (by have h := (Finset.mem_Icc.mp hB).2; omega)
  have he : (∑ B∈Finset.range (A+1),(fejerHat L ((B : ℝ)-(m : ℝ)) : ℂ)*F B)=
      ∑ B∈Finset.Icc (m-L) (m+L),(fejerHat L ((B : ℝ)-(m : ℝ)) : ℂ)*F B := by
    symm
    apply Finset.sum_subset hs
    intro B _ hB
    rw [fejerHat_vanish_outside_window hL hLm hB,Complex.ofReal_zero,zero_mul]
  rw [he,← Finset.Ico_add_one_right_eq_Icc,Finset.sum_Ico_eq_sum_range]
  rw [show m+L+1-(m-L)=2*L+1 by omega]
  apply Finset.sum_congr rfl
  intro b _
  congr 2
  push_cast [Nat.cast_sub hLm]
  ring

/-- Literal Fourier factor of each interior group. The center phase
factor is preserved and will be absorbed into the true site exponential. -/
theorem fejer_interior_group_exponential {A L m : ℕ} (hL : 0<L) (hLm : L≤m)
    (hmA : m+L≤A) (z : ℂ) :
    (∑ B∈Finset.range (A+1),(fejerHat L ((B : ℝ)-(m : ℝ)) : ℂ)*
      Complex.exp ((B : ℂ)*Complex.I*z))=
      Complex.exp ((m : ℂ)*Complex.I*z)*fejerKernel L z := by
  rw [fejer_interior_group_window hL hLm hmA]
  have he (b : ℕ) : Complex.exp (((m-L+b : ℕ) : ℂ)*Complex.I*z)=
      Complex.exp ((m : ℂ)*Complex.I*z)*
        Complex.exp (((b : ℂ)-(L : ℂ))*Complex.I*z) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast [Nat.cast_sub hLm]
    ring
  simp_rw [he]
  rw [← fejer_window_exponential hL z,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- A truncated group has mass at most L whenever its center is at least
L; this includes the groups meeting the right endpoint. -/
theorem fejer_group_mass_le {A L m : ℕ} (hL : 0<L) (hLm : L≤m) :
    (∑ B∈Finset.range (A+1),fejerHat L ((B : ℝ)-(m : ℝ)))≤(L : ℝ) := by
  let A' := max A (m+L)
  have hs : Finset.range (A+1)⊆Finset.range (A'+1) :=
    Finset.range_mono (by dsimp [A']; omega)
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun B _ _ => fejerHat_nonneg L ((B : ℝ)-(m : ℝ)))
  have heC := fejer_interior_group_window (A := A') hL hLm (le_max_right A (m+L))
    (fun _ => (1 : ℂ))
  simp only [mul_one] at heC
  have he : (∑ B∈Finset.range (A'+1),fejerHat L ((B : ℝ)-(m : ℝ)))=
      ∑ b∈Finset.range (2*L+1),fejerHat L ((b : ℝ)-(L : ℝ)) := by exact_mod_cast heC
  rw [he,fejer_window_mass hL] at hsum
  exact hsum

end
end LinIsing.UISDC.EqualRatio.Fourier

namespace LinIsing.UISDC.EqualRatio.Fourier
noncomputable section
open Set Filter MeasureTheory Complex
open scoped BigOperators Topology

abbrev graphDensity {n : ℕ} (A B : ℕ) (E : ℂ) (q : Fin n → ℂ) : ℂ :=
  ISO.siteLiftDensity A B (E,q)

theorem graphDensity_nat_direction (N A B : ℕ) (E : ℂ) (q : Fin N → ℂ) :
    graphDensity A B E q = graphDensity A 0 E q *
      Complex.exp ((B : ℂ)*Complex.I*(∑ i,q i)) := by
  have hdir : (∏ i,ISO.anglePoint (q i)^B) =
      Complex.exp ((B : ℂ)*Complex.I*(∑ i,q i)) := by
    simp only [ISO.anglePoint]
    simp_rw [←Complex.exp_nat_mul]
    rw [←Complex.exp_sum]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have he : (∏ i,ISO.transferAt (E,q i)^A*ISO.anglePoint (q i)^B*
      ISO.oneBody (ISO.transferAt (E,q i))) =
      (∏ i,ISO.transferAt (E,q i)^A*ISO.oneBody (ISO.transferAt (E,q i)))*
        (∏ i,ISO.anglePoint (q i)^B) := by
    rw [←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    ring
  unfold graphDensity ISO.siteLiftDensity
  rw [he,hdir]
  simp only [pow_zero,mul_one,mul_assoc]

def sectorEndpointWeight (A B : ℕ) : ℂ := if B=0 ∨ B=A then 1/2 else 1

theorem sectorEndpointWeight_norm_le (A B : ℕ) : ‖sectorEndpointWeight A B‖≤1 := by
  unfold sectorEndpointWeight
  split_ifs <;> norm_num

theorem fejer_interior_endpoint_weight {A L m : ℕ} (hL : 0<L)
    (hLm : L≤m) (hmA : m+L≤A) (B : ℕ) :
    (fejerHat L ((B : ℝ)-(m : ℝ)) : ℂ)*sectorEndpointWeight A B=
      (fejerHat L ((B : ℝ)-(m : ℝ)) : ℂ) := by
  unfold sectorEndpointWeight
  split_ifs with h
  · rcases h with hzero | heq
    · subst B
      have hh : fejerHat L ((0 : ℝ)-(m : ℝ))=0 := by
        apply fejerHat_zero_of_le hL
        simp only [zero_sub,abs_neg,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
        exact_mod_cast hLm
      rw [Nat.cast_zero,hh,Complex.ofReal_zero,zero_mul]
    · subst B
      have hh : fejerHat L ((A : ℝ)-(m : ℝ))=0 := by
        apply fejerHat_zero_of_le hL
        have h : (m : ℝ)+(L : ℝ)≤(A : ℝ) := by exact_mod_cast hmA
        exact (show (L : ℝ)≤(A : ℝ)-(m : ℝ) by linarith).trans (le_abs_self _)
      rw [hh,Complex.ofReal_zero,zero_mul]
  · exact mul_one _

/-- Identity on every ordinary or removable complex angular tuple. The
entire complete pair product and one-body factors are unchanged. -/
theorem fejer_actual_site_density_group {A L m : ℕ} (hL : 0<L)
    (hLm : L≤m) (hmA : m+L≤A) (N : ℕ) (E : ℂ) (a : ℝ) (q : Fin N → ℂ) :
    (∑ B∈Finset.range (A+1),
      (fejerHat L ((B : ℝ)-(m : ℝ)) : ℂ)*sectorEndpointWeight A B*
        Complex.exp ((B : ℂ)*Complex.I*(a : ℂ))*graphDensity A B E q)=
      Complex.exp ((m : ℂ)*Complex.I*(a : ℂ))*graphDensity A m E q*
        fejerKernel L ((a : ℂ)+∑ i,q i) := by
  have hdir (B : ℕ) :
      Complex.exp ((B : ℂ)*Complex.I*(a : ℂ))*graphDensity A B E q=
        graphDensity A 0 E q*Complex.exp ((B : ℂ)*Complex.I*((a : ℂ)+∑ i,q i)) := by
    rw [graphDensity_nat_direction N A B]
    have he : Complex.exp ((B : ℂ)*Complex.I*((a : ℂ)+∑ i,q i))=
        Complex.exp ((B : ℂ)*Complex.I*(a : ℂ))*
          Complex.exp ((B : ℂ)*Complex.I*(∑ i,q i)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [he]
    ring
  have hsum : (∑ B∈Finset.range (A+1),
      (fejerHat L ((B : ℝ)-(m : ℝ)) : ℂ)*sectorEndpointWeight A B*
        Complex.exp ((B : ℂ)*Complex.I*(a : ℂ))*graphDensity A B E q)=
      graphDensity A 0 E q*(∑ B∈Finset.range (A+1),
        (fejerHat L ((B : ℝ)-(m : ℝ)) : ℂ)*
          Complex.exp ((B : ℂ)*Complex.I*((a : ℂ)+∑ i,q i))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro B _
    rw [fejer_interior_endpoint_weight hL hLm hmA]
    rw [mul_assoc _ (Complex.exp _) _,hdir B]
    ring
  rw [hsum,fejer_interior_group_exponential hL hLm hmA]
  rw [← mul_assoc,← hdir m]

theorem real_direction_phase_norm (m : ℕ) (a : ℝ) :
    ‖Complex.exp ((m : ℂ)*Complex.I*(a : ℂ))‖=1 := by
  simp [Complex.norm_exp]

theorem signed_momentum_power (neg : Bool) (B : ℕ) :
    Complex.exp ((B : ℂ)*Complex.I*(Angular.momentAngle neg : ℂ)) =
      Angular.kernelSign neg ^ B := by
  rw [mul_assoc,Complex.exp_nat_mul, mul_comm Complex.I]
  cases neg <;> simp [Angular.momentAngle, Angular.kernelSign, Complex.exp_pi_mul_I]

theorem signed_sector_groups (neg : Bool) (N A : ℕ) {L : ℕ} (hL : 0 < L) (E : ℂ) :
    signedSector neg N A E =
      ∑ k∈fejerDirectionGroups A L, ∑ B∈Finset.range (A+1),
        (fejerHat L ((B:ℝ)-(k:ℝ)*(L:ℝ)) : ℂ)*sectorEndpointWeight A B*
        (Angular.kernelSign neg ^ B * ISO.siteCoefficient N A B E) :=
  fejer_direction_grouping hL (sectorEndpointWeight A)
    (fun B => Angular.kernelSign neg ^ B * ISO.siteCoefficient N A B E)

theorem graph_density_integrable {N : ℕ} {x c v : ℝ} (hx : 0 < x) (hx2 : x < 2)
    (E : ℂ) (A B : ℕ)
    (hu : ∀ r∈ISO.angularCube N, ∀ i, (E,ISO.graphAngles x c v r i) ∈ ISO.transferDomain)
    (hp : ∀ r∈ISO.angularCube N, ∀ i j,
      1-ISO.transferAt (E,ISO.graphAngles x c v r i)*ISO.transferAt (E,ISO.graphAngles x c v r j) ≠ 0) :
    IntegrableOn (fun r : Fin N → ℝ =>
      ISO.graphJacobian x v r * graphDensity A B E (ISO.graphAngles x c v r)) (ISO.angularCube N) := by
  have hJ := ISO.graphAngles_continuous N c v hx hx2
  have hC : ContinuousOn (fun r : Fin N → ℝ => graphDensity A B E (ISO.graphAngles x c v r))
      (ISO.angularCube N) := fun r hr =>
    ((ISO.siteLiftDensity_analytic (n:=N) A B (p:=(E,ISO.graphAngles x c v r)) (hu r hr) (hp r hr)).continuousAt.comp
      (f:=fun r : Fin N → ℝ => (E,ISO.graphAngles x c v r))
      (continuous_const.prodMk hJ).continuousAt).continuousWithinAt
  exact (hC.integrableOn_compact (ISO.cube_compact N)).bdd_mul
    (ISO.graphJacobian_measurable N x v).aestronglyMeasurable
    (Eventually.of_forall (ISO.graphJacobian_bound x v))

theorem signed_group_graph {N A L m : ℕ} {x c v : ℝ} (hx : 0<x) (hx2 : x<2)
    (hL : 0<L) (hLm : L≤m) (hmA : m+L≤A) (E : ℂ) (neg : Bool)
    (hu : ∀ r∈ISO.angularCube N, ∀ i, (E,ISO.graphAngles x c v r i) ∈ ISO.transferDomain)
    (hp : ∀ r∈ISO.angularCube N, ∀ i j,
      1-ISO.transferAt (E,ISO.graphAngles x c v r i)*ISO.transferAt (E,ISO.graphAngles x c v r j) ≠ 0) :
    (∑ B∈Finset.range (A+1), (fejerHat L ((B:ℝ)-(m:ℝ)) : ℂ) * sectorEndpointWeight A B *
        Angular.kernelSign neg ^ B * ISO.siteGraphCoefficient N A B x c v E) =
      ((N.factorial:ℂ)*(2*(Real.pi:ℂ))^N)⁻¹ * Angular.kernelSign neg ^ m *
        ISO.graphCubature x c v (fun q : Fin N → ℂ =>
          graphDensity A m E q * fejerKernel L ((Angular.momentAngle neg:ℂ) + ∑ i,q i)) := by
  let cN := ((N.factorial:ℂ)*(2*(Real.pi:ℂ))^N)⁻¹
  let w := fun B : ℕ => (fejerHat L ((B:ℝ)-(m:ℝ)) : ℂ) *
    sectorEndpointWeight A B * Angular.kernelSign neg ^ B
  let F := fun (B : ℕ) (r : Fin N → ℝ) =>
    ISO.graphJacobian x v r * graphDensity A B E (ISO.graphAngles x c v r)
  let T := ISO.angularCube N
  have hi (B : ℕ) : Integrable (fun r => (cN*w B)*F B r) (volume.restrict T) :=
    (graph_density_integrable hx hx2 E A B hu hp).const_mul _
  have he (q : Fin N → ℂ) :
      (∑ B∈Finset.range (A+1),w B * graphDensity A B E q) =
        Angular.kernelSign neg ^ m * graphDensity A m E q *
          fejerKernel L ((Angular.momentAngle neg:ℂ)+∑ i,q i) := by
    simpa only [w,signed_momentum_power] using
      fejer_actual_site_density_group hL hLm hmA N E (Angular.momentAngle neg) q
  calc
    _ = ∑ B∈Finset.range (A+1), ∫ r in T, (cN*w B)*F B r := by
      apply Finset.sum_congr rfl
      intro B _
      rw [integral_const_mul]
      change w B*(cN*(∫ r in T,F B r))=(cN*w B)*(∫ r in T,F B r)
      ring
    _ = ∫ r in T, ∑ B∈Finset.range (A+1), (cN*w B)*F B r := (integral_finsetSum _ (fun B _ => hi B)).symm
    _ = _ := by
      unfold ISO.graphCubature
      rw [←integral_const_mul]
      apply setIntegral_congr_fun (ISO.cube_compact N).measurableSet
      intro r _
      change (∑ B∈Finset.range (A+1),(cN*w B)*(ISO.graphJacobian x v r*graphDensity A B E _))=_
      calc
        _ = (cN*ISO.graphJacobian x v r) * ∑ B∈Finset.range (A+1), w B * graphDensity A B E _ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro B _
          ring
        _ = _ := by rw [he]; dsimp only [cN]; ring

/-- All positive-height physical site terms in an interior window use one
graph, chosen before all indices, with a common disk in the energy variable. -/
theorem physical_group_graph {a b : ℝ} (ha : 0<a) (hb : b<2) :
    ∃ ε>0, ∀ v : ℝ, 0<v → v≤ε → ∃ R>0,
      ∀ x∈Icc a b, ∀ c∈Icc (-Real.arccos (x/2)) 0, ∀ E∈Metric.ball (x:ℂ) R ∩ ISO.openUpper,
      ∀ N A L m : ℕ, 0<L → L≤m → m+L≤A → ∀ neg : Bool,
      (∑ B∈Finset.range (A+1), (fejerHat L ((B:ℝ)-(m:ℝ)) : ℂ) * sectorEndpointWeight A B *
        Angular.kernelSign neg ^ B * ISO.siteCoefficient N A B E) =
        ((N.factorial:ℂ)*(2*(Real.pi:ℂ))^N)⁻¹ * Angular.kernelSign neg ^ m *
        ISO.graphCubature x c v (fun q : Fin N → ℂ =>
          graphDensity A m E q * fejerKernel L ((Angular.momentAngle neg:ℂ)+∑ i,q i)) := by
  obtain ⟨e,he,hdisk⟩ := ISO.physical_site_disk_germs ha hb
  obtain ⟨s,hs,_,hgap⟩ := ISO.physical_contour_gaps (ISO.siteGraphFamily_compact a b)
    (fun _ h => ISO.siteGraphFamily_admitted ha hb h)
  refine ⟨min e s,lt_min he hs,?_⟩
  intro v hv hvs
  obtain ⟨R,hR,hphys⟩ := hdisk v hv (hvs.trans (min_le_left _ _))
  obtain ⟨ρ,hρ,δ,hδ,hbound⟩ := hgap v hv (hvs.trans (min_le_right _ _))
  refine ⟨min R ρ,lt_min hR hρ,?_⟩
  intro x hx c hc E hE N A L m hL hLm hmA neg
  have hd : dist E (x:ℂ)<min R ρ := hE.1
  have heR : E∈Metric.ball (x:ℂ) R ∩ ISO.openUpper := ⟨hd.trans_le (min_le_left _ _),hE.2⟩
  have hdata (r : Fin N → ℝ) (hr : r∈ISO.angularCube N) (i j : Fin N) :
      (E,ISO.graphAngles x c v r i) ∈ ISO.transferDomain ∧
        1-ISO.transferAt (E,ISO.graphAngles x c v r i)*ISO.transferAt (E,ISO.graphAngles x c v r j) ≠ 0 := by
    let P := fun i : Fin N => (x,c,r i)
    let Z := fun i : Fin N => (E,ISO.graphAngles x c v r i)
    have hm (k : Fin N) : P k∈ISO.siteGraphFamily a b :=
      ⟨((x,c),r k),⟨⟨hx,hc⟩,hr k (mem_univ _)⟩,rfl⟩
    have hdist (k : Fin N) : dist (Z k) (ISO.graphEnergyAngle v (P k))≤ρ := by
      simpa [Z,P,ISO.graphEnergyAngle,ISO.graphAngles,Prod.dist_eq] using hd.le.trans (min_le_right _ _)
    have hh := hbound _ (hm i) _ (hm j) _ _ (hdist i) (hdist j)
    exact ⟨hh.1,norm_pos_iff.mp (hδ.trans_le hh.2.2)⟩
  rw [←signed_group_graph (ha.trans_le hx.1) (hx.2.trans_lt hb) hL hLm hmA E neg
    (fun r hr i => (hdata r hr i i).1) (fun r hr i j => (hdata r hr i j).2)]
  apply Finset.sum_congr rfl
  intro B _
  rw [(hphys x hx c hc N A B).2.1 heR]

end
end LinIsing.UISDC.EqualRatio.Fourier

/-! UISDC 1525–1557. The truncated groups and nearest-period packing
take the actual compact family of stationary centers, the true phase
slope and the exact positive ceil(sqrt A) lattice scale. -/
namespace LinIsing.UISDC.EqualRatio.Fourier
noncomputable section
open Set _root_.BoundaryJets.Tails
open scoped BigOperators Topology
set_option maxHeartbeats 1200000

def fejerCenterWeight (L N : ℕ) (a c : ℝ) : ℝ :=
  4*Real.pi^2*(L : ℝ)/(1+(L : ℝ)*periodDistance (a+(N : ℝ)*c))^2

theorem fejerCenterWeight_nonneg (L N : ℕ) (a c : ℝ) :
    0≤fejerCenterWeight L N a c := by unfold fejerCenterWeight; positivity


theorem fejer_ceil_sqrt_scale {A : ℝ} (hA : 1≤A) :
    let L := ⌈Real.sqrt A⌉₊
    0<L ∧ A≤(L : ℝ)^2 ∧ (L : ℝ)^2≤4*A ∧ (L : ℝ)≤2*Real.sqrt A := by
  have hA0 : 0<A := zero_lt_one.trans_le hA
  have hs : 0<Real.sqrt A := Real.sqrt_pos.mpr hA0
  have hs1 : 1≤Real.sqrt A := by simpa using Real.sqrt_le_sqrt hA
  have hlow : Real.sqrt A≤(⌈Real.sqrt A⌉₊ : ℝ) := Nat.le_ceil _
  have hhigh : (⌈Real.sqrt A⌉₊ : ℝ)<Real.sqrt A+1 := Nat.ceil_lt_add_one hs.le
  have hL : 0<⌈Real.sqrt A⌉₊ := by exact_mod_cast (hs.trans_le hlow)
  have hupper : (⌈Real.sqrt A⌉₊ : ℝ)≤2*Real.sqrt A := by linarith
  exact ⟨hL,by nlinarith [Real.sq_sqrt hA0.le],
    by nlinarith [Real.sq_sqrt hA0.le],hupper⟩

theorem round_phase_mem_transferLiftIndices {N : ℕ} {a c : ℝ}
    (ha : |a|≤Real.pi) (hc : |c|≤Real.pi) :
    round ((a+(N : ℝ)*c)/(2*Real.pi))∈transferLiftIndices N := by
  let x := a+(N : ℝ)*c
  let k : ℤ := round (x/(2*Real.pi))
  have hx : |x|≤((N : ℝ)+1)*Real.pi := by
    have ht := abs_add_le a ((N : ℝ)*c)
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)] at ht
    have hb := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) N)
    dsimp only [x]
    linarith
  have hp : |x-(k : ℝ)*(2*Real.pi)|≤Real.pi := periodDistance_le_pi x
  have hk : |(k : ℝ)*(2*Real.pi)|≤((N : ℝ)+2)*Real.pi := by
    have ht := abs_sub x (x-(k : ℝ)*(2*Real.pi))
    rw [show x-(x-(k : ℝ)*(2*Real.pi))=(k : ℝ)*(2*Real.pi) by ring] at ht
    linarith
  rw [abs_mul,abs_of_pos (by positivity : 0<2*Real.pi)] at hk
  have hk' : |(k : ℝ)|≤(N : ℝ)+2 := by nlinarith [Real.pi_pos,abs_nonneg (k : ℝ)]
  apply Finset.mem_Icc.mpr
  constructor
  · exact_mod_cast (abs_le.mp hk').1
  · exact_mod_cast (abs_le.mp hk').2

theorem integer_direction_gap {i j : ℤ} (hij : i≠j) :
    (1 : ℝ)≤|(i : ℝ)-(j : ℝ)| := by
  have hi : (1 : ℤ)≤|i-j| := Int.one_le_abs (sub_ne_zero.mpr hij)
  exact_mod_cast hi

/-- True stationary equations and a curvature bound produce the center
separation; the scale assumptions are exactly L=ceil(sqrt A)'s bounds. -/
theorem stationary_group_phase_separation {A L D : ℝ} {N : ℕ}
    (hA : 0<A) (hL : 0<L) (hD : 0<D) (hN : 1≤N) (hscale : A≤L^2)
    {i j : ℤ} (hij : i≠j) (c r a : ℝ) (g : ℝ → ℝ)
    (hc : g c=(i : ℝ)*L/A) (hr : g r=(j : ℝ)*L/A)
    (hLip : |g c-g r|≤D*|c-r|) :
    D⁻¹≤L*|(a+(N : ℝ)*c)-(a+(N : ℝ)*r)| := by
  have hdiff : |g c-g r|=|(i : ℝ)-(j : ℝ)| * L/A := by
    rw [hc,hr,← sub_div,← sub_mul,abs_div,abs_mul,abs_of_pos hL,abs_of_pos hA]
  have hsep : L/A≤D*|c-r| := by
    rw [hdiff] at hLip
    have h := mul_le_mul_of_nonneg_right (integer_direction_gap hij) (div_pos hL hA).le
    exact (show L/A≤|(i : ℝ)-(j : ℝ)| * L/A from
      by simpa only [one_mul,← mul_div_assoc] using h).trans hLip
  have hsep' := (div_le_iff₀ hA).mp hsep
  have hs := mul_le_mul_of_nonneg_left hsep' hL.le
  have hsmall : 1≤L*D*|c-r| := by
    apply (mul_le_mul_iff_left₀ hA).mp
    nlinarith
  have hNr : (1 : ℝ)≤N := by exact_mod_cast hN
  have hlarge : 1≤D*(L*((N : ℝ)*|c-r|)) := by
    have h := mul_le_mul_of_nonneg_left hNr
      (show 0≤L*D*|c-r| by positivity)
    nlinarith
  have he : (a+(N : ℝ)*c)-(a+(N : ℝ)*r)=(N : ℝ)*(c-r) := by ring
  rw [he,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)]
  rw [inv_eq_one_div]
  apply (div_le_iff₀ hD).mpr
  nlinarith


def fejerInteriorGroups (A L : ℕ) : Finset ℕ :=
  (fejerDirectionGroups A L).filter (fun k => L≤k*L ∧ k*L+L≤A)

def fejerEndpointGroups (A L : ℕ) : Finset ℕ :=
  fejerDirectionGroups A L \ fejerInteriorGroups A L

theorem fejer_zero_group_mass {A L : ℕ} (hL : 0<L) :
    (∑ B∈Finset.range (A+1),fejerHat L (B : ℝ))≤(L : ℝ) := by
  let s := Finset.range (A+1)∩Finset.range L
  have he : (∑ B∈Finset.range (A+1),fejerHat L (B : ℝ))=
      ∑ B∈s,fejerHat L (B : ℝ) := by
    symm
    apply Finset.sum_subset (Finset.inter_subset_left)
    intro B hBA hB
    have hBL : L≤B := by
      have hh : ¬B<L := by
        intro h
        exact hB (Finset.mem_inter.mpr ⟨hBA,Finset.mem_range.mpr h⟩)
      omega
    exact fejerHat_zero_of_le hL (by
      rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) B)]
      exact_mod_cast hBL)
  rw [he]
  calc
    _ ≤ ∑ _B∈s,(1 : ℝ) := Finset.sum_le_sum (fun B _ => fejerHat_le_one (B : ℝ))
    _ = (s.card : ℝ) := by simp
    _ ≤ (L : ℝ) := by
      exact_mod_cast (show s.card≤L from (Finset.card_le_card Finset.inter_subset_right).trans_eq
        (Finset.card_range L))

theorem fejer_any_group_mass {A L : ℕ} (hL : 0<L) (k : ℕ) :
    (∑ B∈Finset.range (A+1),fejerHat L ((B : ℝ)-(k*L : ℕ)))≤(L : ℝ) := by
  by_cases hk : k=0
  · subst k
    simpa only [zero_mul,Nat.cast_zero,sub_zero] using fejer_zero_group_mass (A := A) hL
  · apply fejer_group_mass_le hL
    have h := Nat.mul_le_mul_right L (show 1≤k by omega)
    simpa only [one_mul] using h

theorem fejerEndpointGroups_subset (A L : ℕ) :
    fejerEndpointGroups A L⊆{0,A/L,A/L+1} := by
  intro k hk
  obtain ⟨hkG,hkI⟩ := Finset.mem_sdiff.mp hk
  have hkr : k<A/L+2 := Finset.mem_range.mp hkG
  by_contra hn
  have hk0 : k≠0 := by intro he; subst k; simp at hn
  have hkq : k≠A/L := by intro he; subst k; simp at hn
  have hkq1 : k≠A/L+1 := by intro he; subst k; simp at hn
  have hkl : L≤k*L := by
    have h := Nat.mul_le_mul_right L (show 1≤k by omega)
    simpa only [one_mul] using h
  have hkA : k*L+L≤A := by
    have hq : k+1≤A/L := by omega
    have h := Nat.mul_le_mul_right L hq
    have hd := Nat.div_mul_le_self A L
    nlinarith
  exact hkI (Finset.mem_filter.mpr ⟨hkG,hkl,hkA⟩)

theorem fejerEndpointGroups_card (A L : ℕ) :
    (fejerEndpointGroups A L).card≤3 := by
  refine (Finset.card_le_card (fejerEndpointGroups_subset A L)).trans ?_
  have h1 := Finset.card_insert_le 0 ({A/L,A/L+1} : Finset ℕ)
  have h2 := Finset.card_insert_le (A/L) ({A/L+1} : Finset ℕ)
  simp only [Finset.card_singleton] at h2
  omega

theorem fejer_group_norm_bound {A L : ℕ} (hL : 0<L) (k : ℕ)
    (w F : ℕ → ℂ) {H : ℝ} (hH : 0≤H)
    (hw : ∀ B≤A,‖w B‖≤1) (hF : ∀ B≤A,‖F B‖≤H) :
    ‖∑ B∈Finset.range (A+1),
      (fejerHat L ((B : ℝ)-(k : ℝ)*(L : ℝ)) : ℂ)*w B*F B‖≤(L : ℝ)*H := by
  have hm := fejer_any_group_mass (A := A) hL k
  push_cast at hm
  calc
    _ ≤ ∑ B∈Finset.range (A+1),
        ‖(fejerHat L ((B : ℝ)-(k : ℝ)*(L : ℝ)) : ℂ)*w B*F B‖ := norm_sum_le _ _
    _ ≤ ∑ B∈Finset.range (A+1),fejerHat L ((B : ℝ)-(k : ℝ)*(L : ℝ))*H := by
      apply Finset.sum_le_sum
      intro B hB
      have hBA : B≤A := by have h := Finset.mem_range.mp hB; omega
      rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (fejerHat_nonneg _ _)]
      have hwF := mul_le_mul (hw B hBA) (hF B hBA) (norm_nonneg _) (by norm_num : (0 : ℝ)≤1)
      have h := mul_le_mul_of_nonneg_left hwF (fejerHat_nonneg L ((B : ℝ)-(k : ℝ)*(L : ℝ)))
      nlinarith
    _ = (∑ B∈Finset.range (A+1),fejerHat L ((B : ℝ)-(k : ℝ)*(L : ℝ)))*H :=
      (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hm hH

theorem fejer_endpoints_norm_bound {A L : ℕ} (hL : 0<L)
    (w F : ℕ → ℂ) {H : ℝ} (hH : 0≤H)
    (hw : ∀ B≤A,‖w B‖≤1) (hF : ∀ B≤A,‖F B‖≤H) :
    ‖∑ k∈fejerEndpointGroups A L,∑ B∈Finset.range (A+1),
      (fejerHat L ((B : ℝ)-(k : ℝ)*(L : ℝ)) : ℂ)*w B*F B‖≤3*(L : ℝ)*H := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _k∈fejerEndpointGroups A L,(L : ℝ)*H :=
      Finset.sum_le_sum (fun k _ => fejer_group_norm_bound hL k w F hH hw hF)
    _ = ((fejerEndpointGroups A L).card : ℝ)*((L : ℝ)*H) := by simp
    _ ≤ _ := by
      have hc : ((fejerEndpointGroups A L).card : ℝ)≤3 := by exact_mod_cast fejerEndpointGroups_card A L
      have h := mul_le_mul_of_nonneg_right hc (show 0≤(L : ℝ)*H by positivity)
      nlinarith

theorem stationary_fejer_nat_group_sum (s : Finset ℕ) (c : ℕ → ℝ)
    {A L D a : ℝ} {N : ℕ} (hA : 0<A) (hL : 0<L) (hD : 0<D)
    (hN : 1≤N) (hscale : A≤L^2) (ha : |a|≤Real.pi)
    (g : ℝ → ℝ) (hc : ∀ i∈s,|c i|≤Real.pi)
    (heq : ∀ i∈s,g (c i)=(i : ℝ)*L/A)
    (hLip : ∀ i∈s,∀ j∈s,|g (c i)-g (c j)|≤D*|c i-c j|) :
    (∑ i∈s,1/(1+L*periodDistance (a+(N : ℝ)*c i))^2)≤
      ((2*N+5 : ℕ) : ℝ)*(2+D)^2*fejerLatticeMass := by
  have hb := fejer_periodic_separated_sum s (transferLiftIndices N)
    (fun i => a+(N : ℝ)*c i) hL (inv_pos.mpr hD)
    (fun i hi j hj hij => stationary_group_phase_separation hA hL hD hN hscale
      (show (i : ℤ)≠(j : ℤ) by exact_mod_cast hij)
      (c i) (c j) a g (by simpa using heq i hi) (by simpa using heq j hj) (hLip i hi j hj))
    (fun i hi => round_phase_mem_transferLiftIndices ha (hc i hi))
  simpa only [transferLiftIndices_card,inv_inv] using hb

theorem fejer_center_weight_sum (s : Finset ℕ) (c : ℕ → ℝ)
    {A D a : ℝ} {L N : ℕ} (hA : 0<A) (hL : 0<L) (hD : 0<D)
    (hN : 1≤N) (hscale : A≤(L : ℝ)^2) (ha : |a|≤Real.pi)
    (g : ℝ → ℝ) (hc : ∀ i∈s,|c i|≤Real.pi)
    (heq : ∀ i∈s,g (c i)=(i : ℝ)*(L : ℝ)/A)
    (hLip : ∀ i∈s,∀ j∈s,|g (c i)-g (c j)|≤D*|c i-c j|) :
    (∑ i∈s,fejerCenterWeight L N a (c i))≤
      4*Real.pi^2*(L : ℝ)*(((2*N+5 : ℕ) : ℝ)*(2+D)^2*fejerLatticeMass) := by
  have h := stationary_fejer_nat_group_sum s c hA (by exact_mod_cast hL) hD hN
    hscale ha g hc heq hLip
  have he : (∑ i∈s,fejerCenterWeight L N a (c i))=
      4*Real.pi^2*(L : ℝ)*(∑ i∈s,1/(1+(L : ℝ)*periodDistance (a+(N : ℝ)*c i))^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold fejerCenterWeight
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_left h (by positivity)

def fejerSectorCost (D : ℝ) (N : ℕ) : ℝ :=
  3+4*Real.pi^2*(((2*N+5 : ℕ) : ℝ)*(2+D)^2*fejerLatticeMass)

/-- A literal sum over all directions. There are no unaccounted boundary
groups and no replacement of the original half-weights. -/
theorem fejer_sector_sum_bound {A L N : ℕ} {D H a : ℝ}
    (hA : 0<A) (hL : 0<L) (hN : 1≤N) (hD : 0<D) (hH : 0≤H)
    (hscale : (A : ℝ)≤(L : ℝ)^2) (ha : |a|≤Real.pi)
    (w F : ℕ → ℂ) (g : ℝ → ℝ) (c : ℕ → ℝ)
    (hw : ∀ B≤A,‖w B‖≤1) (hF : ∀ B≤A,‖F B‖≤H)
    (hc : ∀ k∈fejerInteriorGroups A L,|c k|≤Real.pi)
    (heq : ∀ k∈fejerInteriorGroups A L,g (c k)=(k : ℝ)*(L : ℝ)/(A : ℝ))
    (hLip : ∀ i∈fejerInteriorGroups A L,∀ j∈fejerInteriorGroups A L,
      |g (c i)-g (c j)|≤D*|c i-c j|)
    (hgroup : ∀ k∈fejerInteriorGroups A L,
      ‖∑ B∈Finset.range (A+1),
        (fejerHat L ((B : ℝ)-(k : ℝ)*(L : ℝ)) : ℂ)*w B*F B‖≤
        H*fejerCenterWeight L N a (c k)) :
    ‖∑ B∈Finset.range (A+1),w B*F B‖≤(L : ℝ)*H*fejerSectorCost D N := by
  let G : ℕ → ℂ := fun k => ∑ B∈Finset.range (A+1),
    (fejerHat L ((B : ℝ)-(k : ℝ)*(L : ℝ)) : ℂ)*w B*F B
  have hpart : (∑ B∈Finset.range (A+1),w B*F B)=
      (∑ k∈fejerInteriorGroups A L,G k)+(∑ k∈fejerEndpointGroups A L,G k) := by
    rw [fejer_direction_grouping hL w F]
    change (∑ k∈fejerDirectionGroups A L,G k)=_
    have h := Finset.sum_sdiff (f := G) (show fejerInteriorGroups A L⊆fejerDirectionGroups A L
      from Finset.filter_subset _ _)
    simpa only [fejerEndpointGroups,add_comm] using h.symm
  have hi : ‖∑ k∈fejerInteriorGroups A L,G k‖≤
      H*(4*Real.pi^2*(L : ℝ)*(((2*N+5 : ℕ) : ℝ)*(2+D)^2*fejerLatticeMass)) := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ k∈fejerInteriorGroups A L,H*fejerCenterWeight L N a (c k) :=
        Finset.sum_le_sum hgroup
      _ = H*(∑ k∈fejerInteriorGroups A L,fejerCenterWeight L N a (c k)) :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (fejer_center_weight_sum _ c (by exact_mod_cast hA) hL hD hN hscale ha g hc heq hLip) hH
  have he : ‖∑ k∈fejerEndpointGroups A L,G k‖≤3*(L : ℝ)*H :=
    fejer_endpoints_norm_bound hL w F hH hw hF
  rw [hpart]
  apply (norm_add_le _ _).trans
  exact (add_le_add hi he).trans_eq (by unfold fejerSectorCost; ring)

theorem fejer_card_cost_pow {N : ℕ} (hN : 1≤N) :
    (2*N+5 : ℕ)≤7^N := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N≠0)
  induction n with
  | zero => norm_num
  | succ n ih =>
    have ih' := ih (by omega)
    rw [pow_succ]
    simp only [Nat.succ_eq_add_one] at ih' ⊢
    nlinarith

def fejerSectorConstant (D : ℝ) : ℝ :=
  3+4*Real.pi^2*(2+D)^2*fejerLatticeMass

theorem fejerSectorConstant_pos (D : ℝ) : 0<fejerSectorConstant D := by
  have hm := fejerLatticeMass_pos
  unfold fejerSectorConstant
  positivity

theorem fejerSectorCost_le {N : ℕ} (hN : 1≤N) (D : ℝ) :
    fejerSectorCost D N≤(2*N+5 : ℕ)*fejerSectorConstant D := by
  have hn : (1 : ℝ)≤(2*N+5 : ℕ) := by exact_mod_cast (show 1≤2*N+5 by omega)
  unfold fejerSectorCost fejerSectorConstant
  nlinarith


/-- The moving interval of all stationary centers stays in the compact
set of interior oscillatory points, even when the energy interval is wide. -/
theorem physical_slope_lipschitz {a b : ℝ} (ha : 0<a) (hb : b<2) :
    ∃ D>0,∀ x∈Icc a b,∀ c∈Icc (-Real.arccos (x/2)) 0,∀ s∈Icc (-Real.arccos (x/2)) 0,
      |ISO.phaseSlope x c-ISO.phaseSlope x s|≤D*|c-s| := by
  let K := ISO.siteCenters a b
  have hcon : ContinuousOn (fun p : ℝ×ℝ => ISO.phaseCurvature p.1 p.2) K := by
    intro p hp
    obtain ⟨h₁,h₂,h₃⟩ := ISO.siteCenters_interior ha hb hp
    exact (ISO.phaseCurvature_joint_continuousAt h₁ h₂ h₃).continuousWithinAt
  obtain ⟨C,hC⟩ := (ISO.siteCenters_compact a b).exists_bound_of_continuousOn hcon
  let D := max 1 C
  refine ⟨D,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro x hx c hc s hs
  let I := Icc (-Real.arccos (x/2)) 0
  have hd (r : ℝ) (hr : r∈I) : HasDerivAt (ISO.phaseSlope x) (ISO.phaseCurvature x r) r := by
    obtain ⟨h₁,h₂,h₃⟩ := ISO.siteCenters_interior ha hb (p:=(x,r)) ⟨hx,hr⟩
    exact ISO.phaseSlope_hasDerivAt h₁ h₂ h₃
  have hbound (r : ℝ) (hr : r∈I) : ‖deriv (ISO.phaseSlope x) r‖≤D := by
    rw [(hd r hr).deriv]
    exact (hC (x,r) ⟨hx,hr⟩).trans (le_max_right _ _)
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_deriv_le (fun r hr => (hd r hr).differentiableAt)
      hbound (convex_Icc _ _) hs hc

theorem physical_centers_exist {a b : ℝ} (ha : 0<a) (hb : b<2) {x : ℝ} (hx : x∈Icc a b)
    {A L : ℕ} (hA : 0<A) :
    ∃ c : ℕ → ℝ, ∀ k∈fejerInteriorGroups A L,
      c k∈Icc (-Real.arccos (x/2)) 0 ∧ ISO.phaseSlope x (c k)=(k:ℝ)*(L:ℝ)/(A:ℝ) := by
  classical
  have one (k : ℕ) (hk : k∈fejerInteriorGroups A L) :
      ∃ t∈Icc (-Real.arccos (x/2)) 0, ISO.phaseSlope x t=(k:ℝ)*(L:ℝ)/(A:ℝ) := by
    have H := (Finset.mem_filter.mp hk).2.2
    have hratio : (k:ℝ)*(L:ℝ)/(A:ℝ)∈Icc (0:ℝ) 1 := by
      refine ⟨by positivity,(div_le_iff₀ (by exact_mod_cast hA)).mpr ?_⟩
      rw [one_mul]
      exact_mod_cast (show k*L≤A by omega)
    obtain ⟨t,ht,_,eq⟩ := ISO.site_centers_full_slope (ha.trans_le hx.1) (hx.2.trans_lt hb) hratio
    exact ⟨t,ht,eq⟩
  let c (k : ℕ) := if hk : k∈fejerInteriorGroups A L then (one k hk).choose else 0
  exact ⟨c,fun k hk => by simpa only [c,dite_eq_left hk] using (one k hk).choose_spec⟩

/-- The offset is 0 or pi, and the uniform packing constant is independent
of N, L, A and the signs. -/
theorem physical_center_weight_sum {a b : ℝ} (ha : 0<a) (hb : b<2) :
    ∃ D>0,∀ x∈Icc a b,∀ A : ℕ,0<A → ∀ N : ℕ,1≤N →
      let L := ⌈Real.sqrt (A:ℝ)⌉₊
      ∃ c : ℕ → ℝ, (∀ k∈fejerInteriorGroups A L,c k∈Icc (-Real.arccos (x/2)) 0 ∧
        ISO.phaseSlope x (c k)=(k:ℝ)*(L:ℝ)/(A:ℝ)) ∧ ∀ neg : Bool,
      (∑ k∈fejerInteriorGroups A L,fejerCenterWeight L N (Angular.momentAngle neg) (c k))≤
        4*Real.pi^2*(L:ℝ)*(((2*N+5:ℕ):ℝ)*(2+D)^2*fejerLatticeMass) := by
  obtain ⟨D,hD,hLip⟩ := physical_slope_lipschitz ha hb
  refine ⟨D,hD,?_⟩
  intro x hx A hA N hN L
  obtain ⟨c,hc⟩ := physical_centers_exist ha hb hx (A:=A) (L:=L) hA
  obtain ⟨hL,hscale,_,_⟩ := fejer_ceil_sqrt_scale (A:=(A:ℝ)) (by exact_mod_cast hA)
  refine ⟨c,hc,?_⟩
  intro neg
  apply fejer_center_weight_sum _ c (by exact_mod_cast hA) hL hD hN hscale
    (g:=ISO.phaseSlope x)
  · cases neg <;> simp [Angular.momentAngle,Real.pi_pos.le]
  · intro k hk
    have h := (hc k hk).1
    rw [abs_of_nonpos h.2]
    linarith [Real.arccos_le_pi (x/2),h.1]
  · exact fun k hk => (hc k hk).2
  · exact fun i hi j hj => hLip x hx _ (hc i hi).1 _ (hc j hj).1

end
end LinIsing.UISDC.EqualRatio.Fourier

