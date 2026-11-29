import IsingCommon.ISOParameterIntegral
import IsingCommon.ISODoubleResidues
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex

/-! The physical site integral is holomorphic for every slit-plane
energy. Continue the real double-circle interchange using the identity
principle on the entire connected slit plane in ISO 199–201. -/
namespace LinIsing.ISO

noncomputable section
open Set Metric MeasureTheory
open scoped Topology BigOperators

def slitEnergySet : Set ℂ := {E | E.im≠0 ∨ 2 < abs E.re}

theorem slitEnergySet_open : IsOpen slitEnergySet :=
  (isOpen_ne_fun Complex.continuous_im continuous_const).union (isOpen_lt continuous_const Complex.continuous_re.abs)

theorem slitEnergySet_preconnected : IsPreconnected slitEnergySet := by
  let U : Set ℂ := {z | 0<z.im}
  let D : Set ℂ := {z | z.im<0}
  let L : Set ℂ := {z | z.re < -2}
  let R : Set ℂ := {z | 2<z.re}
  have hU : IsPreconnected U := (convex_halfSpace_im_gt 0).isPreconnected
  have hD : IsPreconnected D := (convex_halfSpace_im_lt 0).isPreconnected
  have hL : IsPreconnected L := (convex_halfSpace_re_lt (-2)).isPreconnected
  have hR : IsPreconnected R := (convex_halfSpace_re_gt 2).isPreconnected
  have hUR : IsPreconnected (U∪R) := IsPreconnected.union (⟨3,1⟩:ℂ) (by norm_num [U]) (by norm_num [R]) hU hR
  have hURD : IsPreconnected (U∪R∪D) := IsPreconnected.union (⟨3,-1⟩:ℂ) (Or.inr (by norm_num [R])) (by norm_num [D]) hUR hD
  have h := IsPreconnected.union (s:=U∪R∪D) (t:=L) (⟨-3,1⟩:ℂ) (Or.inl (Or.inl (by norm_num [U]))) (by norm_num [L]) hURD hL
  convert h using 1
  ext z
  change z.im≠0 ∨ 2 < abs z.re ↔ (((0<z.im ∨ 2<z.re) ∨ z.im<0) ∨ z.re < -2)
  rw [lt_abs,ne_iff_lt_or_gt,show (2 < -z.re) ↔ z.re < -2 by constructor <;> intro h <;> linarith]
  tauto

def siteComplexDensity {n : ℕ} (A B : ℕ) (x : ℂ × (Fin n → ℂ)) : ℂ :=
  actualPairs (fun i => angleRoot x.1 (x.2 i)) x.2 *
    ∏ i,angleRoot x.1 (x.2 i)^A * anglePoint (x.2 i)^B * oneBody (angleRoot x.1 (x.2 i))

theorem siteComplexDensity_analytic {n : ℕ} (A B : ℕ) {E : ℂ} (hE : E∈slitEnergySet) (a : Fin n → ℝ) :
    AnalyticAt ℂ (siteComplexDensity A B) (E,complexAngles a) := by
  let x := (E,complexAngles a)
  let q := fun (i : Fin n) (t : ℂ × (Fin n → ℂ)) => t.2 i
  let u := fun i t => angleRoot t.1 (q i t)
  let z := fun i t => anglePoint (q i t)
  have hq (i : Fin n) : AnalyticAt ℂ (q i) x :=
    ((ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℂ] ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (Fin n → ℂ))).analyticAt x
  have he (i : Fin n) : offSegment (E-Complex.cos (q i x)) := by
    change offSegment (E-Complex.cos ((a i:ℝ):ℂ))
    rw [←Complex.ofReal_cos]
    exact energy_angle_offSegment hE _
  have hu (i : Fin n) : AnalyticAt ℂ (u i) x :=
    (physical_root_joint_analytic (he i)).comp₂ analyticAt_fst (hq i)
  have hz (i : Fin n) : AnalyticAt ℂ (z i) x :=
    ((hq i).mul (analyticAt_const (v:=Complex.I))).cexp
  have hgap (i j) : 1-u i x*u j x≠0 := reciprocal_gap_in_disk (diskRoot_spec (he i)).2 (diskRoot_spec (he j)).2
  unfold siteComplexDensity actualPairs pairProduct
  apply AnalyticAt.mul
  · apply Finset.analyticAt_fun_prod
    intro j _
    apply Finset.analyticAt_fun_prod
    intro i _
    let k : Fin n := ⟨i.val,i.isLt.trans j.isLt⟩
    exact canceled_pair_analyticAt (hu k) (hu j) (hz k) (hz j) (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) (hgap k j)
  · apply Finset.analyticAt_fun_prod
    intro i _
    exact (((hu i).pow A).mul ((hz i).pow B)).mul <|
      (analyticAt_const.mul (hu i)).div (analyticAt_const.sub ((hu i).pow 2)) (by simpa only [pow_two] using hgap i i)

theorem physical_site_analytic (n A B : ℕ) : AnalyticOnNhd ℂ (siteCoefficient n A (B:ℤ)) slitEnergySet := by
  have h := analytic_angular_integral slitEnergySet_open (siteComplexDensity (n:=n) A B) (fun _ he a => siteComplexDensity_analytic A B he a)
  intro E hE
  have heq : siteCoefficient n A (B:ℤ) = fun e : ℂ => ((n.factorial:ℂ)*(2*(Real.pi:ℂ))^n)⁻¹ * ∫ a in angularCube n,siteComplexDensity A B (e,complexAngles a) := by
    funext e
    simp only [siteCoefficient,siteComplexDensity,zpow_natCast]
    rfl
  rw [heq]
  exact analyticAt_const.mul (h E hE)

theorem physical_site_interchange (n A B : ℕ) {E : ℂ} (hE : E∈slitEnergySet) :
    siteCoefficient n A (B:ℤ) E=siteCoefficient n B (A:ℤ) E := by
  let f := siteCoefficient n A (B:ℤ)
  let g := siteCoefficient n B (A:ℤ)
  have h3 : (3:ℂ)∈slitEnergySet := by norm_num [slitEnergySet]
  apply (physical_site_analytic n A B).eqOn_of_preconnected_of_mem_closure (physical_site_analytic n B A) slitEnergySet_preconnected h3 _ hE
  rw [Metric.mem_closure_iff]
  intro ε hε
  let t : ℝ := 3+ε/2
  have ht : 2<t := by dsimp [t]; linarith
  refine ⟨(t:ℂ),⟨physical_site_real_interchange n A B ht,?_⟩,?_⟩
  · intro hh
    have htr := congrArg Complex.re (mem_singleton_iff.mp hh)
    dsimp [t] at htr
    norm_num at htr
    linarith
  · rw [show (3:ℂ)=((3:ℝ):ℂ) by norm_num,dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    dsimp [t]
    rw [show 3-(3+ε/2)= -(ε/2) by ring,abs_neg,abs_of_pos (half_pos hε)]
    linarith

end
end LinIsing.ISO
