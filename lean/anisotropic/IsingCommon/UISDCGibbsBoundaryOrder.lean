import IsingCommon.UISDCExternalSite
import Mathlib.Combinatorics.SetFamily.FourFunctions

/-! Ferromagnetic order from the actual one-site update. The ordered
Bernoulli heat-bath probabilities imply the finite Holley inequality by
switching the disagreeing sites one at a time. -/
noncomputable section
namespace LinIsing.UISDC.Gibbs
open Set Finset BoundaryJets.Physical
open scoped BigOperators

def raiseSites {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι→Bool) (i : ι) : Bool :=
  if i∈s then true else a i

def heatProbability (d : ℝ) := Real.exp d/(1+Real.exp d)

theorem heatProbability_le {a b : ℝ} : heatProbability a≤heatProbability b ↔ a≤b := by
  unfold heatProbability
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  simp only [mul_add,mul_one,mul_comm (Real.exp b) (Real.exp a),add_le_add_iff_right,Real.exp_le_exp]

theorem raiseSites_empty {ι : Type*} [DecidableEq ι] (a : ι→Bool) : raiseSites ∅ a=a := by
  funext i
  simp [raiseSites]

theorem raiseSites_insert {ι : Type*} [DecidableEq ι] (s : Finset ι) (j : ι) (a : ι→Bool) :
    raiseSites (insert j s) a=raiseSites {j} (raiseSites s a) := by
  funext i
  by_cases h : i=j <;> simp [raiseSites,h]

/-- The local update is the two normalized Boltzmann choices for the site,
with all its neighbors fixed. -/
def singleUpdate {ι : Type*} [DecidableEq ι] (F : (ι→Bool)→ℝ) (a : ι→Bool) (j : ι) :=
  Real.exp (F (raiseSites {j} a))/(Real.exp (F a)+Real.exp (F (raiseSites {j} a)))

theorem single_update_eq {ι : Type*} [DecidableEq ι] (F : (ι→Bool)→ℝ) (a : ι→Bool) (j : ι) :
    singleUpdate F a j=heatProbability (F (raiseSites {j} a)-F a) := by
  unfold singleUpdate heatProbability
  rw [Real.exp_sub]
  field_simp

theorem order_from_updates {ι : Type*} [DecidableEq ι] [Fintype ι] (F G : (ι→Bool)→ℝ)
    (hu : ∀ (a b : ι→Bool),a≤b → ∀ j,a j=false → b j=false → singleUpdate F a j≤singleUpdate G b j)
    (a b : ι→Bool) : F a+G b≤F (a⊓b)+G (a⊔b) := by
  classical
  let c := a⊓b
  let D := Finset.univ.filter (fun i => a i=true ∧ b i=false)
  have hh (s : Finset ι) (hs : s⊆D) : F (raiseSites s c)-F c≤G (raiseSites s b)-G b := by
    induction s using Finset.induction_on with
    | empty => rw [raiseSites_empty,raiseSites_empty,sub_self,sub_self]
    | @insert j s hj ih =>
      have hjD := hs (mem_insert_self j s)
      obtain ⟨_,hb⟩ := (mem_filter.mp hjD).2
      have hc : c j=false := by simp [c,Pi.inf_apply,hb]
      have hm : raiseSites s c≤raiseSites s b := by
        intro i
        by_cases h : i∈s
        · simp [raiseSites,h]
        · simp only [raiseSites,h,ite_false]
          exact (inf_le_right : a⊓b≤b) i
      have hu' := hu _ _ hm j (by simp [raiseSites,hj,hc]) (by simp [raiseSites,hj,hb])
      rw [single_update_eq,single_update_eq,heatProbability_le] at hu'
      rw [raiseSites_insert,raiseSites_insert]
      linarith [ih ((Finset.subset_insert j s).trans hs)]
  have ha : raiseSites D c=a := by
    funext i
    cases hi : a i <;> cases hj : b i <;> simp [c,D,raiseSites,Pi.inf_apply,hi,hj]
  have hb : raiseSites D b=a⊔b := by
    funext i
    cases hi : a i <;> cases hj : b i <;> simp [D,raiseSites,Pi.sup_apply,hi,hj]
  have H := hh D Finset.Subset.rfl
  rw [ha,hb] at H
  change F a+G b≤F c+G (a⊔b)
  linarith

def boltzmann {β : Type*} [Fintype β] (F : β→ℝ) (a : β) : ℝ :=
  Real.exp (F a)/∑ b,Real.exp (F b)

theorem boltzmann_total {β : Type*} [Fintype β] [Nonempty β] (F : β→ℝ) : ∑ b,boltzmann F b=1 := by
  unfold boltzmann
  rw [←Finset.sum_div,div_self (by positivity)]

theorem monotone_expectation_of_updates {ι : Type*} [DecidableEq ι] [Fintype ι] (F G : (ι→Bool)→ℝ)
    (hu : ∀ (a b : ι→Bool),a≤b → ∀ j,a j=false → b j=false → singleUpdate F a j≤singleUpdate G b j)
    (f : (ι→Bool)→ℝ) (hf : Monotone f) :
    ∑ a,f a*boltzmann F a≤∑ a,f a*boltzmann G a := by
  classical
  let m := f (fun _ => false)
  let g := fun a => f a-m
  have hg : (0:((ι→Bool)→ℝ))≤g := by
    intro a
    exact sub_nonneg.mpr (hf (by intro i;exact Bool.false_le _))
  have H := holley (boltzmann F) (boltzmann G) g hg
    (fun a => by unfold boltzmann;positivity) (fun a => by unfold boltzmann;positivity)
    (fun a b h => sub_le_sub_right (hf h) m) ((boltzmann_total F).trans (boltzmann_total G).symm) (by
      intro a b
      unfold boltzmann
      rw [div_mul_div_comm,div_mul_div_comm,←Real.exp_add,←Real.exp_add]
      exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (order_from_updates F G hu a b)) (by positivity))
  simp only [g,sub_mul,Finset.sum_sub_distrib,←Finset.mul_sum,boltzmann_total,mul_one,sub_le_sub_iff_right] at H
  exact H

end LinIsing.UISDC.Gibbs
