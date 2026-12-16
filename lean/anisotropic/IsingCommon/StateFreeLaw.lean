import IsingCommon.StateMeasures
import IsingCommon.StatePolynomial

/-! Genuine free and plus equilibrium states; the symmetric state has convergence on ALL local observables. -/

namespace LinIsing.UISDC.RealSpin.Equality
noncomputable section
open RealPlane BoundaryJets.Physical Graph Two Gibbs Filter External MeasureTheory Edges
open scoped BigOperators Topology
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

open Plus Set
variable {q : Phase} {x y : ℝ} {μ : Measure Configuration}

def freeLaw (x y : ℝ) (V : Finset Λ) (n : ℕ) (f : Obs V) :=
  avg (free (squareBox n) x y) (fun σ=>f (localSpins V (fillBox true n σ)))

def symmetric (μ : Measure Configuration) := combine μ (reverse μ) (1/2)

theorem half_mem : (1/2:ℝ)∈Icc (0:ℝ) 1 := by constructor <;> norm_num

theorem symmetric_gibbs (hμ : homogeneousGibbs x y μ) :
    homogeneousGibbs x y (symmetric μ) :=
  combine_gibbs hμ (reverse_gibbs hμ) half_mem

theorem free_local (h : realPhase q x y) (hp : homogeneousGibbs x y μ) (hμ : Realizes x y μ)
    (V : Finset Λ) (f : Obs V) :
    Tendsto (fun n=>freeLaw x y V n f) atTop (𝓝 (∫ σ,f (localSpins V σ) ∂(symmetric μ))) := by
  let F : FunctionOnSpins := fun σ=>f (localSpins V σ)
  have hf : Cylinder F := ⟨V,f,fun _=>rfl⟩
  have h₁ := cylinder_regular h hf
  have h₂ := combo_limit hp hμ half_mem V f
  have he:=Tendsto.add h₁ h₂
  rw [zero_add] at he
  apply he.congr'
  filter_upwards with n
  rw [residual,exposed_eq,exposed_eq,freeE_eq,finite_spin_flip]
  change freeLaw x y V n f - (finiteLaw x y V true n f+
    finiteLaw x y V true n (fun a=>f (flip a)))/2 + _=_
  ring

theorem symmetric_pair (hμ : homogeneousGibbs x y μ) (v : Λ) :
    correlation (symmetric μ) v=correlation μ v := by
  let _:=hμ.1
  let _:=(reverse_gibbs hμ).1
  rw [correlation,symmetric,combine_integral half_mem
    (spin_pair_integrable μ (0,0) v) (spin_pair_integrable (reverse μ) (0,0) v),
    reverse,integral_map_equiv]
  have e (σ : Configuration) (i : Λ) : spin (invert σ) i= -spin σ i := flip_spin _ _
  simp only [e,neg_mul_neg,correlation]
  ring

theorem true_box_states (h : realPhase q x y) :
    ∃ μ ν : Measure Configuration, homogeneousGibbs x y μ ∧ homogeneousGibbs x y ν ∧
      Realizes x y μ ∧ ν=symmetric μ ∧
      (∀ (V : Finset Λ) (f : Obs V),Tendsto (fun n=>freeLaw x y V n f) atTop
        (𝓝 (∫ σ,f (localSpins V σ) ∂ν))) ∧
      PlusPairLimit x y μ ∧ (∀ v,Tendsto (freeTwoSpin x y v) atTop (𝓝 (correlation ν v))) ∧
      ∃ m : ℝ,0≤m ∧ Tendsto (External.plusMean x y) atTop (𝓝 m) ∧
        Tendsto (fun n : ℕ=>correlation μ ((n:ℤ),0)) atTop (𝓝 (m^2)) := by
  obtain ⟨μ,hp,hμ,he,hm⟩:=state_and_cluster h.1.le h.2.1.le
  refine ⟨μ,symmetric μ,hp,symmetric_gibbs hp,hμ,rfl,free_local h hp hμ,he,?_,hm⟩
  intro v
  rw [symmetric_pair hp,hμ.pair_eq h.1.le h.2.1.le]
  exact free_pairs h v

theorem original_box_states (h : realPhase q x y) : BoxStates x y := by
  obtain ⟨μ,ν,hp,hν,_,_,_,he,hf,hm⟩:=true_box_states h
  exact ⟨μ,ν,hp,hν,he,hf,hm⟩

theorem original_mixture (h : realPhase q x y) : HomogeneousPairMixture x y := by
  intro μ ν hμ _ hν
  obtain ⟨t,ht,_⟩:=all_locals h hν
  refine ⟨t,ht,fun v=>?_⟩
  have e : flippedPair μ v=correlation μ v := by simp only [flippedPair,correlation,neg_mul_neg]
  rw [e,all_homogeneous_pairs h hμ,all_homogeneous_pairs h hν]
  ring

end
end LinIsing.UISDC.RealSpin.Equality

