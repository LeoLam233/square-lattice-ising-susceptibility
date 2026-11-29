import IsingCommon.ISOShiftedSite

/-! Actual graph density on the complex Cauchy disks. The radius shrinks
with the lattice distance, while all multipliers in the particle estimate
are uniform over integer distances and angular configurations. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric MeasureTheory
open scoped Topology BigOperators

theorem site_density_domination {n A B : ℕ} {x c v : ℝ} {E : ℂ} (r : Fin n → ℝ)
    {J C D : ℝ} (hJ : 0≤J) (hC : 0≤C) (g : Fin n → ℝ)
    (hj : ‖graphJacobian x v r‖≤J^n)
    (hp : ‖actualPairs (fun i => transferAt (E,graphAngles x c v r i)) (graphAngles x c v r)‖≤(C*(n:ℝ)^(3/4:ℝ))^n)
    (hf : ∀ i, ‖transferAt (E,graphAngles x c v r i)^A*anglePoint (graphAngles x c v r i)^B*
             oneBody (transferAt (E,graphAngles x c v r i))‖≤D*g i) :
    ‖graphJacobian x v r * siteLiftDensity A B (E,graphAngles x c v r)‖
      ≤(J*C*D*(n:ℝ)^(3/4:ℝ))^n * ∏ i,g i := by
  have hprod : (∏ i, ‖transferAt (E,graphAngles x c v r i)^A*anglePoint (graphAngles x c v r i)^B*
             oneBody (transferAt (E,graphAngles x c v r i))‖)≤D^n*∏ i,g i := by
    simpa only [Finset.prod_mul_distrib,Fin.prod_const] using Finset.prod_le_prod₀
      (s:=Finset.univ) (fun i _ => norm_nonneg _) (fun i _ => hf i)
  rw [norm_mul,siteLiftDensity,norm_mul,norm_prod]
  apply (mul_le_mul hj (mul_le_mul hp hprod (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity))
    (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)) (pow_nonneg hJ n)).trans
  apply le_of_eq; simp only [mul_pow]; ring

theorem physical_site_disk_density {a b : ℝ} (ha : 0<a) (hb : b<2) :
    ∃ v>0, ∃ H>0, ∃ k>0, ∃ D>0, ∀ x∈Icc a b, ∀ A B : ℕ, B≤A →
      ∃ c∈Icc (-(Real.arccos (x/2))) 0, ∀ n : ℕ,
        AnalyticOnNhd ℂ (siteGraphCoefficient n A B x c v) (ball (x:ℂ) (3*H)) ∧
        (∀ j : ℕ, ∀ y∈Icc 0 H, siteJetValue n A B j x y (iteratedDeriv j (siteGraphCoefficient n A B x c v) (energyHeight x y))) ∧
        ∀ y∈Icc 0 H, ∀ η : ℂ, ‖η‖≤H/(1+(A:ℝ)) → ∀ r∈angularCube n,
          ‖graphJacobian x v r * siteLiftDensity A B (energyHeight x y+η,graphAngles x c v r)‖
            ≤(D*(n:ℝ)^(3/4:ℝ))^n * ∏ i, Real.exp (-k*(A:ℝ)*(r i-c)^2) := by
  let K := siteGraphFamily a b
  have hK : IsCompact K := siteGraphFamily_compact a b
  have hAdm : ∀ p∈K, graphBaseAdmitted p := fun _ h => siteGraphFamily_admitted ha hb h
  obtain ⟨s,hs,k,hk,hG⟩ := site_gaussian_with_origin ha hb
  obtain ⟨s₁,hs₁,hPair⟩ := fixed_graph_pair_bound hK hAdm
  obtain ⟨s₂,hs₂,hRoot⟩ := graph_tube_transfer_bounds hK hAdm
  obtain ⟨s₃,hs₃,hGerm⟩ := physical_site_disk_germs ha hb
  let v := min (min s s₁) (min s₂ s₃)
  have hv : 0<v := lt_min (lt_min hs hs₁) (lt_min hs₂ hs₃)
  have hvs : v≤s := (min_le_left _ _).trans (min_le_left _ _)
  obtain ⟨R₁,hR₁,C,hC,hP⟩ := hPair v hv ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨R₂,hR₂,M,hM,hR⟩ := hRoot v hv ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨R₃,hR₃,hA⟩ := hGerm v hv ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨J,hJ,hV⟩ := uniform_graph_velocity ha hb v
  let d := min (min R₁ R₂) (min R₃ s)
  let H := d/4
  have hd : 0<d := lt_min (lt_min hR₁ hR₂) (lt_min hR₃ hs)
  have hH : 0<H := by dsimp [H]; positivity
  have hd₁ : d≤R₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hd₂ : d≤R₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hd₃ : d≤R₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hds : d≤s := (min_le_right _ _).trans (min_le_right _ _)
  have h3 : 3*H≤R₃ := by dsimp [H]; linarith
  let W := Real.exp (M*H)*M
  have hW : 0<W := mul_pos (Real.exp_pos _) hM
  refine ⟨v,hv,H,hH,k*v,mul_pos hk hv,J*C*W,mul_pos (mul_pos hJ hC) hW,?_⟩
  intro x hx A B hBA
  obtain ⟨c,hc,hGauss⟩ := hG x hx A B hBA
  refine ⟨c,hc,?_⟩
  intro n
  obtain ⟨hAn,_,hTrace⟩ := hA x hx c hc n A B
  refine ⟨hAn.mono (ball_subset_ball h3),fun j y hy => hTrace j y ⟨hy.1,by linarith [hy.2]⟩,?_⟩
  intro y hy η hη r hr
  let E := energyHeight x y
  let q := graphAngles x c v r
  have hz : ‖η‖≤H := hη.trans <| (div_le_self hH.le (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  have hmem (i : Fin n) : (x,c,r i)∈K := ⟨((x,c),r i),⟨⟨hx,hc⟩,mem_univ_pi.mp hr i⟩,rfl⟩
  have hdist (i : Fin n) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      dist (E+(t:ℂ)*η,q i) (graphEnergyAngle v (x,c,r i))≤d := by
    apply (energy_segment_distance hy.1 η (q i) ht).trans
    dsimp [H] at hz hy; linarith [hy.2]
  have hend (i : Fin n) : dist (E+η,q i) (graphEnergyAngle v (x,c,r i))≤d := by simpa using hdist i 1 ⟨zero_le_one,le_rfl⟩
  have hp := hP n (E+η) q (fun i => ⟨(x,c,r i),hmem i,(hend i).trans hd₁⟩)
  apply site_density_domination r hJ.le hC.le _ (hV x hx n r) hp
  intro i
  have hbdy := (hR _ (hmem i) _ ((hend i).trans hd₂)).2.2
  have hw := perturbed_site_weight (B:=B) hM.le hη
    (fun t ht => let h := hR _ (hmem i) _ ((hdist i t ht).trans hd₂); ⟨h.1,h.2.1⟩)
    (hGauss (r i) (mem_univ_pi.mp hr i) v ⟨hv.le,hvs⟩ y ⟨hy.1,by dsimp [H] at hy; linarith [hy.2]⟩)
  rw [norm_mul]
  apply (mul_le_mul hw hbdy (norm_nonneg _) (by positivity)).trans
  apply le_of_eq; dsimp [W]; ring

end
end LinIsing.ISO
