import IsingCommon.UISDCLocalBetaSubstitution

/-! The normalized positive comparison integral has the printed beta-prime
radial law and the actual constrained angular law, independently. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter MeasureTheory Complex Fourth IsingBulk.AnisoF002.NegativeHT.Angular

def betaJointTest (d j : ℕ) (a : ℝ) (g : ℝ→ℝ) (φ : AngularSphere d→ℝ) : ℝ :=
  ∫ v : constrainedPlane d,betaRealKernel d j a v*g (betaRadialScale (d+1) a*‖v‖^2)*angularLift φ v ∂independentMeasure d

def betaRadialFactor (n j : ℕ) (a : ℝ) : ℝ :=
  ((tau n)^(j+1))⁻¹*(1/(2*(betaRadialScale n a)^(alpha n)))

theorem beta_joint_factor {d : ℕ} (hd : 0<d) (j : ℕ) {a : ℝ} (ha : 0<a) (g : ℝ→ℝ) (φ : AngularSphere d→ℝ) :
    betaJointTest d j a g φ=(∫ θ : AngularSphere d,angularWeight θ*φ θ ∂angularSurface d)*
      betaRadialFactor (d+1) j a*(∫ x in Ioi (0:ℝ),betaRadialDensity (d+1) j x*g x) := by
  let n := d+1
  let k := betaRadialScale n a
  let e := 2*n.choose 2
  let f := fun u : ℝ => (tau n+a/(2*(n:ℝ))*u)^ (j+1)
  have hn : 0<n := by dsimp [n];omega
  have hτ := IsingBulk.Anisotropic.NegativeDominance.tau_pos n hn
  have hk : 0<k := beta_scale_pos hn ha
  have hτ' : tau n≠0 := hτ.ne'
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have hf (u : ℝ) : f u=(tau n)^(j+1)*(1+k*u)^(j+1) := by
    unfold f
    rw [←mul_pow]
    congr 1
    dsimp [k,betaRadialScale]
    field_simp
  have hJ : betaJointTest d j a g φ=
      (∫ θ : AngularSphere d,angularWeight θ*φ θ ∂angularSurface d)*
      ∫ r : Ioi (0:ℝ),r.val^e*(g (k*r.val^2)/f (r.val^2)) ∂Measure.volumeIoiPow (d-1) := by
    apply separated_integral hd
    intro θ r
    simp only [betaRealKernel,norm_radius,planeVandermonde_scaling,angularLift_on_ray,angularWeight,f,n,k,e]
    ring
  rw [real_radial_power_integral d e (fun u => g (k*u)/f u)] at hJ
  let G := fun x : ℝ => g x/(1+x)^(j+1)
  have hR : (∫ r in Ioi (0:ℝ),r^(d-1+e)*(g (k*r^2)/f (r^2)))=
      ((tau n)^(j+1))⁻¹*(∫ r in Ioi (0:ℝ),r^(d-1+e)*G (k*r^2)) := by
    rw [←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r _
    dsimp only [G]
    rw [hf,div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
    ring
  rw [hR,squared_scaled_integral _ (beta_power_shape hd) hk G] at hJ
  have he (x : ℝ) : x^(alpha n-1)*G x=betaRadialDensity n j x*g x := by dsimp [G,betaRadialDensity];ring
  have hI : (∫ x in Ioi (0:ℝ),x^(alpha (d+1)-1)*G x)=∫ x in Ioi (0:ℝ),betaRadialDensity n j x*g x :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ => he x
  rw [hI] at hJ
  rw [hJ]
  unfold betaRadialFactor
  dsimp only [n,k]
  ring

theorem positive_beta_real_mass {d : ℕ} (hd : 0<d) (j : ℕ) (hj : alpha (d+1)<(j:ℝ)+1) {a : ℝ} (ha : 0<a) :
    (∫ v : constrainedPlane d,betaRealKernel d j a v ∂independentMeasure d)=(physicalBetaPeriod d j (a:ℂ)).re ∧
       0<(physicalBetaPeriod d j (a:ℂ)).re := by
  have he (v : constrainedPlane d) : physicalBetaKernel d j (a:ℂ) v=(betaRealKernel d j a v:ℂ) := by
    unfold physicalBetaKernel betaRealKernel
    push_cast
    rfl
  have hi : physicalBetaPeriod d j (a:ℂ)=(↑(∫ v : constrainedPlane d,betaRealKernel d j a v ∂independentMeasure d):ℂ) := by
    unfold physicalBetaPeriod
    simp_rw [he]
    exact integral_ofReal
  refine ⟨by rw [hi];rfl,?_⟩
  rw [physical_beta_split hd j hj (h:=(a:ℂ)) ha,
    show -(alpha (d+1):ℂ)=((-(alpha (d+1)):ℝ):ℂ) by push_cast;rfl, ←Complex.ofReal_cpow ha.le,←Complex.ofReal_mul]
  exact mul_pos (betaPrefactor_pos (by omega) hj) (Real.rpow_pos_of_pos ha _)

theorem beta_joint_one {d : ℕ} (hd : 0<d) (j : ℕ) (a : ℝ) :
    betaJointTest d j a (fun _ => 1) (fun _ => 1)=
      ∫ v : constrainedPlane d,betaRealKernel d j a v ∂independentMeasure d := by
  unfold betaJointTest
  apply integral_congr_ae
  obtain ⟨v,hv,_⟩ := exists_planeVandermonde_pos hd
  let : Nontrivial (constrainedPlane d) := ⟨⟨v,0,hv⟩⟩
  have hn : (independentMeasure d) ({0}:Set (constrainedPlane d))=0 := measure_singleton _
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hn] with x hx
  have hx' : x≠0 := hx
  simp [angularLift,hx']

theorem physical_radial_angular_law {d : ℕ} (hd : 0<d) (j : ℕ) (hj : alpha (d+1)<(j:ℝ)+1) {a : ℝ} (ha : 0<a) :
    0<(∫ x in Ioi (0:ℝ),betaRadialDensity (d+1) j x) ∧
    ∀ g : ℝ→ℝ,∀ φ : AngularSphere d→ℝ,
      betaJointTest d j a g φ/(physicalBetaPeriod d j (a:ℂ)).re =
        (∫ θ : AngularSphere d,φ θ ∂angularLaw d)*
        ((∫ x in Ioi (0:ℝ),betaRadialDensity (d+1) j x*g x)/(∫ x in Ioi (0:ℝ),betaRadialDensity (d+1) j x)) := by
  let b := betaRadialFactor (d+1) j a
  let A := ∫ θ : AngularSphere d,angularWeight θ ∂angularSurface d
  let R := ∫ x in Ioi (0:ℝ),betaRadialDensity (d+1) j x
  obtain ⟨he,hp⟩ := positive_beta_real_mass hd j hj ha
  have h0 := beta_joint_factor hd j ha (fun _ => 1) (fun _ => 1)
  simp only [mul_one,beta_joint_one hd,he] at h0
  change (physicalBetaPeriod d j (a:ℂ)).re=A*b*R at h0
  have hA : 0<A := by
    obtain ⟨θ,hθ⟩ := exists_angularWeight_pos hd
    exact integral_pos_of_integrable_nonneg_nonzero (continuous_angularWeight d) (angularWeight_integrable d) angularWeight_nonneg hθ.ne'
  have hb : 0<b := by
    have hτ := IsingBulk.Anisotropic.NegativeDominance.tau_pos (d+1) (by omega)
    have hk := beta_scale_pos (n:=d+1) (by omega) ha
    dsimp [b,betaRadialFactor];positivity
  have hR : 0<R := by rw [h0] at hp;exact pos_of_mul_pos_right hp (mul_pos hA hb).le
  refine ⟨hR,?_⟩
  intro g φ
  rw [beta_joint_factor hd j ha g φ,h0,angular_test_normalization]
  change _*b*_/(A*b*R)=_ / A * (_/R)
  field_simp [hA.ne',hb.ne',hR.ne']
  exact mul_comm _ _

end
end LinIsing.UISDC.Negative
