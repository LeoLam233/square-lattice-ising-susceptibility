import IsingCommon.UISDCSpectrumPrincipalRoot

open Set

namespace LinIsing.UISDC.SpectralLens

/-- A continuous choice of square root is determined on a connected set by its
value at one point as long as the radicand is nonzero. -/
theorem normalized_root_unique {X : Type*} [TopologicalSpace X] {U : Set X}
    (hc : IsPreconnected U) {g h : X → ℂ} (hg : ContinuousOn g U) (hh : ContinuousOn h U)
    (hn : ∀ x ∈ U, h x ≠ 0) (hsq : ∀ x ∈ U, g x ^ 2 = h x ^ 2)
    {x₀ : X} (hx₀ : x₀ ∈ U) (hseed : g x₀ = h x₀) : EqOn g h U := by
  let L : Set ℂ := (fun x => g x / h x) '' U
  have hL : IsPreconnected L := hc.image _ (hg.div hh hn)
  have hone : (1 : ℂ) ∈ L := ⟨x₀, hx₀, by simp [hseed, hn x₀ hx₀]⟩
  have hsub : L ⊆ ({1} : Set ℂ) ∪ {-1} := by
    rintro _ ⟨x, hx, rfl⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq x hx) with heq | heq
    · exact Or.inl (by simp [heq, hn x hx])
    · exact Or.inr (by simp [heq, hn x hx])
  intro x hx
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq x hx) with plus | minus
  · exact plus
  · have hminus : (-1 : ℂ) ∈ L := ⟨x, hx, by simp [minus, hn x hx]⟩
    obtain ⟨u, _, h₁, h₂⟩ := isPreconnected_closed_iff.mp hL ({1} : Set ℂ) {-1}
      isClosed_singleton isClosed_singleton hsub ⟨1, hone, rfl⟩ ⟨-1, hminus, rfl⟩
    have h₁' : u = 1 := h₁
    have h₂' : u = -1 := h₂
    have hbad : (1 : ℂ) = -1 := h₁'.symm.trans h₂'
    norm_num at hbad

end LinIsing.UISDC.SpectralLens
