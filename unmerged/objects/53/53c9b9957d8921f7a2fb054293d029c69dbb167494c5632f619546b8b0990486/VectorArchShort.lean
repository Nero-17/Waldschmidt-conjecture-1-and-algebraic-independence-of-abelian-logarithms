import Q484.HeightFull.MarkedCurvePoints
namespace Q484.HeightFull
variable {L : Type} [Field L] [CharZero L] (g₂ g₃ : L)

theorem vectorArchShort :
    let W := markedShort g₂ g₃
    W.a₁ = 0 ∧ W.a₂ = 0 ∧ W.a₃ = 0 ∧ -4 * W.a₄ = g₂ ∧ -4 * W.a₆ = g₃ := by
  refine ⟨rfl,rfl,rfl,?_,?_⟩ <;> simp only [markedShort] <;> ring

theorem vectorArchShortElliptic [(markedShort g₂ g₃).IsElliptic] (σ : L →+* ℂ) :
    letI := σ.toAlgebra
    (((markedShort g₂ g₃).baseChange L).baseChange ℂ).IsElliptic := by
  letI := σ.toAlgebra
  constructor
  simp only [WeierstrassCurve.baseChange,WeierstrassCurve.map_Δ]
  exact ((WeierstrassCurve.IsElliptic.isUnit (W := markedShort g₂ g₃)).map
    (algebraMap L L)).map (algebraMap L ℂ)

theorem vectorArchShortAt (σ : L →+* ℂ) :
    letI := σ.toAlgebra
    let W := ((markedShort g₂ g₃).baseChange L).baseChange ℂ
    W.a₁ = 0 ∧ W.a₂ = 0 ∧ W.a₃ = 0 ∧ -4 * W.a₄ = σ g₂ ∧ -4 * W.a₆ = σ g₃ := by
  letI := σ.toAlgebra
  obtain ⟨h₁,h₂,h₃,h₄,h₆⟩ := vectorArchShort g₂ g₃
  have h₄' := congrArg σ h₄
  have h₆' := congrArg σ h₆
  simp only [map_mul,map_neg,map_ofNat] at h₄' h₆'
  simp only [WeierstrassCurve.baseChange,WeierstrassCurve.map,show algebraMap L L = RingHom.id L from rfl,
    RingHom.id_apply,RingHom.algebraMap_toAlgebra,h₁,h₂,h₃,map_zero]
  exact ⟨trivial,trivial,trivial,h₄',h₆'⟩

#print axioms vectorArchShort
#print axioms vectorArchShortElliptic
#print axioms vectorArchShortAt
end Q484.HeightFull
