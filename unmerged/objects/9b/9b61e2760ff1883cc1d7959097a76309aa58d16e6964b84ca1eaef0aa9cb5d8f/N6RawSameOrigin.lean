import Q484.HeightFull.N6MilnePlaneSource
import Q484.HeightFull.N6DenseShortOrigin
import Q484.HeightFull.N6OriginData

namespace Q484.HeightFull
open Q484.Curve Q484.Main Q484.JointCrystal Q484.Height Q484.Height.IntegralTorus Q484.Height.MarkedProjection

def N6RawSameOrigin {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (g₂ g₃ : K) : Prop :=
  ∀ h : (markedShort g₂ g₃).IsElliptic, letI := h
    N6MilnePlaneSource g₂ g₃ ∧ N6DenseShortSource g₂ g₃

theorem n6RawSameOrigin {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (g₂ g₃ : K)
    (raw : N6RawSameOrigin g₂ g₃) : N6OriginData g₂ g₃ := by
  intro h
  letI := h
  obtain ⟨⟨jin,formula⟩,atlas⟩ := raw h
  have plane : N6MilnePlaneSource g₂ g₃ := ⟨jin,formula⟩
  exact ⟨n6MilnePlaneSource g₂ g₃ plane, n6DenseShortOrigin g₂ g₃ plane atlas⟩

#print axioms n6RawSameOrigin
end Q484.HeightFull


