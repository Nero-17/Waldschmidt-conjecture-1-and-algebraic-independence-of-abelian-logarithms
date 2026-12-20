import Q484.HeightFull.N6MilnePlaneSource
import Q484.HeightFull.N6DenseAtlasSupply
import Q484.HeightFull.N6OriginData

namespace Q484.HeightFull
open Q484.Curve Q484.Main Q484.JointCrystal Q484.Height Q484.Height.IntegralTorus Q484.Height.MarkedProjection

def N6RawOrigin {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (g₂ g₃ : K) : Prop :=
  ∀ h : (markedShort g₂ g₃).IsElliptic, letI := h
    N6MilnePlaneSource g₂ g₃ ∧ N6DenseAtlasSource g₂ g₃

theorem n6RawOrigin {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (g₂ g₃ : K)
    (raw : N6RawOrigin g₂ g₃) : N6OriginData g₂ g₃ := by
  intro h
  letI := h
  exact ⟨n6MilnePlaneSource g₂ g₃ (raw h).1, n6DenseAtlasSupply g₂ g₃ (raw h).2⟩

#print axioms n6RawOrigin
end Q484.HeightFull
