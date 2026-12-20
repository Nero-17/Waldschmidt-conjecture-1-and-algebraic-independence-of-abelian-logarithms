import Q484.HeightFull.ActualBostPicBridge

namespace Q484.HeightFull
open Q484.Curve Q484.Main Q484.JointCrystal Q484.Height Q484.Height.IntegralTorus Q484.Height.MarkedProjection

def N6OriginData {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (g₂ g₃ : K) : Prop :=
  ∀ h : (markedShort g₂ g₃).IsElliptic, letI := h
    PicMilnePlane g₂ g₃ ∧ ActualBostOriginAtlas g₂ g₃

end Q484.HeightFull

