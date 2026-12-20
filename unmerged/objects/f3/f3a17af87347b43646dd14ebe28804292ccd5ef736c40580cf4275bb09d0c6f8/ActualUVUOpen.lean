import Q484.HeightFull.ActualUVU

namespace Q484.HeightFull
set_option maxHeartbeats 1200000

theorem actualUVUOpen {R : Type} [CommRing R] (A B s w x y : R)
    (hw : w*(1-A*s*w-B*w^2)=s^3) :
    let D := 1-A*s*w-B*w^2-x*s^2
    (∀ ψ : R →+* ℂ, ψ s = 0 → ψ w = 0 → ψ D = 1) ∧
    let ι := algebraMap R (Localization.Away D)
    ∃ z : Localization.Away D, (∃ t, z=ι s*t) ∧
      ∀ (φ : Localization.Away D →+* ℂ) (X Y : ℂ),
      φ (ι s)=X*φ (ι w) → Y*φ (ι w)= -1 → X ≠ φ (ι x) →
      -((Y-φ (ι y))/(X-φ (ι x)))-1/φ (ι s)=φ z ∧
      -((φ (ι y)-Y)/(φ (ι x)-X))-1/φ (ι s)=φ z := by
  intro D
  constructor
  · intro ψ hs hw₀
    simp [D,hs,hw₀]
  · intro ι
    apply actualUVU (ι A) (ι B) (ι s) (ι w) (ι x) (ι y)
    · simpa only [map_mul,map_pow,map_sub,map_one] using congrArg ι hw
    · have hu : IsUnit (ι D) := IsLocalization.map_units (Localization.Away D)
        (⟨D,1, pow_one D⟩ : Submonoid.powers D)
      simpa only [D,map_mul,map_pow,map_sub,map_one] using hu

#print axioms actualUVUOpen
end Q484.HeightFull
