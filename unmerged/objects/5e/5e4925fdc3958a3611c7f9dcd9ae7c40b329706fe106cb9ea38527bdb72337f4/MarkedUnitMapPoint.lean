import Q484.HeightFull.AbscissaPoint
import Q484.HeightFull.AbscissaShort
import Q484.HeightFull.MarkedUnitPointSlope

namespace Q484.HeightFull
open Q484.Height WeierstrassCurve.Affine
open scoped Classical
variable {F L : Type} [Field F] [Field L]

theorem markedMapExists (σ : F →+* L) (g₂ g₃ : F) :
    ∃ ι : (markedShort g₂ g₃).Point →+ (markedShort (σ g₂) (σ g₃)).Point,
      Function.Injective ι ∧ (∀ P, markedX (ι P) = σ (markedX P)) ∧
        (∀ P, markedY (ι P) = σ (markedY P)) := by
  rw [← markedShort_map σ g₂ g₃]
  refine ⟨abscissaPoint _ σ, abscissaPoint_injective _ σ, ?_, ?_⟩
  · intro P
    rw [markedX_eq_affineCoords, markedX_eq_affineCoords]
    exact abscissaPoint_coords _ σ P
  · intro P
    cases P with
    | zero => exact (map_zero σ).symm
    | some x y _ =>
      change 2 * σ y = σ (2*y)
      rw [map_mul,map_ofNat]

noncomputable def markedMapPoint (σ : F →+* L) (g₂ g₃ : F) :
    (markedShort g₂ g₃).Point →+ (markedShort (σ g₂) (σ g₃)).Point :=
  (markedMapExists σ g₂ g₃).choose

theorem markedMapPoint_injective (σ : F →+* L) (g₂ g₃ : F) :
    Function.Injective (markedMapPoint σ g₂ g₃) :=
  (markedMapExists σ g₂ g₃).choose_spec.1

theorem markedMapPoint_X (σ : F →+* L) {g₂ g₃ : F} (P : (markedShort g₂ g₃).Point) :
    markedX (markedMapPoint σ g₂ g₃ P) = σ (markedX P) :=
  (markedMapExists σ g₂ g₃).choose_spec.2.1 P

theorem markedMapPoint_Y (σ : F →+* L) {g₂ g₃ : F} (P : (markedShort g₂ g₃).Point) :
    markedY (markedMapPoint σ g₂ g₃ P) = σ (markedY P) :=
  (markedMapExists σ g₂ g₃).choose_spec.2.2 P

#print axioms markedMapPoint_injective
#print axioms markedMapPoint_X
#print axioms markedMapPoint_Y
end Q484.HeightFull
