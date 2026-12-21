import Mathlib
open CategoryTheory AlgebraicGeometry
namespace Q484.Main

theorem jtPreimageSquare {X Y : Scheme} (f : X ⟶ Y) (V : Y.Opens) :
    IsPullback (f ∣_ V) (f ⁻¹ᵁ V).ι V.ι f := by
  first
  | exact isPullback_morphismRestrict f V
  | exact (isPullback_morphismRestrict f V).flip
  | exact Scheme.Hom.isPullback_restrict f V
  | exact (Scheme.Hom.isPullback_restrict f V).flip
  | exact morphismRestrict_isPullback f V
  | exact (morphismRestrict_isPullback f V).flip

#print axioms jtPreimageSquare
end Q484.Main
