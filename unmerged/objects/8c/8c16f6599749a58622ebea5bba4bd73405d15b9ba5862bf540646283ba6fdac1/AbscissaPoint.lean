import Q484.Crystal.AffineChart

namespace Q484.Height
open Q484.Crystal
noncomputable section
variable {F L : Type} [Field F] [Field L] [DecidableEq F] [DecidableEq L]
  (W : WeierstrassCurve.Affine F) (σ : F →+* L)

def abscissaPoint : W.Point →+ (W.map σ).toAffine.Point :=
  letI : Algebra F L := σ.toAlgebra
  WeierstrassCurve.Affine.Point.map (W' := W) (Algebra.ofId F L)

theorem abscissaPoint_injective : Function.Injective (abscissaPoint W σ) := by
  letI : Algebra F L := σ.toAlgebra
  exact WeierstrassCurve.Affine.Point.map_injective (W' := W) (Algebra.ofId F L)

theorem abscissaPoint_coords (P : W.Point) :
    affineCoords (W.map σ).toAffine (abscissaPoint W σ P) false =
      σ (affineCoords W P false) := by
  cases P with
  | zero => exact (map_zero σ).symm
  | some _ => rfl

end
#print axioms abscissaPoint_coords
#print axioms abscissaPoint_injective
end Q484.Height
