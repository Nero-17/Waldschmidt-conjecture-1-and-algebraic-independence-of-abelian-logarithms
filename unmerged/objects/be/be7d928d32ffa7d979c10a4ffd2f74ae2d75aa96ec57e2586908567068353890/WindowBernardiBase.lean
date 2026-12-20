import Q484.SingleCrystal.WindowIndependent

namespace Q484.Signed
open Q484.JointCrystal WeierstrassCurve.Affine
open scoped Classical

noncomputable def toK (Wint : WeierstrassCurve.Affine ℤ) (K : Type)
    [Field K] [NumberField K] [DecidableEq K] :
    BernardiRationalPoints Wint →+ Point (Wint.baseChange K) :=
  Point.map (W' := Wint) (IsScalarTower.toAlgHom ℤ ℚ K)

theorem toK_injective (Wint : WeierstrassCurve.Affine ℤ) (K : Type)
    [Field K] [NumberField K] [DecidableEq K] :
    Function.Injective (toK Wint K) :=
  Point.map_injective (W' := Wint) (IsScalarTower.toAlgHom ℤ ℚ K)

theorem windowBernardiToKIndependent
    (Wq : WeierstrassCurve.Affine ℚ) [Module.Finite ℤ Wq.Point]
    {Wint : WeierstrassCurve.Affine ℤ} (e : BernardiRationalPoints Wint ≃+ Wq.Point)
    (K : Type) [Field K] [NumberField K] [DecidableEq K] (d : ℕ) (hd : 0 < d) :
    LinearIndependent ℤ (fun i => toK Wint K (d • windowBernardiLift Wq e i)) := by
  simp only [map_nsmul]
  exact windowBernardiBaseIndependent Wq e K d hd

#print axioms toK_injective
#print axioms windowBernardiToKIndependent
end Q484.Signed
