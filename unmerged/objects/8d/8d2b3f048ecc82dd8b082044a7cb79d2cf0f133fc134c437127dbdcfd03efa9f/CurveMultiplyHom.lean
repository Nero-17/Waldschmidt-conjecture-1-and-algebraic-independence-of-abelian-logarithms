import Q484.JointCrystal.CurveMonHom
import Q484.Geometry.AbelianTopology

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry

theorem curve_multiply_hom {L : Type} [Field L] (A : AbelianVariety L) (N : ℕ) :
    IsMonHom (A.multiplication (N : ℤ)) := by
  unfold AbelianVariety.multiplication
  rw [natCast_zsmul]
  induction N with
  | zero =>
    rw [zero_smul]
    change IsMonHom (1 : A.variety ⟶ A.variety)
    infer_instance
  | succ N ih =>
    rw [succ_nsmul]
    letI := ih
    exact curve_mon_hom_mul (N • Additive.ofMul (𝟙 A.variety)).toMul (𝟙 A.variety)

end Q484.JointCrystal
