import Q484.HeightFull.ActualBostFactorRelN7
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
  {A : AbelianVariety K} [CharZero K] [IsAlgClosed L]
  {U : VectorExtension (actualBostGeomBaseN7 A L)} {E F : VectorExtension A}
  (p : ActualBostTestArrowN7 U E) (q : ActualBostTestArrowN7 U F)
  (a : Fin F.degree → L) (hd : E.degree = 1)

theorem actualBostFactorPullN7 {T R : Over (Spec (.of K))} {s x y}
    (h : actualBostFactorRelN7 p q a hd (T := T) s x y) (j : R ⟶ T) :
    actualBostFactorRelN7 p q a hd (j ≫ s) (j ≫ x) (j ≫ y) := by
  obtain ⟨u,w,hx,hy⟩ := h
  refine ⟨actualBostRestrictN7 j s ≫ u, fun i => j.left.appTop (w i), ?_, ?_⟩
  · change x = p.app s u * (E.kernel T w).toMul at hx
    have hk := congrArg Additive.toMul (E.natural j w)
    change j ≫ (E.kernel T w).toMul = _ at hk
    rw [hx, MonObj.comp_mul, p.natural, hk]
    rfl
  · let v : Fin F.degree → Γ(T.left,⊤) :=
      fun i => w ⟨0,by omega⟩ * s.left.appTop ((Scheme.ΓSpecIso (.of L)).inv (a i))
    change y = q.app s u * (F.kernel T v).toMul at hy
    have hk := congrArg Additive.toMul (F.natural j v)
    change j ≫ (F.kernel T v).toMul = _ at hk
    rw [hy, MonObj.comp_mul, q.natural, hk]
    simp only [v, map_mul, Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    <;> rfl

#print axioms actualBostFactorPullN7
end Q484.HeightFull
