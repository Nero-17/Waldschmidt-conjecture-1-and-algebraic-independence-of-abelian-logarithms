import Q484.HeightFull.LineKernel
import Q484.HeightFull.LineGroup
import Q484.HeightFull.LineUnits
import Q484.HeightFull.TorusProduct

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open Q484.Geometry IntegralTorus
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000

variable {O J : Type} [CommRing O] {G Z : Over (Spec (.of O))}
  [GrpObj Z] [IsCommMonObj Z]

theorem product_extension (π : G ⟶ Z) (L : J → Over Z.left)
    (lp : ∀ j, Over.mk π.left ⟶ L j)
    (lf : IsLimit (Fan.mk (f := L) (Over.mk π.left) lp))
    [∀ j, GrpObj (lineFactor Z (L j))] [∀ j, IsCommMonObj (lineFactor Z (L j))]
    [∀ j, IsMonHom (lineProjection Z (L j))]
    (incl : ∀ j, schemeTorus O Unit ⟶ lineFactor Z (L j))
    (sq : ∀ j, IsPullback (incl j) (lineBase _) (lineProjection Z (L j)) 1)
    {D : Over (Spec (.of O))} {A : Type} [AddCommGroup A]
    (u : (J → A) → (D ⟶ schemeTorus O J)) (u₁ : A → (D ⟶ schemeTorus O Unit))
    (hu : ∀ z j, u z ≫ torusProjection O J j = u₁ (z j))
    (mul : ∀ j a b, u₁ (a+b) ≫ incl j = (u₁ a ≫ incl j) * (u₁ b ≫ incl j)) :
    ∃ _ : GrpObj G, IsCommMonObj G ∧ IsMonHom π ∧ (∀ j, IsMonHom (lineComponent π (lp j))) ∧
      ∃ c : schemeTorus O J ⟶ G, IsPullback c (lineBase _) π 1 ∧
        (∀ j, c ≫ lineComponent π (lp j) = torusProjection O J j ≫ incl j) ∧
        ∃ i : (J → A) →+ schemePoints G D, ∀ z, (i z).toMul = u z ≫ c := by
  obtain ⟨grp,comm,proj,comp⟩ := lineProduct_group π L lp lf
  obtain ⟨c,hc,hpr⟩ := lineProduct_kernel (M := fun _ : J => schemeTorus O Unit)
    π L lp lf (torusProjection O J) (torusFan O J) incl (fun _ => lineBase _) sq
  exact ⟨grp,comm,proj,comp,c,hc,hpr,lineProduct_units (M := fun _ : J => schemeTorus O Unit)
    π L lp lf c _ hc (torusProjection O J) incl hpr u (fun _ => u₁) hu mul⟩

end Q484.Height
