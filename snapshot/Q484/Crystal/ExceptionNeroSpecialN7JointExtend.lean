import Q484.Crystal.ExceptionNeroSpecialN7JointNat
import Q484.Crystal.ExceptionNeroSpecialN7Comparison
import Q484.Crystal.ExceptionNeroSpecialN7Extend
import Q484.Crystal.ExceptionNeroSpecialN7SrcCoordinates
open CategoryTheory MonoidalCategory AlgebraicGeometry MulOpposite
open scoped TensorProduct CategoryTheory.MonObj
namespace Q484.Crystal.NeroFirstCopy
universe u v
variable {M : Type u} [Category.{v} M]
    {L : Type} [Field L] [IsAlgClosed L] [DecidableEq L] [Infinite L]
    {k K : Type} [Field k] [Field K] [Algebra k K]
    {E V H D B W : Type} [AddCommGroup E] [Module k E] [AddCommGroup V] [Module k V]
    [AddCommGroup H] [Module K H] [Ring D] [AddCommGroup B] [Module k B]
    [AddCommGroup W] [Module K W]
local notation "U" => 𝟙_ (Over (Spec (CommRingCat.of L)))
set_option maxHeartbeats 3600000
theorem specialN7JointExtend
    (red : M ⥤ Over (Spec (.of L))) (crys : (Over (Spec (.of L)))ᵒᵖ ⥤ ModuleCat.{0} K)
    (d : Mᵒᵖ ⥤ ModuleCat.{0} k) (compare : red.op ⋙ crys ≅ d ⋙ specialN7Extend k K)
    {S T : M} (f : S ⟶ T) {X Y : Over (Spec (.of L))} [GrpObj Y]
    [LocallyOfFiniteType Y.hom] [AlgebraicGeometry.IsReduced Y.left] [IsSeparated Y.hom]
    (m : red.obj S ≅ X) (phi : X ≅ Y) (n : red.obj T ≅ Y)
    (xc : crys.obj (Opposite.op X) ≃ₗ[K] W)
    (yc : crys.obj (Opposite.op Y) ≃ₗ[K] H)
    (a : d.obj (Opposite.op S) ≃ₗ[k] V)
    (b : d.obj (Opposite.op T) ≃ₗ[k] E)
    (src : W ≃ₗ[K] (K ⊗[k] B)) (changeBasis : V ≃ₗ[k] B)
    (x : H ≃ₗ[K] (K ⊗[k] V)) (y : H ≃ₗ[K] (K ⊗[k] E))
    (q : E →ₗ[k] V)
    (ordinary : src = specialN7Comparison red crys (d ⋙ specialN7Extend k K) compare m xc
      (specialN7SrcCoordinates (LinearEquiv.baseChange k K _ _ a) changeBasis))
    (source : x = specialN7Comparison red crys (d ⋙ specialN7Extend k K) compare
      (m.trans phi) yc (LinearEquiv.baseChange k K _ _ a))
    (target : y = specialN7Comparison red crys (d ⋙ specialN7Extend k K) compare
      n yc (LinearEquiv.baseChange k K _ _ b))
    (h : q = a.toLinearMap.comp ((d.map f.op).hom.comp b.symm.toLinearMap))
    (D₀ : WeierstrassCurve.Affine L) [D₀.IsElliptic]
    (pt : (U ⟶ Y) ≃* Multiplicative D₀.Point)
    (inclD : traceEndRing D₀ →+* D) (ζ j : traceEndRing D₀) (p : Dᵐᵒᵖ →+* Module.End K H)
    (geo : ∀ r : traceEndRing D₀, ∃ c : Y ⟶ Y,
      (∀ P : U ⟶ Y, (pt (P ≫ c)).toAdd = r.val (pt P).toAdd) ∧
      specialN7Read crys yc yc c = p (op (inclD r)))
    (l : Fin 4)
    (values : ∀ P : U ⟶ red.obj S, (pt (P ≫ red.map f ≫ n.hom)).toAdd =
      (firstQuotientArrow (2*ζ+1) j l).val (pt (P ≫ (m.trans phi).hom)).toAdd) :
    (∀ z, changeBasis.toLinearMap.baseChange K (x z) =
      src (specialN7Red crys xc yc phi z)) ∧
    (∀ z, q.baseChange K (y z) =
      x (p (op (firstQuotientArrow (2*inclD ζ+1) (inclD j) l)) z)) := by
  subst src
  subst x
  subst y
  exact specialN7JointNat red crys (d ⋙ specialN7Extend k K) compare f m phi n xc yc
    (LinearEquiv.baseChange k K _ _ a) (LinearEquiv.baseChange k K _ _ b) _ changeBasis _ _ q
    (specialN7ComparisonApply red crys _ compare m xc
      (specialN7SrcCoordinates (LinearEquiv.baseChange k K _ _ a) changeBasis))
    (specialN7ComparisonApply red crys _ compare (m.trans phi) yc (LinearEquiv.baseChange k K _ _ a))
    (specialN7ComparisonApply red crys _ compare n yc (LinearEquiv.baseChange k K _ _ b))
    (specialN7ExtendPull (K := K) d f a b q h) D₀ pt inclD ζ j p geo l values

#print axioms specialN7JointExtend
end Q484.Crystal.NeroFirstCopy
