import Q484.Crystal.ExceptionNeroSpecialN7MarkedSquare
import Q484.Crystal.ExceptionNeroSpecialN7FourMap
open CategoryTheory MonoidalCategory AlgebraicGeometry MulOpposite
open scoped TensorProduct CategoryTheory.MonObj
namespace Q484.Crystal.NeroFirstCopy
universe u v
variable {M : Type u} [Category.{v} M]
    {L : Type} [Field L] [IsAlgClosed L] [DecidableEq L] [Infinite L]
    {k K : Type} [Field k] [Field K] [Algebra k K]
    {E V H D : Type} [AddCommGroup E] [Module k E] [AddCommGroup V] [Module k V]
    [AddCommGroup H] [Module K H] [Ring D]
local notation "U" => 𝟙_ (Over (Spec (CommRingCat.of L)))
set_option maxHeartbeats 2600000
theorem specialN7FourNat
    (red : M ⥤ Over (Spec (.of L))) (crys : (Over (Spec (.of L)))ᵒᵖ ⥤ ModuleCat.{0} K)
    (dR : Mᵒᵖ ⥤ ModuleCat.{0} K) (compare : red.op ⋙ crys ≅ dR)
    {S T : M} (f : S ⟶ T) {Y : Over (Spec (.of L))} [GrpObj Y]
    [LocallyOfFiniteType Y.hom] [AlgebraicGeometry.IsReduced Y.left] [IsSeparated Y.hom]
    (m : red.obj S ≅ Y) (n : red.obj T ≅ Y)
    (yc : crys.obj (Opposite.op Y) ≃ₗ[K] H)
    (a : dR.obj (Opposite.op S) ≃ₗ[K] (K ⊗[k] V))
    (b : dR.obj (Opposite.op T) ≃ₗ[K] (K ⊗[k] E))
    (x : H ≃ₗ[K] (K ⊗[k] V)) (y : H ≃ₗ[K] (K ⊗[k] E))
    (q : E →ₗ[k] V)
    (source : ∀ w, x (yc w) = a ((compare.hom.app (Opposite.op S)).hom
      ((crys.map m.hom.op).hom w)))
    (target : ∀ w, y (yc w) = b ((compare.hom.app (Opposite.op T)).hom
      ((crys.map n.hom.op).hom w)))
    (generic : ∀ v, q.baseChange K (b v) = a ((dR.map f.op).hom v))
    (W : WeierstrassCurve.Affine L) [W.IsElliptic]
    (pt : (U ⟶ Y) ≃* Multiplicative W.Point)
    (inclD : traceEndRing W →+* D) (ζ j : traceEndRing W) (p : Dᵐᵒᵖ →+* Module.End K H)
    (geo : ∀ r : traceEndRing W, ∃ c : Y ⟶ Y,
      (∀ P : U ⟶ Y, (pt (P ≫ c)).toAdd = r.val (pt P).toAdd) ∧
      specialN7Read crys yc yc c = p (op (inclD r)))
    (l : Fin 4)
    (values : ∀ P : U ⟶ red.obj S, (pt (P ≫ red.map f ≫ n.hom)).toAdd =
      (firstQuotientArrow (2*ζ+1) j l).val (pt (P ≫ m.hom)).toAdd)
    (z : H) : q.baseChange K (y z) =
      x (p (op (firstQuotientArrow (2*inclD ζ+1) (inclD j) l)) z) := by
  obtain ⟨c,hc,read⟩ := geo (firstQuotientArrow (2*ζ+1) j l)
  have sq := specialN7MarkedSquare red f m n W pt _ c hc values
  have eq := specialN7MarkedPull red crys dR compare f m n c sq yc a b x y q source target generic z
  rw [read, specialN7FourMap inclD ζ j l] at eq
  exact eq
#print axioms specialN7FourNat
end Q484.Crystal.NeroFirstCopy
