import Q484.Crystal.ExceptionNeroSpecialN7FourNat
import Q484.Crystal.ExceptionNeroSpecialN7MarkedNat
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
theorem specialN7JointNat
    (red : M ⥤ Over (Spec (.of L))) (crys : (Over (Spec (.of L)))ᵒᵖ ⥤ ModuleCat.{0} K)
    (dR : Mᵒᵖ ⥤ ModuleCat.{0} K) (compare : red.op ⋙ crys ≅ dR)
    {S T : M} (f : S ⟶ T) {X Y : Over (Spec (.of L))} [GrpObj Y]
    [LocallyOfFiniteType Y.hom] [AlgebraicGeometry.IsReduced Y.left] [IsSeparated Y.hom]
    (m : red.obj S ≅ X) (phi : X ≅ Y) (n : red.obj T ≅ Y)
    (xc : crys.obj (Opposite.op X) ≃ₗ[K] W)
    (yc : crys.obj (Opposite.op Y) ≃ₗ[K] H)
    (a : dR.obj (Opposite.op S) ≃ₗ[K] (K ⊗[k] V))
    (b : dR.obj (Opposite.op T) ≃ₗ[K] (K ⊗[k] E))
    (src : W ≃ₗ[K] (K ⊗[k] B)) (changeBasis : V ≃ₗ[k] B)
    (x : H ≃ₗ[K] (K ⊗[k] V)) (y : H ≃ₗ[K] (K ⊗[k] E))
    (q : E →ₗ[k] V)
    (ordinary : ∀ w, src (xc w) = changeBasis.toLinearMap.baseChange K
      (a ((compare.hom.app (Opposite.op S)).hom ((crys.map m.hom.op).hom w))))
    (source : ∀ w, x (yc w) = a ((compare.hom.app (Opposite.op S)).hom
      ((crys.map (m.trans phi).hom.op).hom w)))
    (target : ∀ w, y (yc w) = b ((compare.hom.app (Opposite.op T)).hom
      ((crys.map n.hom.op).hom w)))
    (generic : ∀ v, q.baseChange K (b v) = a ((dR.map f.op).hom v))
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
  refine ⟨?_, specialN7FourNat red crys dR compare f (m.trans phi) n yc a b x y q
    source target generic D₀ pt inclD ζ j p geo l values⟩
  intro z
  obtain ⟨w,rfl⟩ := yc.surjective z
  rw [source, Iso.trans_hom, op_comp, Functor.map_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply, specialN7RedApply]
  simp only [specialN7Read, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, ordinary]

#print axioms specialN7JointNat
end Q484.Crystal.NeroFirstCopy
