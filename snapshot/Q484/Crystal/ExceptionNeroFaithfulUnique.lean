import Q484.Crystal.ExceptionNeroFaithfulRead
import Q484.Crystal.ExceptionNeroRationalMul
import Q484.Crystal.ExceptionNeroSpecialN7PointExt

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped TensorProduct
namespace Q484.Crystal.NeroFirstCopy
variable {L K H D : Type} [Field L] [IsAlgClosed L] [DecidableEq L] [Infinite L]
    [Field K] [CharZero K] [AddCommGroup H] [Module K H]
    [Ring D] [Algebra ℚ D]
    {A : Over (Spec (.of L))} [GrpObj A]
    [LocallyOfFiniteType A.hom] [AlgebraicGeometry.IsReduced A.left] [IsSeparated A.hom]
local notation "T" => 𝟙_ (Over (Spec (CommRingCat.of L)))

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
theorem faithfulUnique
    (F : (Over (Spec (.of L)))ᵒᵖ ⥤ ModuleCat.{0} K)
    (x : F.obj (Opposite.op A) ≃ₗ[K] H)
    (V : WeierstrassCurve.Affine L) [V.IsElliptic]
    (pt : (T ⟶ A) ≃* Multiplicative V.Point)
    (i : traceEndRing V →+* D) (e : (traceEndRing V ⊗[ℤ] ℚ) ≃+ D)
    (agree : ∀ s, e (s ⊗ₜ[ℤ] (1 : ℚ)) = i s)
    (p p' : Dᵐᵒᵖ →+* Module.End K H)
    (hp : ∀ s : traceEndRing V, ∃ c : A ⟶ A,
      (∀ q : T ⟶ A, (pt (q ≫ c)).toAdd = s.val (pt q).toAdd) ∧
      specialN7Read F x x c = p (MulOpposite.op (i s)))
    (hp' : ∀ s : traceEndRing V, ∃ c : A ⟶ A,
      (∀ q : T ⟶ A, (pt (q ≫ c)).toAdd = s.val (pt q).toAdd) ∧
      specialN7Read F x x c = p' (MulOpposite.op (i s))) : p = p' := by
  letI : Algebra ℚ (Module.End K H) := Algebra.compHom (Module.End K H) (algebraMap ℚ K)
  let r (u : Dᵐᵒᵖ →+* Module.End K H) : D →+ Module.End K H :=
    { toFun := fun d => u (MulOpposite.op d)
      map_zero' := map_zero u
      map_add' := fun a b => map_add u (MulOpposite.op a) (MulOpposite.op b) }
  have h : r p = r p' := by
    apply rationalActionUnique e i agree
    intro s
    obtain ⟨c,hc,hr⟩ := hp s
    obtain ⟨c',hc',hr'⟩ := hp' s
    have he : c = c' := by
      apply specialN7PointExt
      intro q
      exact pt.injective (Multiplicative.toAdd.injective ((hc q).trans (hc' q).symm))
    subst c'
    exact hr.symm.trans hr'
  apply RingHom.ext
  intro d
  exact DFunLike.congr_fun h d.unop

#print axioms faithfulUnique
end Q484.Crystal.NeroFirstCopy
