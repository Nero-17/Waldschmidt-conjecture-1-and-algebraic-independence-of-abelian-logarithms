import Q484.Crystal.ExceptionNeroReadAnti
import Q484.Crystal.ExceptionNeroRationalOpp
import Q484.Crystal.ExceptionNeroQuatBasis
import Q484.Crystal.ExceptionNeroQuatInjective
import Q484.Crystal.ExceptionNeroChartRepresentation
import Q484.Crystal.ExceptionNeroSpecialN7Action

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped TensorProduct
namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
variable {L K H D : Type} [Field L] [IsAlgClosed L] [DecidableEq L] [Infinite L]
    [Field K] [CharZero K] [AddCommGroup H] [Module K H] [Nontrivial H]
    [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D]
    {A : Over (Spec (.of L))} [GrpObj A]
    [LocallyOfFiniteType A.hom] [AlgebraicGeometry.IsReduced A.left] [IsSeparated A.hom]
local notation "T" => 𝟙_ (Over (Spec (CommRingCat.of L)))

theorem faithfulRead
    (F : (Over (Spec (.of L)))ᵒᵖ ⥤ ModuleCat.{0} K)
    (x : F.obj (Opposite.op A) ≃ₗ[K] H)
    (V : WeierstrassCurve.Affine L) [V.IsElliptic]
    (pt : (T ⟶ A) ≃* Multiplicative V.Point)
    (realize : ∀ s : traceEndRing V, ∃! f : A ⟶ A, IsMonHom f ∧
      ∀ q : T ⟶ A, (pt (q ≫ f)).toAdd = s.val (pt q).toAdd)
    (primitive : (F.map (MonObj.mul : A ⊗ A ⟶ A).op).hom =
      (F.map (fst A A).op).hom + (F.map (snd A A).op).hom)
    (i : traceEndRing V →+* D) (e : (traceEndRing V ⊗[ℤ] ℚ) ≃+ D)
    (agree : ∀ s, e (s ⊗ₜ[ℤ] (1 : ℚ)) = i s)
    (dim : Module.finrank ℚ D = 4) (w j : D) (hw : w^2 = -3)
    (hj : j^2 = -1) (ha : j*w = -(w*j)) :
    ∃ p : Dᵐᵒᵖ →+* Module.End K H, Function.Injective p ∧
      ∀ s : traceEndRing V, ∃ c : A ⟶ A,
        (∀ q : T ⟶ A, (pt (q ≫ c)).toAdd = s.val (pt q).toAdd) ∧
        specialN7Read F x x c = p (MulOpposite.op (i s)) := by
  letI : Algebra ℚ (Module.End K H) := Algebra.compHom (Module.End K H) (algebraMap ℚ K)
  obtain ⟨g,_,h,one,mul,add⟩ := traceChartRepresentation V pt realize
  obtain ⟨a,haction⟩ := specialN7Act F x V pt g h add primitive
  have read (s : traceEndRing V) := haction s (g s) (h s)
  obtain ⟨h1,hm⟩ := specialN7ReadAnti F x g one mul a read
  obtain ⟨p,hp⟩ := rationalOpp a e i agree h1 hm
  refine ⟨p,quatInjective w j hw hj ha (quatBasis dim w j hw hj ha) p,?_⟩
  exact fun s => ⟨g s,h s,(read s).trans (hp s).symm⟩

#print axioms faithfulRead
end Q484.Crystal.NeroFirstCopy
