import Q484.Crystal.ExceptionNeroSpecialN7Action
import Q484.Crystal.ExceptionNeroActionFour
import Q484.Crystal.ExceptionNeroChartRepresentation

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry MulOpposite
open scoped CategoryTheory.MonObj TensorProduct
namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 3500000
variable {L K H D : Type} [Field L] [IsAlgClosed L] [DecidableEq L] [Infinite L]
    [Field K] [CharZero K] [AddCommGroup H] [Module K H] [Ring D] [Algebra ℚ D]
    (F : (Over (Spec (.of L)))ᵒᵖ ⥤ ModuleCat.{0} K)
    {A : Over (Spec (.of L))} [GrpObj A]
    (x : F.obj (Opposite.op A) ≃ₗ[K] H)
local notation "T" => 𝟙_ (Over (Spec (CommRingCat.of L)))

theorem specialN7Geo [LocallyOfFiniteType A.hom] [AlgebraicGeometry.IsReduced A.left]
    [IsSeparated A.hom] (V : WeierstrassCurve.Affine L) [V.IsElliptic]
    (pt : (T ⟶ A) ≃* Multiplicative V.Point)
    (realize : ∀ s : traceEndRing V, ∃! f : A ⟶ A, IsMonHom f ∧
      ∀ q : T ⟶ A, (pt (q ≫ f)).toAdd = s.val (pt q).toAdd)
    (primitive : (F.map (MonObj.mul : A ⊗ A ⟶ A).op).hom =
      (F.map (fst A A).op).hom + (F.map (snd A A).op).hom)
    (p : Dᵐᵒᵖ →+* Module.End K H) (inclD : traceEndRing V →+* D)
    (ratEnd : (traceEndRing V ⊗[ℤ] ℚ) ≃+ D)
    (agree : ∀ r, ratEnd (r ⊗ₜ[ℤ] (1:ℚ)) = inclD r)
    (ζ j : traceEndRing V)
    (basis : ∀ d : D, ∃ r s t u : ℚ, d = r • (1:D) + s • (2*inclD ζ+1) +
      t • inclD j + u • ((2*inclD ζ+1)*inclD j))
    (zeta : ∀ c : A ⟶ A, (∀ q : T ⟶ A, (pt (q ≫ c)).toAdd = ζ.val (pt q).toAdd) →
      specialN7Read F x x c = p (op (inclD ζ)))
    (jay : ∀ c : A ⟶ A, (∀ q : T ⟶ A, (pt (q ≫ c)).toAdd = j.val (pt q).toAdd) →
      specialN7Read F x x c = p (op (inclD j))) :
    ∀ r : traceEndRing V, ∃ c : A ⟶ A,
      (∀ q : T ⟶ A, (pt (q ≫ c)).toAdd = r.val (pt q).toAdd) ∧
      specialN7Read F x x c = p (op (inclD r)) := by
  obtain ⟨g,_,h,one,mul,add⟩ := traceChartRepresentation V pt realize
  obtain ⟨a,ha⟩ := specialN7Act F x V pt g h add primitive
  have read (s : traceEndRing V) := ha s (g s) (h s)
  have h1 : a 1 = p (op (inclD 1)) := by
    rw [← read, one, map_one, op_one, map_one]
    exact LinearMap.ext (specialN7ReadId F x)
  have hz := zeta (g ζ) (h ζ)
  have hj := jay (g j) (h j)
  have hm : a (ζ*j) = p (op (inclD (ζ*j))) := by
    rw [← read, mul, map_mul, op_mul, map_mul, ← hz, ← hj]
    exact LinearMap.ext (specialN7ReadComp F x x x (g j) (g ζ))
  intro r
  refine ⟨g r,h r,(read r).trans ?_⟩
  exact actionFour p inclD ratEnd agree a ζ j basis h1 ((read ζ).symm.trans hz)
    ((read j).symm.trans hj) hm r

#print axioms specialN7Geo
end Q484.Crystal.NeroFirstCopy
