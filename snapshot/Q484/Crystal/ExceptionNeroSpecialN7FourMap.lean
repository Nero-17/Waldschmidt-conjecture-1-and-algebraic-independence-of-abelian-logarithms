import Q484.Crystal.ExceptionNeroFirstQuotientAction
import Q484.Crystal.ExceptionNeroSpecialN7Functor
import Q484.Crystal.TraceEndRing

open CategoryTheory MonoidalCategory AlgebraicGeometry
namespace Q484.Crystal.NeroFirstCopy

theorem specialN7FourMap {R D : Type} [Ring R] [Ring D]
    (inclD : R →+* D) (ζ j : R) (l : Fin 4) :
    inclD (firstQuotientArrow (2 * ζ + 1) j l) =
      firstQuotientArrow (2 * inclD ζ + 1) (inclD j) l := by
  fin_cases l <;> simp [firstQuotientArrow, map_ofNat]

variable {L K H D : Type} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
    [Field K] [AddCommGroup H] [Module K H] [Ring D]
    (V : WeierstrassCurve.Affine L) [V.IsElliptic]
    {Y : Over (Spec (.of L))}
local notation "T" => 𝟙_ (Over (Spec (CommRingCat.of L)))

theorem specialN7FourGeo (inclD : traceEndRing V →+* D)
    (ζ j : traceEndRing V) (p : Dᵐᵒᵖ →+* Module.End K H)
    (ypt : (T ⟶ Y) ≃ V.Point)
    (crys : (Over (Spec (.of L)))ᵒᵖ ⥤ ModuleCat.{0} K)
    (yc : crys.obj (Opposite.op Y) ≃ₗ[K] H)
    (geo : ∀ r : traceEndRing V, ∃ c : Y ⟶ Y,
      (∀ P, ypt (P ≫ c) = r.val (ypt P)) ∧
      specialN7Read crys yc yc c = p (MulOpposite.op (inclD r))) :
    ∃ c : Fin 4 → (Y ⟶ Y), ∀ l : Fin 4,
      (∀ P, ypt (P ≫ c l) = (firstQuotientArrow (2 * ζ + 1) j l).val (ypt P)) ∧
      specialN7Read crys yc yc (c l) =
        p (MulOpposite.op (firstQuotientArrow (2 * inclD ζ + 1) (inclD j) l)) := by
  choose c hc using fun l : Fin 4 => geo (firstQuotientArrow (2 * ζ + 1) j l)
  refine ⟨c, fun l => ⟨(hc l).1, ?_⟩⟩
  rw [(hc l).2, specialN7FourMap]

#print axioms specialN7FourMap
#print axioms specialN7FourGeo
end Q484.Crystal.NeroFirstCopy
