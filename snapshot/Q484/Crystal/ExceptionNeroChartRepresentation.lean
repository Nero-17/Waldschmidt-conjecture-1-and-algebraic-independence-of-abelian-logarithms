import Q484.Crystal.ExceptionNeroSpecialN7PointExt

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Crystal.NeroFirstCopy
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
variable {L : Type} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
  (V : WeierstrassCurve.Affine L) [V.IsElliptic]
  {A : Over (Spec (CommRingCat.of L))} [GrpObj A] [LocallyOfFiniteType A.hom]
  [AlgebraicGeometry.IsReduced A.left] [IsSeparated A.hom]
local notation "T" => 𝟙_ (Over (Spec (CommRingCat.of L)))

theorem traceChartRepresentation
    (pts : (T ⟶ A) ≃* Multiplicative V.Point)
    (realize : ∀ s : traceEndRing V, ∃! F : A ⟶ A, IsMonHom F ∧
      ∀ x : T ⟶ A, (pts (x ≫ F)).toAdd = s.val (pts x).toAdd) :
    ∃ F : traceEndRing V → (A ⟶ A), (∀ s, IsMonHom (F s)) ∧
      (∀ s (x : T ⟶ A), (pts (x ≫ F s)).toAdd = s.val (pts x).toAdd) ∧
      F 1 = 𝟙 A ∧ (∀ s t, F (s * t) = F t ≫ F s) ∧
      (∀ s t, F (s + t) = F s * F t) := by
  choose F hF using fun s => (realize s).exists
  have act := fun s => (hF s).2
  have ext (f g : A ⟶ A)
      (h : ∀ x : T ⟶ A, (pts (x ≫ f)).toAdd = (pts (x ≫ g)).toAdd) : f = g := by
    apply specialN7PointExt
    intro x
    exact pts.injective (Multiplicative.toAdd.injective (h x))
  refine ⟨F, fun s => (hF s).1, act, ext _ _ ?_, fun s t => ext _ _ ?_,
    fun s t => ext _ _ ?_⟩
  · intro x
    rw [act, Category.comp_id]
    rfl
  · intro x
    rw [act, ← Category.assoc, act, act]
    rfl
  · intro x
    rw [act, comp_mul, map_mul]
    change s.val (pts x).toAdd + t.val (pts x).toAdd =
      (pts (x ≫ F s)).toAdd + (pts (x ≫ F t)).toAdd
    rw [act, act]

#print axioms traceChartRepresentation
end Q484.Crystal.NeroFirstCopy
