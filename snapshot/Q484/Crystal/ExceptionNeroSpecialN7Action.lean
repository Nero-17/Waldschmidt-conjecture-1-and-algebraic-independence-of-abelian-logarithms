import Q484.Crystal.ExceptionNeroSpecialN7PointExt
import Q484.Crystal.ExceptionNeroSpecialN7Functor

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 2600000
variable {L K H : Type} [Field L] [IsAlgClosed L] [DecidableEq L] [Infinite L]
    [Field K] [AddCommGroup H] [Module K H]
    (F : (Over (Spec (.of L)))ᵒᵖ ⥤ ModuleCat.{0} K)
    {A : Over (Spec (.of L))} [GrpObj A]
    (x : F.obj (Opposite.op A) ≃ₗ[K] H)
local notation "T" => 𝟙_ (Over (Spec (CommRingCat.of L)))

theorem specialN7Primitive
    (primitive : (F.map (MonObj.mul : A ⊗ A ⟶ A).op).hom =
      (F.map (fst A A).op).hom + (F.map (snd A A).op).hom)
    (a b : A ⟶ A) :
    specialN7Read F x x (a * b) = specialN7Read F x x a + specialN7Read F x x b := by
  have h (f g : A ⟶ A) : (F.map (f * g).op).hom =
      (F.map f.op).hom + (F.map g.op).hom := by
    rw [CategoryTheory.Hom.mul_def, op_comp, Functor.map_comp, ModuleCat.hom_comp, primitive,
      LinearMap.comp_add]
    simp only [← ModuleCat.hom_comp, ← Functor.map_comp, ← op_comp, lift_fst, lift_snd]
  ext z
  simp only [specialN7Read, LinearMap.comp_apply, LinearMap.add_apply, h, map_add]

theorem specialN7Act [LocallyOfFiniteType A.hom] [AlgebraicGeometry.IsReduced A.left]
    [IsSeparated A.hom] (V : WeierstrassCurve.Affine L) [V.IsElliptic]
    (pt : (T ⟶ A) ≃* Multiplicative V.Point)
    (liftEnd : traceEndRing V → (A ⟶ A))
    (hp : ∀ s (q : T ⟶ A), (pt (q ≫ liftEnd s)).toAdd = s.val (pt q).toAdd)
    (hs : ∀ s t, liftEnd (s + t) = liftEnd s * liftEnd t)
    (primitive : (F.map (MonObj.mul : A ⊗ A ⟶ A).op).hom =
      (F.map (fst A A).op).hom + (F.map (snd A A).op).hom) :
    ∃ action : traceEndRing V →+ Module.End K H,
      ∀ s : traceEndRing V, ∀ a : A ⟶ A,
        (∀ q : T ⟶ A, (pt (q ≫ a)).toAdd = s.val (pt q).toAdd) →
        specialN7Read F x x a = action s := by
  have add (s t : traceEndRing V) : specialN7Read F x x (liftEnd (s + t)) =
      specialN7Read F x x (liftEnd s) + specialN7Read F x x (liftEnd t) := by
    rw [hs, specialN7Primitive F x primitive]
  have hzero : specialN7Read F x x (liftEnd 0) = 0 := by
    have h := add 0 0
    rw [zero_add] at h
    exact add_left_cancel ((add_zero _).trans h).symm
  refine ⟨⟨⟨fun s => specialN7Read F x x (liftEnd s),hzero⟩,add⟩,?_⟩
  intro s a ha
  have e : a = liftEnd s := by
    apply specialN7PointExt
    intro q
    exact pt.injective (Multiplicative.toAdd.injective ((ha q).trans (hp s q).symm))
  rw [e]
  rfl

#print axioms specialN7Act
end Q484.Crystal.NeroFirstCopy
