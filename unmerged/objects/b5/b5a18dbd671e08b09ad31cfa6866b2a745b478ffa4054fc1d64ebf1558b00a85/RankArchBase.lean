import Q484.HeightFull.MarkedGroundUnitGood
import Q484.Geometry.MonHom
import Q484.Geometry.Universal
namespace Q484.Height
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.HeightFull ComplexFactor
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 1800000
variable {L I H : Type} [Field L] [LinearOrder I] [AddCommGroup H] {A : AbelianVariety L}
    (E : VectorExtension A) {G : Over (Spec (.of L))} [GrpObj G] [IsCommMonObj G]
    (liftV : I → (G ⟶ E.total)) [∀ i, IsMonHom (liftV i)]
    (Rstar : schemePoints G (fieldSource L))
    (φ₀ : A.points →+ H) (points : I → H)

local instance rankArchProjectionMon : IsMonHom E.projection :=
  isMonHom_of_additive E.projection E.additive

theorem rankArchBase
    (base : ∀ i, φ₀ (E.project _ (markedGroundMap (liftV i) Rstar)) = points i) :
    ∃ (R : I → E.points) (P : ∀ i : I, upperMarks i → A.points),
    (∀ i, markedGroundMap (liftV i) Rstar = R i) ∧
    (∀ i j, φ₀ (P i j) = points j.val) ∧
    (∀ i, φ₀ (markedGroundMap (liftV i ≫ E.projection) Rstar) = points i) ∧
    (∀ i j, P i j = E.project _ (R j.val)) := by
  refine ⟨fun i => markedGroundMap (liftV i) Rstar,
    fun _ j => E.project _ (markedGroundMap (liftV j.val) Rstar),
    fun _ => rfl,fun _ j => base j.val,?_,fun _ _ => rfl⟩
  intro i
  refine Eq.trans (congrArg φ₀ ?_) (base i)
  apply Additive.toMul.injective
  exact (Category.assoc Rstar.toMul (liftV i) E.projection).symm

theorem rankArchBaseComplex [Algebra L ℂ]
    (emb : H →+ A.pointsOver ℂ) (inj : Function.Injective emb)
    (compat : ∀ a, emb (φ₀ a) = restrictPoints A.variety (fieldPointArrow L ℂ) a) :
    (∀ i, φ₀ (E.project _ (markedGroundMap (liftV i) Rstar)) = points i) ↔
    ∀ i, E.project _ (mapFieldPoints (liftV i) (restrictPoints G (fieldPointArrow L ℂ) Rstar)) =
      emb (points i) := by
  apply forall_congr'
  intro i
  rw [← inj.eq_iff,compat,← markedOrbitNatural]
  exact Iff.of_eq (congrArg (fun x => x = emb (points i))
    (markedOrbitNatural ℂ E.projection (markedGroundMap (liftV i) Rstar)))

#print axioms rankArchBase
#print axioms rankArchBaseComplex
end Q484.Height
