import Q484.HeightFull.RankStopSectionLayerCol
import Q484.HeightFull.RankStopSectionLayerUnit
import Q484.HeightFull.RankStopSectionLayerRoot
import Q484.HeightFull.RankStopSectionRoots
namespace Q484.Height
open Q484.Height.IntegralTorus
open Q484.Readout
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.HeightFull
open Q484.Height.MarkedProjection Q484.Crystal Q484.Division Q484.Stopping
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
theorem rankStopSectionLayerColActual {K L I A : Type} [Field K] [NumberField K] [Field L] [CharZero L] [Algebra K L]
    [Algebra K ℂ] [Algebra L ℂ] [IsScalarTower K L ℂ] [IsAlgClosed L]
    [LinearOrder I] [Fintype I] [AddCommGroup A]
    {B G : Over (Spec (.of K))} {S : PairIndex I → Over (Spec (.of K))}
    (f : ∀ j, S j ⟶ B) (arrow : G ⟶ (∏ᶜ fun _ : I => B)) (v : G ⟶ (∏ᶜ S))
    (sq : IsPullback arrow v (fibreBaseArrow I B) (fibreTupleArrow f))
    [GrpObj B] [IsCommMonObj B] [GrpObj G] [IsCommMonObj G]
    [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)] [∀ j, IsMonHom (f j)]
    [∀ k, IsMonHom (arrow ≫ Pi.π (fun _ : I => B) k)] [∀ j, IsMonHom (v ≫ Pi.π S j)]
    (identify : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ A)
    (incl : ∀ j, schemeTorus K Unit ⟶ S j)
    (incMap : ∀ j, Additive Lˣ →+ fieldRows (S j) L)
    (hex : ∀ j y, identify (mapFieldPoints (L := L) (f j) y) = 0 ↔ ∃ z, incMap j z = y)
    (hinc : ∀ j z, (incMap j z).toMul = unitPoint K L Unit (fun _ => z) ≫ incl j)
    (inj : ∀ j, Function.Injective (incMap j))
    (M : IntermediateField K L)
    (N : ℕ) [NeZero N] (betti : killedBy N A ≃+ ZMod N × ZMod N)
    (basis : killedBy N (schemePoints G (Over.mk (fieldSpecMap K M))) ≃+ TorsionCoords I N)
    (root : ZMod N ≃+ killedBy N (Additive Mˣ))
    (hroot : (((IsScalarTower.toAlgHom K L ℂ).comp M.val).restrictScalars ℚ)
      ((root 1).val.toMul : M) = Complex.exp (2 * Real.pi * Complex.I / (N:ℂ)))
    (κ : ∀ j, (mapFieldPoints (L:=M) (f j)).ker ≃+ Additive Mˣ)
    (hi : ∀ j a, ((κ j).symm a).val.toMul = unitPoint K M Unit (fun _ => a) ≫ incl j) :
    let π := fun j => identify.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))
    let φ := (schemeFibreEquiv (L := L) f arrow v sq).trans
      (fibreChange identify (fun j => mapFieldPoints (L := L) (f j)))
    let projected := realizedProjection π φ
    (∀ z, (basis z).1 = coordinateKilledBy N I betti
      (torsionProjection N projected (torsionProjection N (towerPoints K M L G) z))) →
    (∀ z w, torsionProjection N (towerPoints K M L G) z =
      torsionProjection N (realizedInjection π incMap hex φ) w →
      (basis z).2 = coordinateKilledBy N (PairIndex I) (canonicalBettiRoot L N (NeZero.ne N)) w) →
    ∀ x, (basis x).1 = 0 → ∀ j : PairIndex I,
      mapFieldPoints (L:=M) (v ≫ Pi.π S j) x.val =
        ((κ j).symm (root ((basis x).2 j)).val).val := by
  intro π φ projected hproj htor x hx j
  have he := rankStopSectionLayerCol π incMap hex inj φ (towerPoints K M L G) basis betti
    (canonicalBettiRoot L N (NeZero.ne N)) hproj htor x hx j
  apply towerPoints_injective K M L (S j)
  apply Additive.toMul.injective
  refine Eq.trans ?_ ((congrArg Additive.toMul he).trans ?_)
  · exact (Category.assoc (towerArrow K M L) x.val.toMul (v ≫ Pi.π S j)).symm
  · rw [hinc,← rankStopSectionLayerRootAdd M root hroot]
    have hh := rankStopSectionLayerUnit K M L (incl j) (root ((basis x).2 j)).val
    rw [← hi] at hh
    exact hh.symm
#print axioms rankStopSectionLayerColActual
end Q484.Height
