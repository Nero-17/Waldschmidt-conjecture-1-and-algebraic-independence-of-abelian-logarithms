import Q484.HeightFull.RankStopSectionLayerColActual
import Q484.HeightFull.RankStopSectionLayerInj
import Q484.HeightFull.RankStopSectionLayerRow
namespace Q484.Height
open Q484.Height.IntegralTorus
open Q484.Readout Q484.Height.ComplexFactor
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.HeightFull
open Q484.Height.MarkedProjection Q484.Crystal Q484.Division Q484.Stopping
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
theorem rankStopSectionLayerCoords {K L I A : Type} [Field K] [NumberField K] [Field L] [CharZero L] [Algebra K L]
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
    {Cplx : PairIndex I → Type} [∀ j, AddCommGroup (Cplx j)]
    (embed : ∀ j, fieldRows (S j) L →+ Cplx j)
    (value : ∀ j, Cplx j → ℂ → ℂ)
    (axis : ∀ j (a : Additive Lˣ), value j (embed j (Additive.ofMul (unitPoint K L Unit
      (fun _ => a) ≫ incl j))) 0 = algebraMap L ℂ (a.toMul : L))
    (M : IntermediateField K L)
    (N : ℕ) [NeZero N] (betti : killedBy N A ≃+ ZMod N × ZMod N)
    (β : killedBy N (schemePoints B (Over.mk (fieldSpecMap K M))) ≃+ ZMod N × ZMod N)
    (basis : killedBy N (schemePoints G (Over.mk (fieldSpecMap K M))) ≃+ TorsionCoords I N)
    (root : ZMod N ≃+ killedBy N (Additive Mˣ))
    (hroot : (((IsScalarTower.toAlgHom K L ℂ).comp M.val).restrictScalars ℚ)
      ((root 1).val.toMul : M) = Complex.exp (2 * Real.pi * Complex.I / (N:ℂ)))
    (κ : ∀ (i : I) (j : upperMarks i), (mapFieldPoints (L:=M) (f ⟨(i,j.val),j.property⟩)).ker ≃+ Additive Mˣ)
    (hi : ∀ i j a, ((κ i j).symm a).val.toMul = unitPoint K M Unit (fun _ => a) ≫ incl ⟨(i,j.val),j.property⟩)
    (hβ : ∀ z, β z = betti (centerRestrict N identify (torsionProjection N (towerPoints K M L B) z))) :
    let π := fun j => identify.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))
    let φ := (schemeFibreEquiv (L := L) f arrow v sq).trans
      (fibreChange identify (fun j => mapFieldPoints (L := L) (f j)))
    let projected := realizedProjection π φ
    (∀ z, (basis z).1 = coordinateKilledBy N I betti
      (torsionProjection N projected (torsionProjection N (towerPoints K M L G) z))) →
    (∀ z w, torsionProjection N (towerPoints K M L G) z =
      torsionProjection N (realizedInjection π incMap hex φ) w →
      (basis z).2 = coordinateKilledBy N (PairIndex I) (canonicalBettiRoot L N (NeZero.ne N)) w) →
    let base := fun i => mapFieldPoints (L:=M) (arrow ≫ Pi.π (fun _ : I => B) i)
    let lift := fun (i : I) (j : upperMarks i) => mapFieldPoints (L:=M) (v ≫ Pi.π S ⟨(i,j.val),j.property⟩)
    (∀ (i : I) (j : upperMarks i) x, mapFieldPoints (L:=M) (f ⟨(i,j.val),j.property⟩) (lift i j x) = base i x) ∧
    (∀ x i, base i (basis.symm x).val = (β.symm (x.1 i)).val) ∧
    (∀ x, (basis x).1 = 0 → ∀ (i : I) (j : upperMarks i), lift i j x.val =
      ((κ i j).symm (root ((basis x).2 ⟨(i,j.val),j.property⟩)).val).val) := by
  intro π φ projected hproj htor base lift
  have inj (j : PairIndex I) := rankStopSectionLayerInj (incl j) (incMap j) (hinc j)
    (embed j) (value j) (axis j)
  refine ⟨?_,rankStopSectionLayerRow f arrow v sq identify M N betti β basis hβ hproj,?_⟩
  · intro i j x
    exact (schemeFibreMap (L:=M) f arrow v sq x).property ⟨(i,j.val),j.property⟩
  · intro x hx i j
    exact rankStopSectionLayerColActual f arrow v sq identify incl incMap hex hinc inj M N betti
      basis root hroot (fun j => κ j.val.1 ⟨j.val.2,j.property⟩)
      (fun j => hi j.val.1 ⟨j.val.2,j.property⟩) hproj htor x hx ⟨(i,j.val),j.property⟩
#print axioms rankStopSectionLayerCoords
end Q484.Height
