import Q484.HeightFull.MarkedTorsion
import Q484.HeightComplex.PoleOrbit
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection
open Q484.Projection.ProjectiveChart Q484.Height Q484.Crystal Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false
variable {L I Z : Type} [Field L] {A : AbelianVariety L}
    (E : VectorExtension A) (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (F : Type) [Field F] [Algebra L F] [CharZero F]
    [LinearOrder I] [AddCommGroup Z] {N d : ℕ} [NeZero N]
    (Q : Z) (basis : killedBy N Z ≃+ TorsionCoords I N)
    (β : killedBy N (A.pointsOver F) ≃+ ZMod N × ZMod N)
    (idx : Fin d ≃ Col I (PairIndex I))

noncomputable def markedVectorBasis :
    killedBy N (E.ambientPoints F) ≃+ ZMod N × ZMod N :=
  (AddEquiv.ofBijective (torsionProjection N (E.project (Over.mk (fieldSpecMap L F))))
    (markedTorsionBijective E e F N (NeZero.pos N))).trans β

theorem markedVectorLiftPure (w : Col I (PairIndex I) → ZMod N) (s : Bool) (k : Fin 2) :
    E.project _ (orbitPurePoint (markedVectorBasis E e F β) w s k) =
      orbitPurePoint β w s k := by
  have eq (a : ZMod N × ZMod N) :
      E.project _ ((markedVectorBasis E e F β).symm a).val = (β.symm a).val := by
    apply congrArg Subtype.val (α := killedBy N (A.pointsOver F))
      (a₁ := torsionProjection N (E.project _) ((markedVectorBasis E e F β).symm a))
    apply β.injective
    exact ((markedVectorBasis E e F β).apply_symm_apply a).trans (β.apply_symm_apply a).symm
  exact eq _

theorem markedOrbitLift (p : Z →+ (I → E.ambientPoints F)) (R : I → E.points)
    (hR : ∀ i, p (N • Q) i = restrictPoints E.total (fieldPointArrow L F) (R i))
    (x : Multiplicative (Fin d → ZMod N)) :
    let row := hpOrbitInput Q basis β idx x
    let Y := combined (p row.2.1) (orbitPurePoint (markedVectorBasis E e F β) (x.toAdd ∘ idx.symm))
    (∀ i, E.project _ (Y i) = combined (fun i => E.project _ (p row.2.1 i)) row.2.2 i) ∧
    (∀ i, N • Y i = row.1.val • restrictPoints E.total (fieldPointArrow L F)
      (combined R (fun _ _ => 0) i)) := by
  intro row Y
  constructor
  · rintro (i | ⟨s,k⟩)
    · rfl
    · exact markedVectorLiftPure E e F β (x.toAdd ∘ idx.symm) s k
  · rintro (i | ⟨s,k⟩)
    · change (N • p (orbitMarkedPoint Q basis (x.toAdd ∘ idx.symm))) i = _
      have h := orbitMarkedPoint_scale (N • Q) Q rfl basis 1 (x.toAdd ∘ idx.symm)
      rw [one_zsmul,one_zsmul] at h
      rw [← map_nsmul,h,map_nsmul]
      exact congrArg (fun b => row.1.val • b) (hR i)
    · change N • ((markedVectorBasis E e F β).symm _).val =
        _ • restrictPoints E.total (fieldPointArrow L F) 0
      rw [map_zero,smul_zero]
      exact ((markedVectorBasis E e F β).symm _).property

#print axioms markedVectorLiftPure
#print axioms markedOrbitLift
end Q484.HeightFull
