import Q484.HeightFull.ChosenActualShiftAt
import Q484.Height.ColumnSplitField
import Q484.Division.MarkedAbove
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open Q484.Upper Q484.Crystal Q484.Readout Q484.Geometry
variable {I K M L : Type} [LinearOrder I] [Field K] [NumberField K]
  [Field M] [NumberField M] [Field L] [Algebra K M] [Algebra K L] [Algebra M L]
  [IsScalarTower K M L] {d N : ℕ} [NeZero N]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  (ix : Fin d ≃ Col I (PairIndex I)) (place : Ideal (𝓞 K))
  (G : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G]
  (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
set_option quotPrecheck false
local notation "Rows" => Multiplicative (Fin d → ZMod N)
local notation "Places" => ↥(primesOverFinset place (𝓞 M))
local notation "FinPts" => schemePoints G (Over.mk (fieldSpecMap K M))
local notation "ExtPts" => schemePoints G (Over.mk (fieldSpecMap K L))

theorem rankStopMassLift (Q : FinPts)
    (hQ : N • Q = restrictPoints G (fieldPointArrow K M) R) :
    N • towerPoints K M L G Q = restrictPoints G (fieldPointArrow K L) R := by
  rw [← map_nsmul,hQ]
  have h : towerArrow K M L ≫ fieldPointArrow K M = fieldPointArrow K L := by
    apply Over.OverMorphism.ext
    exact Over.w (towerArrow K M L)
  change Additive.ofMul (towerArrow K M L ≫ fieldPointArrow K M ≫ R.toMul) =
    Additive.ofMul (fieldPointArrow K L ≫ R.toMul)
  rw [← Category.assoc,h]

theorem rankStopMassShift (basis : killedBy N FinPts ≃+ TorsionCoords I N)
    (Q : FinPts) (hQ : N • Q = restrictPoints G (fieldPointArrow K M) R)
    (hs : Function.Surjective (torsionProjection N (towerPoints K M L G)))
    (q : Places → ExtPts) (hq : ∀ v, N • q v = restrictPoints G (fieldPointArrow K L) R) :
    ∃ shift : Places → Equiv.Perm Rows,
      (∀ v, ∃ T : CoordinateAut (Col I (PairIndex I)) N, shift v = orbitGridPerm ix T) ∧
      ∀ v (y : Rows),
        let z := columnSplit I N (y.toAdd ∘ ix.symm)
        let w := columnSplit I N ((shift v y).toAdd ∘ ix.symm)
        w.1.1 = z.1.1 ∧ w.2 = z.2 ∧
        towerPoints K M L G (orbitMarkedPoint Q basis (y.toAdd ∘ ix.symm)) =
          w.1.1.val • q v + towerPoints K M L G (basis.symm w.1.2).val := by
  exact chosenActualShiftAt ix basis Q (fun _ => towerPoints K M L G) q
    (fun v => (rankStopMassLift (L:=L) G R Q hQ).trans (hq v).symm) (fun _ => hs)

theorem rankStopMassShiftExists (basis : killedBy N FinPts ≃+ TorsionCoords I N)
    (Q : FinPts) (hQ : N • Q = restrictPoints G (fieldPointArrow K M) R)
    (hs : Function.Surjective (torsionProjection N (towerPoints K M L G))) :
    ∃ shift : Places → Equiv.Perm Rows,
      ∀ v, ∃ T : CoordinateAut (Col I (PairIndex I)) N, shift v = orbitGridPerm ix T := by
  obtain ⟨shift,hshift,_⟩ := rankStopMassShift ix place G R basis Q hQ hs
    (fun _ => towerPoints K M L G Q) (fun _ => rankStopMassLift G R Q hQ)
  exact ⟨shift,hshift⟩

#print axioms rankStopMassShift
#print axioms rankStopMassShiftExists
end Q484.Height

