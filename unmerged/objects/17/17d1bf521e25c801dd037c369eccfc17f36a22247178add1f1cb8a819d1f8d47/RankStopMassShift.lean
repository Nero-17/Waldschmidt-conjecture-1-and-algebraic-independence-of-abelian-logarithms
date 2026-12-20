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

theorem rankStopMassMultiple {A : Type} [AddCommGroup A] {Q R : A}
    (mult : ℕ) (hQ : N • Q = R) : N • (mult • Q) = mult • R := by
  rw [smul_comm, hQ]

theorem rankStopMassShiftMultiple (mult : ℕ) (basis : killedBy N FinPts ≃+ TorsionCoords I N)
    (Q : FinPts) (hQ : N • Q = restrictPoints G (fieldPointArrow K M) R)
    (hs : Function.Surjective (torsionProjection N (towerPoints K M L G)))
    (q : Places → ExtPts) (hq : ∀ v, N • q v = mult • restrictPoints G (fieldPointArrow K L) R) :
    N • (mult • Q) = mult • restrictPoints G (fieldPointArrow K M) R ∧
    ∃ shift : Places → Equiv.Perm Rows,
      (∀ v, ∃ T : CoordinateAut (Col I (PairIndex I)) N, shift v = orbitGridPerm ix T) ∧
      ∀ v (y : Rows),
        let z := columnSplit I N (y.toAdd ∘ ix.symm)
        let w := columnSplit I N ((shift v y).toAdd ∘ ix.symm)
        w.1.1 = z.1.1 ∧ w.2 = z.2 ∧
        towerPoints K M L G (orbitMarkedPoint (mult • Q) basis (y.toAdd ∘ ix.symm)) =
          w.1.1.val • q v + towerPoints K M L G (basis.symm w.1.2).val := by
  have hh := rankStopMassMultiple mult hQ
  refine ⟨hh,rankStopMassShift ix place G (mult • R) basis (mult • Q) ?_ hs q ?_⟩
  · rw [map_nsmul,hh]
  · intro v
    rw [map_nsmul,hq v]

theorem rankStopMassShiftRow (mult : ℕ) (basis : killedBy N FinPts ≃+ TorsionCoords I N)
    (Q : FinPts) (hQ : N • Q = restrictPoints G (fieldPointArrow K M) R)
    (hs : Function.Surjective (torsionProjection N (towerPoints K M L G)))
    (q : ExtPts) (hq : N • q = mult • restrictPoints G (fieldPointArrow K L) R)
    {B H : I → Type} [∀ i, AddCommGroup (B i)] [∀ i, AddCommGroup (H i)]
    (β : ∀ i, killedBy N (B i) ≃+ ZMod N × ZMod N)
    (row : ∀ i, ExtPts →+ H i) (inc : ∀ i, B i →+ H i)
    (ht : ∀ a i, row i (towerPoints K M L G (basis.symm a).val) =
      inc i ((β i).symm (a.1 i)).val)
    (hz : ∀ i, row i q = 0) :
    ∃ rr : I → ZMod N × ZMod N, ∀ i, row i (towerPoints K M L G (mult • Q)) =
      inc i ((β i).symm (rr i)).val := by
  have h : N • (towerPoints K M L G (mult • Q) - q) = 0 := by
    rw [smul_sub,map_nsmul,rankStopMassMultiple mult (rankStopMassLift G R Q hQ),hq,sub_self]
  obtain ⟨t,ht'⟩ := hs ⟨_,h⟩
  have he : towerPoints K M L G t.val = towerPoints K M L G (mult • Q) - q :=
    congrArg Subtype.val ht'
  refine ⟨(basis t).1,fun i => ?_⟩
  have h' := ht (basis t) i
  rw [AddEquiv.symm_apply_apply,he,map_sub,hz,sub_zero] at h'
  exact h'

#print axioms rankStopMassShiftMultiple
#print axioms rankStopMassShiftRow

#print axioms rankStopMassShift
#print axioms rankStopMassShiftExists
end Q484.Height

