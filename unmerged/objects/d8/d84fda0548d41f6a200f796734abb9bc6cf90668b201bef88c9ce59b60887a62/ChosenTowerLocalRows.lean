import Q484.HeightFull.ChosenTowerLocalH
import Q484.HeightFull.ChosenTowerLocalAgree
import Q484.HeightFull.ChosenTowerBasis
import Q484.HeightFull.MarkedUnitPointSlope
namespace Q484.Signed.Direct
open Q484.Height Q484.Height.MarkedProjection Q484.Height.ComplexFactor Q484.Crystal
open Q484.Local Q484.HeightGrid Q484.JointCrystal Q484.Upper Q484.Height.SigmaPeriods
open Q484.Geometry Q484.JointCrystal.ManyNodeVectorModel CategoryTheory AlgebraicGeometry Q484.HeightFull
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency true
variable {I G F K : Type} [LinearOrder I] [Fintype I] [AddCommGroup G]
    [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F] [DecidableEq F]
    {N d : ℕ} [NeZero N]

theorem chosenTowerLocalRows (M : ManyNodeVectorModel K)
    (W : WeierstrassCurve.Affine K)
    (φ : M.A.pointsOver F → WeierstrassCurve.Affine.Point (W.baseChange F))
    (base : G →+ (I → M.A.pointsOver F)) (pv : G →+ (I → M.E.ambientPoints F))
    (n : ℕ) (R Q : G) (hQ : N • (n • Q) = n • R)
    (basis : killedBy N G ≃+ TorsionCoords I N)
    (β : killedBy N (M.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (e : Fin d ≃ Col I (PairIndex I)) (a : Fin d → ZMod N) :
    let V := AddSubgroup.zmultiples Q ⊔ killedBy N G
    let Y : V := ⟨orbitMarkedPoint (n • Q) basis (a ∘ e.symm),rankArchOrbitMem n Q basis _⟩
    let vec := ManyNodeVectorModel.vector M M β β pv
    let u := manyNodeDoubleRows (n • R) (n • Q) hQ basis β β e (rawWindowMoving W base φ vec) a
    ∀ (h : I → V →+ M.E.ambientPoints F)
      (proj : ∀ i x, M.E.project _ (h i x) = base x.val i)
      (agree : ∀ i x, h i x = pv x.val i)
      {L : Type} [Field L] (σ : F →+* L) (y : I → Fin 3 → L)
      (_ : ∀ i r, y i r = σ (u i r)),
      (∀ i, y i 0 = σ (markedX (φ (M.E.project _ (h i Y))))) ∧
      (∀ i, y i 1 = σ (markedY (φ (M.E.project _ (h i Y))))) ∧
      (∀ i, y i 2 = σ (rankArchTorusSectionBeta M.E M.e M.s M.c M.k (h i Y))) := by
  intro V Y vec u h proj agree L _ σ y hy
  let x := a ∘ e.symm
  have eq : curveModelMarked N (n • R)
      ((curveModelDecode N (n • R) (n • Q) hQ basis β β x).1) =
      orbitMarkedPoint (n • Q) basis x :=
    curveModelMarked_coordinates (n • R) (n • Q) hQ (columnSplit I N x).1.1
      (basis.symm (columnSplit I N x).1.2)
  have hu (i : I) : u i = ![gridAffineX W (φ (base Y.val i)),gridAffineY W (φ (base Y.val i)),
      M.value (pv Y.val i)] := by
    unfold u manyNodeDoubleRows
    dsimp only
    rw [eq]
    rfl
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [hy,hu,proj]
    cases φ (base Y.val i) <;> rfl
  · intro i
    rw [hy,hu,proj]
    cases φ (base Y.val i) <;> rfl
  · intro i
    rw [hy,hu,agree]
    rfl
#print axioms chosenTowerLocalRows
end Q484.Signed.Direct
