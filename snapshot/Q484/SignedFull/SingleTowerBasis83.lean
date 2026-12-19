import Q484.HeightFull.Rank61SingleWindowBasis
import Q484.SignedFull.DirectPsiTowerCoordMatch
namespace Q484.Height
open Q484.HeightGrid Q484.Local Q484.Smooth Q484.AddChange Q484.Mixed Q484.Division
open scoped Classical
open Q484.Crystal Q484.Signed.Direct Q484.Readout
open Q484.Height.MarkedProjection Q484.CrystalFull
open Q484.Height.ComplexFactor Q484.JointCrystal Q484.Upper Q484.Height.SigmaPeriods
open WeierstrassCurve.Affine
open Q484.Geometry CategoryTheory AlgebraicGeometry Q484.MovingCompare
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
set_option maxRecDepth 14000
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency true
open Q484.Projection.ProjectiveChart Q484.HeightFull Q484.PositiveSection

variable {I K F : Type} [LinearOrder I] [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]

theorem singleTowerBasis83 [Fintype I] {d N : ℕ} [NeZero N]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (ix : Fin d ≃ Col I (PairIndex I)) {E : Type} [AddCommGroup E]
    [DecidableEq F] [Algebra K ℂ] [Algebra F ℂ] (M : ManyNodeVectorModel K)
    (W : WeierstrassCurve.Affine K)
    (φ : M.A.pointsOver F →+ Point (W.baseChange F)) (inj : Function.Injective φ)
    (compat : ∀ z x y h, φ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M.e ⁻¹ᵁ U K 2, pivotRatios M.e 2 z hy = ![x,y,1])
    (a' b' : K) (image : Set.range M.e = ↑(vectorCubicSet a' b'))
    (pv : E →+ (I → M.E.ambientPoints F))
    (P₀ Q : E) (hQ : N • Q = P₀) (basis : killedBy N E ≃+ TorsionCoords I N)
    (β : killedBy N (M.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (root : ZMod N → F)
    (base : E → I → M.A.pointsOver F) (marks : I → M.A.points)
    (mark : ∀ i : I, upperMarks i → M.A.pointsOver F)
    (markEq : ∀ i j, mark i j = restrictPoints M.A.variety (fieldPointArrow K F) (marks j.val))
    (tor : ZMod N → E → (Fin 2 → M.A.pointsOver F) → (Fin 2 → M.A.pointsOver F) →
        ∀ i, Labels (upperMarks (I:=I)) i → F) :
    let c₀ := fun i => (gridAffineX W (φ (restrictPoints M.A.variety (fieldPointArrow K F) (marks i))))⁻¹
    let vec := ManyNodeVectorModel.vector M M β β pv
    ∀ y : Fin d → ZMod N,
    let gen := chosenGeneratorPoint ix (chosenTowerLabel M.E M.e β) (chosenTowerCoord M.E M.e M.s M.c M.k) root (Multiplicative.ofAdd y)
    let ok := manyNodeDoubleRows P₀ Q hQ basis β β ix (manyNodeDoubleGood base mark) y
    let u := manyNodeDoubleRows P₀ Q hQ basis β β ix (rawWindowMoving W base φ vec) y
    let τ := manyNodeDoubleRows P₀ Q hQ basis β β ix (rawWindowTorus W mark φ tor) y
    let v := manyNodeDoubleRows P₀ Q hQ basis β β ix (manyNodeDoublePhysical W W base mark φ φ vec tor) y
    ok → ∀ j, ∃ k, ratio (point ok v) k =
      rawPsiPoint gen c₀ (fun j => j.val.1) (fun j => j.val.2) u τ j := by
  intro c₀ vec y gen ok u τ v ho
  unfold gen
  rw [psiTowerPointMatch M β W φ inj compat a' b' image ix root]
  exact rank61SingleWindowBasis M M β β W W φ φ P₀ Q hQ basis ix pv root base marks mark markEq tor y ho
#print axioms singleTowerBasis83
end Q484.Height