import Q484.SignedFull.DirectPsiRawWindowVector
import Q484.HeightFull.ChosenTowerWindow
import Q484.SignedFull.DirectPsiWindowTowerLetter
namespace Q484.Signed.Direct
open Q484.Height Q484.Height.MarkedProjection Q484.Height.ComplexFactor Q484.Crystal
open Q484.Local Q484.HeightGrid Q484.JointCrystal Q484.Upper Q484.Height.SigmaPeriods
open Q484.Geometry Q484.JointCrystal.ManyNodeVectorModel CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency true
variable {I E F K : Type} [LinearOrder I] [AddCommGroup E]
    [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F] [DecidableEq F]
    {N d : ℕ} [NeZero N] [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (M₀ M₁ : ManyNodeVectorModel K)
    (β₀ : killedBy N (M₀.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (β₁ : killedBy N (M₁.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (W₀ W₁ : WeierstrassCurve.Affine K)
    (φ₀ : M₀.A.pointsOver F → WeierstrassCurve.Affine.Point (W₀.baseChange F))
    (φ₁ : M₁.A.pointsOver F → WeierstrassCurve.Affine.Point (W₁.baseChange F))

open Q484.Mixed Q484.Readout Q484.PositiveSection Q484.HeightFull
open scoped Classical
variable [Fintype I]
local instance towerBasisLabFinite {I : Type} [LinearOrder I] [Fintype I] :
    ∀ i, Fintype (Labels (upperMarks (I := I)) i) := modeLabelsFintype
theorem chosenTowerBasis (P₀ Q : E) (hQ : N • Q = P₀)
    (basis : killedBy N E ≃+ TorsionCoords I N)
    (e : Fin d ≃ Col I (PairIndex I)) (pv : E →+ (I → M₁.E.ambientPoints F))
    (root : ZMod N → F)
    (base : E → I → M₁.A.pointsOver F) (marks : I → M₁.A.points)
    (mark : ∀ i : I, upperMarks i → M₁.A.pointsOver F)
    (markEq : ∀ i j, mark i j = restrictPoints M₁.A.variety (fieldPointArrow K F) (marks j.val))
    (tor : ZMod N → E → (Fin 2 → M₀.A.pointsOver F) → (Fin 2 → M₁.A.pointsOver F) →
        ∀ i, Labels (upperMarks (I:=I)) i → F)
    (n : ℕ) (g₂ : PsiAxis I → F) (t : I → F) {S : Type}
    (p : S → MvPolynomial (Unit × P (Labels (upperMarks (I:=I)))) F)
    (s : S) (y : Fin d → ZMod N) (k : Fin d → ℕ) :
    let c₀ := fun i => (gridAffineX W₁ (φ₁ (restrictPoints M₁.A.variety (fieldPointArrow K F) (marks i))))⁻¹
    let vec := ManyNodeVectorModel.vector M₀ M₁ β₀ β₁ pv
    let gen := chosenManyGeneratorPoint e
      (rawWindowBasis M₀ M₁ β₀ β₁) (rawWindowCoord M₀ M₁ β₀ β₁ W₀ W₁ φ₀ φ₁)
      root (Multiplicative.ofAdd y)
    let ok := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ e (manyNodeDoubleGood base mark) y
    let u := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ e (rawWindowMoving W₁ base φ₁ vec) y
    let τ := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ e (rawWindowTorus W₁ mark φ₁ tor) y
    let v := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ e (manyNodeDoublePhysical W₀ W₁ base mark φ₀ φ₁ vec tor) y
    (if ok then letterCoeff (MvPolynomial.rename (psiPReindex (Labels (upperMarks (I:=I)))) (p s))
      (rawPsiManyCoord gen n g₂ c₀ t (fun j => j.val.1) (fun j => j.val.2) e u τ (windowPsiLabels I)) k else 0) =
      jetAtPoint (denom (Labels (upperMarks (I:=I))))
        (fun i => frameManyW (g₂ ∘ psiAxisEquiv I) (fun a l => t (windowUpperLabels I ⟨a,l⟩).val.2)
          (chosenTowerFrame n e i)) p (point ok v) s k := by
  intro c₀ vec gen ok u τ v
  refine chosenTowerManyPoint n g₂ c₀ t e gen u τ p s k ok v ?_
  have hc : ∀ i : I, ∀ (j : upperMarks i), gridAffineX W₁ (φ₁ (mark i j)) = (c₀ j.val)⁻¹ := by
    intro i j
    rw [markEq]
    exact (inv_inv _).symm
  let w := curveModelDecode N P₀ Q hQ basis β₀ β₁ (y ∘ e.symm)
  exact chosenTowerWindow W₀ W₁ base mark φ₀ φ₁ vec tor c₀ hc (y (e.symm .scalar))
    (curveModelMarked N P₀ w.1) (fun j => (w.2.1 j).val) (fun j => (w.2.2 j).val)
    gen rfl (fun _ _ => rfl) (fun _ _ => rfl)
#print axioms chosenTowerBasis
end
end Q484.Signed.Direct
