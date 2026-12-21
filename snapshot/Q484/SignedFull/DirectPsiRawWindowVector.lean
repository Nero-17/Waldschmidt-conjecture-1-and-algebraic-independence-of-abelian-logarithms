import Q484.SignedFull.DirectPsiRawWindowHeight
import Q484.SingleCrystal.ChainVectorDouble

namespace Q484.Signed.Direct
open Q484.Height Q484.Height.MarkedProjection Q484.Height.ComplexFactor Q484.Crystal
open Q484.Local Q484.HeightGrid Q484.JointCrystal Q484.Upper Q484.Height.SigmaPeriods
open Q484.Geometry Q484.JointCrystal.ManyNodeVectorModel CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
variable {I E F K : Type} [LinearOrder I] [AddCommGroup E]
    [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F] [DecidableEq F]
    {N d : ℕ} [NeZero N] [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (M₀ M₁ : ManyNodeVectorModel K)
    (β₀ : killedBy N (M₀.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (β₁ : killedBy N (M₁.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (W₀ W₁ : WeierstrassCurve.Affine K)
    (φ₀ : M₀.A.pointsOver F → WeierstrassCurve.Affine.Point (W₀.baseChange F))
    (φ₁ : M₁.A.pointsOver F → WeierstrassCurve.Affine.Point (W₁.baseChange F))

abbrev rawWindowModel (i : PsiAxis I) := ManyNodeVectorModel.row M₀ M₁ ((psiAxisEquiv I).symm i)

def rawWindowBasis : ∀ i : PsiAxis I,
    killedBy N ((rawWindowModel M₀ M₁ i).A.pointsOver F) ≃+ ZMod N × ZMod N
  | .inl _ => β₁
  | .inr (.inl _) => β₁
  | .inr (.inr _) => β₀

def rawWindowCoord : ∀ i : PsiAxis I, (rawWindowModel M₀ M₁ i).A.pointsOver F → Fin 3 → F
  | .inl _, b => ![M₁.value (M₁.pure β₁ b),gridAffineX W₁ (φ₁ b),gridAffineY W₁ (φ₁ b)]
  | .inr (.inl _), b => ![M₁.value (M₁.pure β₁ b),gridAffineX W₁ (φ₁ b),gridAffineY W₁ (φ₁ b)]
  | .inr (.inr _), a => ![M₀.value (M₀.pure β₀ a),gridAffineX W₀ (φ₀ a),gridAffineY W₀ (φ₀ a)]

theorem rawWindowVectorMatch (P Q : E) (hQ : N • Q = P)
    (basis : killedBy N E ≃+ TorsionCoords I N)
    (e : Fin d ≃ Col I (PairIndex I)) (pv : E →+ (I → M₁.E.ambientPoints F))
    (root : ZMod N → F) :
    let vec := ManyNodeVectorModel.vector M₀ M₁ β₀ β₁ pv
    let gen := fun y : Fin d → ZMod N => chosenManyGeneratorPoint e
      (rawWindowBasis M₀ M₁ β₀ β₁) (rawWindowCoord M₀ M₁ β₀ β₁ W₀ W₁ φ₀ φ₁)
      root (Multiplicative.ofAdd y)
    (∀ y, gen y (.inl ()) = ((y (e.symm .scalar)).val:F)/N) ∧
    (∀ y l t, gen y (.inr (.inl (.inr (.inl l),t))) =
      manyNodeDoubleRows P Q hQ basis β₀ β₁ e (fun r z a b =>
        ![vec r z a b (.inr (true,l)),gridAffineX W₁ (φ₁ (b l)),gridAffineY W₁ (φ₁ (b l))] t) y) ∧
    (∀ y l t, gen y (.inr (.inl (.inr (.inr l),t))) =
      manyNodeDoubleRows P Q hQ basis β₀ β₁ e (fun r z a b =>
        ![vec r z a b (.inr (false,l)),gridAffineX W₀ (φ₀ (a l)),gridAffineY W₀ (φ₀ (a l))] t) y) := by
  exact ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

#print axioms rawWindowVectorMatch
end
end Q484.Signed.Direct
