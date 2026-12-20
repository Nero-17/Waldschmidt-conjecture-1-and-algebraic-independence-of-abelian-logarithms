import Q484.SignedFull.DirectPsiRawWindowVector
import Q484.SignedFull.DirectPsiOrbitDenZero
import Q484.HeightFull.ChosenTowerLabel
import Q484.HeightFull.ChosenTowerCoord
namespace Q484.Signed.Direct
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Height.SigmaPeriods Q484.Height Q484.HeightFull Q484.Division Q484.Main WeierstrassCurve.Affine
open Q484.JointCrystal Q484.Crystal Q484.HeightGrid
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
variable {K F : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field F] [NumberField F] [Algebra K F]
    [DecidableEq F] (M : ManyNodeVectorModel K) {N : ℕ} [NeZero N]
    (β : killedBy N (M.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (W : WeierstrassCurve.Affine K)
    (φ : M.A.pointsOver F →+ Point (W.baseChange F)) (inj : Function.Injective φ)
    (compat : ∀ z x y h, φ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M.e ⁻¹ᵁ U K 2, pivotRatios M.e 2 z hy = ![x,y,1])
include inj compat in
theorem psiTowerCoordMatch (v : ZMod N × ZMod N)
    (out : (β.symm v).val = 0 → (0 : M.A.pointsOver F).toMul.left (⊥ : PrimeSpectrum F) ∉ M.e ⁻¹ᵁ U K 2) :
    chosenTowerCoord M.E M.e M.s M.c M.k ((chosenTowerLabel M.E M.e β).symm v).val =
      ![M.value (M.pure β (β.symm v).val), gridAffineX W (φ (β.symm v).val),
        gridAffineY W (φ (β.symm v).val)] := by
  have pr := chosenTowerLabel_spec M.E M.e β v
  rw [M.pure_eq β _ _ pr ((chosenTowerLabel M.E M.e β).symm v).val.property]
  unfold chosenTowerCoord ManyNodeVectorModel.value
  dsimp only
  rw [pr]
  cases he : φ (β.symm v).val with
  | zero =>
    have hz := inj (he.trans (map_zero φ).symm)
    have ho := out hz
    rw [hz,dif_neg ho,dif_neg ho]
    change (0 : Fin 3 → F) = ![0,0,0]
    funext i
    fin_cases i <;> rfl
  | some x y h =>
    obtain ⟨hm,heq⟩ := compat _ x y h he
    rw [dif_pos hm,dif_pos hm,heq]
    rfl
#print axioms psiTowerCoordMatch
end Q484.Signed.Direct

