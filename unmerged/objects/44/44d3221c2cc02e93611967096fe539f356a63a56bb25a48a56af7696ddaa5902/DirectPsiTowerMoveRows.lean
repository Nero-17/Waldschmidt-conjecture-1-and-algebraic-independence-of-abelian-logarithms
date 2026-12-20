import Q484.SignedFull.DirectPsiTowerMoveXY
import Q484.HeightFull.ChosenTowerDoubleBad
import Q484.HeightFull.GridModelMatch
import Q484.SignedFull.DirectPsiRawWindowHeight
namespace Q484.Signed.Direct
open Q484.Height Q484.Crystal Q484.HeightDisk Q484.Height.SigmaPeriods WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 2200000
variable {D K L : Type} [Field D] [Field K] [NumberField K] [DecidableEq K] [Algebra D K]
    [NontriviallyNormedField L] [CharZero L] [IsUltrametricDist L] [CompleteSpace L]
    (C₀ : WeierstrassCurve.Affine D) [(C₀.baseChange K).IsElliptic]
    (M : WeierstrassCurve K) [M.IsElliptic] (g : K →+* L)
    (h1 : (C₀.baseChange K).a₁ = 0) (h2 : (C₀.baseChange K).a₂ = 0)
    (h3 : (C₀.baseChange K).a₃ = 0) (h4 : (C₀.baseChange K).a₄ = -M.c₄/48)
    (h6 : (C₀.baseChange K).a₆ = -M.c₆/864)
variable {I G A₀ A₁ : Type} [LinearOrder I] [AddCommGroup G] [AddCommGroup A₀] [AddCommGroup A₁]
    {N : ℕ} [NeZero N] (base : G → I → A₁) (φ : A₁ →+ Point (C₀.baseChange K))
    (vec : ZMod N → G → (Fin 2 → A₀) → (Fin 2 → A₁) → (I ⊕ (Bool × Fin 2)) → K)

open Q484.Upper Q484.JointCrystal Q484.HeightGrid Q484.Height.MarkedProjection
include h1 h2 h3 h4 h6 in
theorem psiTowerMoveRows {d : ℕ} [Fintype I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))] (e : Fin d ≃ Col I (PairIndex I))
    (P Q : G) (hQ : N • Q = P) (basis : killedBy N G ≃+ TorsionCoords I N)
    (β₀ : killedBy N A₀ ≃+ ZMod N × ZMod N) (β₁ : killedBy N A₁ ≃+ ZMod N × ZMod N)
    (inj : Function.Injective φ) (y : Fin d → ZMod N)
    (nonzero : ∀ i, base (orbitMarkedPoint Q basis (y ∘ e.symm)) i ≠ 0) :
    let Y := fun i => jetPointMap M g
      ((gridModelEquiv M.toAffine (C₀.baseChange K) h1 h2 h3 h4 h6).symm
        (φ (base (orbitMarkedPoint Q basis (y ∘ e.symm)) i)))
    let u := manyNodeDoubleRows P Q hQ basis β₀ β₁ e (rawWindowMoving C₀ base φ vec) y
    (∀ i, g (u i 0) = affineCoords (M.map g).toAffine (Y i) false + (M.map g).b₂/12) ∧
    (∀ i, g (u i 1) = 2*affineCoords (M.map g).toAffine (Y i) true +
      (M.map g).a₁*affineCoords (M.map g).toAffine (Y i) false + (M.map g).a₃) := by
  intro Y u
  let x := y ∘ e.symm
  have h : curveModelMarked N P ((curveModelDecode N P Q hQ basis β₀ β₁ x).1) =
        orbitMarkedPoint Q basis x :=
      curveModelMarked_coordinates P Q hQ (columnSplit I N x).1.1 (basis.symm (columnSplit I N x).1.2)
  have hn : ∀ i, φ (base (orbitMarkedPoint Q basis x) i) ≠ 0 :=
    fun i he => nonzero i (inj (he.trans (map_zero φ).symm))
  unfold u manyNodeDoubleRows
  dsimp only
  rw [h]
  exact psiTowerMoveXY C₀ M g h1 h2 h3 h4 h6 base φ vec _ _ _ _ hn
#print axioms psiTowerMoveRows
end Q484.Signed.Direct
