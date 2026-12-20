import Q484.SignedFull.DirectPsiRawWindowHeight
import Q484.HeightComplex.PoleTorus
import Q484.JointCrystal.ManyNodeCenterTranslate
namespace Q484.Signed.Direct
open Q484.Height Q484.Height.MarkedProjection Q484.Height.ComplexFactor Q484.Crystal
open Q484.Local Q484.HeightGrid Q484.JointCrystal Q484.Upper Q484.Height.SigmaPeriods
open Q484.Height.MarkedUnit
noncomputable section
variable {I E A₀ A₁ F K : Type} [LinearOrder I] [AddCommGroup E] [AddCommGroup A₀] [AddCommGroup A₁]
    [Field K] [Field F] [NumberField F] [Algebra K F] [DecidableEq F] {N d : ℕ} [NeZero N]
    (W₁ : WeierstrassCurve.Affine K) (mark : ∀ i : I, upperMarks i → A₁)
    (φ₁ : A₁ → WeierstrassCurve.Affine.Point (W₁.baseChange F))
    {T : ∀ i : I, upperMarks i → Type} [∀ i j, AddCommGroup (T i j)]
    (pr : ∀ i j, T i j →+ A₁) (κ : ∀ i j, (pr i j).ker ≃+ Additive Fˣ)
    (sec : ∀ i j, A₁ → T i j) (hsec : ∀ i j b, pr i j (sec i j b) = b)
    (lift : ∀ i j, E → T i j)

def rawWindowRho (j : PairIndex I) (z : E) : F :=
  let i := j.val.1
  let k : upperMarks i := ⟨j.val.2,j.property⟩
  gridParameter W₁ (φ₁ (mark i k)) *
    (markedCoordinate (pr i k) (κ i k) (sec i k) (hsec i k) (lift i k z) : F)

theorem rawWindowTorus_true (P Q : E) (hQ : N • Q = P)
    (basis : killedBy N E ≃+ TorsionCoords I N)
    (β₀ : killedBy N A₀ ≃+ ZMod N × ZMod N)
    (β₁ : killedBy N A₁ ≃+ ZMod N × ZMod N)
    (e : Fin d ≃ Col I (PairIndex I)) (y : Fin d → ZMod N) (j : PairIndex I) :
    manyNodeDoubleRows P Q hQ basis β₀ β₁ e
      (rawWindowTorus W₁ mark φ₁ (fun r z _ b => hpMarkedTor pr κ sec hsec lift r z (fun _ => b))) y j true =
    rawWindowRho W₁ mark φ₁ pr κ sec hsec lift j (orbitMarkedPoint Q basis (y ∘ e.symm)) := by
  let x := y ∘ e.symm
  have hm : curveModelMarked N P (curveModelDecode N P Q hQ basis β₀ β₁ x).1 =
      orbitMarkedPoint Q basis x :=
    curveModelMarked_coordinates P Q hQ (columnSplit I N x).1.1 (basis.symm (columnSplit I N x).1.2)
  exact congrArg (rawWindowRho W₁ mark φ₁ pr κ sec hsec lift j) hm
#print axioms rawWindowTorus_true
end
end Q484.Signed.Direct
