import Q484.SignedFull.DirectPsiManyCoordLong

namespace Q484.CrystalFull
open Q484.Height Q484.HeightFull Q484.Geometry Q484.Crystal
open scoped Classical PeriodPair

theorem descendThreeSlopeN7 {F : Type} [Field F] [NumberField F]
    (V : WeierstrassCurve F)
    (input : ∀ σ : F →+* ℂ, ∃ L, SignedPointPeriod (V.map σ) L)
    (K : Type) [Field K] [NumberField K] [Algebra F K] [DecidableEq K]
    (N : ℕ) (hN : 0 < N) :
    let E := V.baseChange K
    Nat.card {P : E.toAffine.Point // N • P = 0} = N^2 →
      ∃ b : E.toAffine.Point → K,
        JetModelSlopeLaw E E (AddEquiv.refl (killedBy N E.toAffine.Point)) b := by
  intro E card
  let φ : K →+* ℂ :=
    (Classical.choice (inferInstance : Nonempty (NumberField.InfinitePlace K))).embedding
  obtain ⟨L,π,ker,coord,surj⟩ := input (φ.comp (algebraMap F K))
  exact jetModelSlope_periodPair E E (AddEquiv.refl (killedBy N E.toAffine.Point))
    hN card φ L π ker coord surj

#print axioms descendThreeSlopeN7
end Q484.CrystalFull
