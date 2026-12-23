import U11RadEtaleEval
import JMapHeightU11RadImageFrac
import JMapHeightU11RadLocal

namespace Q484.Mixed

/-- The chosen evaluation selects a single component for every prime of the
integral closure. The empty tuple is allowed throughout. -/
theorem u11RadClosureEtale {R K L : Type} [CommRing R] [IsDomain R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    (N : ℕ) (hN : 0 < N) (huN : IsUnit (N : R))
    (t : ℕ) (a : Fin t → Rˣ) (y : Fin t → L)
    (hy : ∀ i, y i ^ N = algebraMap R L (a i : R))
    (gen : IntermediateField.adjoin K (Set.range y) = ⊤) :
    ∀ p : Ideal (integralClosure R L), ∀ [p.IsPrime],
      Algebra.FormallyEtale R (Localization.AtPrime p) := by
  haveI : Module.IsTorsionFree R L := Module.IsTorsionFree.trans_faithfulSMul R K L
  obtain ⟨B, ringB, ntB, algB, _, finB, etB, x, e, _, _, genE⟩ :=
    u11RadEtaleEval N hN huN t a y hy gen
  haveI : IsFractionRing e.range L := u11RadImageFrac e x genE
  intro p hp
  exact (u11_rad_local e p).2.2

#print axioms u11RadClosureEtale
end Q484.Mixed
