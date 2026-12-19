import Q484.CrystalFull.JetLabelOrbit
import Q484.Crystal.InfPoints

namespace Q484.CrystalFull
open Q484.Crystal Q484.Height IsLocalRing
noncomputable section

variable {R K : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsLocalRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] [DecidableEq K]
    [DecidableEq (ResidueField R)] [IsAlgClosed (ResidueField R)] [Infinite (ResidueField R)]
    (W : WeierstrassCurve R) [(W.map (residue R)).IsElliptic]
    (r : (W.map (algebraMap R K)).toAffine.Point →+ (W.map (residue R)).toAffine.Point)
    (hr : TracePointResidue (algebraMap R K) (residue R)
      (W.map (algebraMap R K)) (W.map (residue R)) r)
    (onto : Function.Surjective r) {N : ℕ} (unit : IsUnit (N : R))

include hr onto unit in
theorem jetLabelPrimeToIntegral
    (T : (W.map (algebraMap R K)).toAffine.Point) (hT : N • T = 0) (ht : T ≠ 0) :
    ∃ a b : R, algebraMap R K a = affineCoords (W.map (algebraMap R K)).toAffine T false ∧
      algebraMap R K b = affineCoords (W.map (algebraMap R K)).toAffine T true := by
  let D := (W.map (residue R)).toAffine
  letI : Infinite D.Point := infinite_affine_points D
  obtain ⟨q,hq,_,good⟩ := (trace_no_two_torsion D 0).exists
  obtain ⟨Q,rfl⟩ := onto q
  exact jetLabelOrbit W (residue R) (fun z => (residue_ne_zero_iff_isUnit z).mp)
    r hr unit Q hq good T hT ht

include hr onto unit in
theorem jetLabelPrimeToInj : Function.Injective (torsionProjection N r) :=
  jetReductionInj (algebraMap R K) (residue R) r hr (jetLabelPrimeToIntegral W r hr onto unit)

def jetLabelPrimeToEquiv
    (size : Nat.card (killedBy N (W.map (algebraMap R K)).toAffine.Point) =
      Nat.card (killedBy N (W.map (residue R)).toAffine.Point))
    [Finite (killedBy N (W.map (residue R)).toAffine.Point)] :
    killedBy N (W.map (algebraMap R K)).toAffine.Point ≃+
      killedBy N (W.map (residue R)).toAffine.Point :=
  jetReductionOfIntegral (algebraMap R K) (residue R) r hr
    (jetLabelPrimeToIntegral W r hr onto unit) size

end
end Q484.CrystalFull
