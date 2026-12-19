import Q484.CrystalFull.JetLabelIntegral

namespace Q484.CrystalFull
open Polynomial Q484.Crystal Q484.Height

variable {R K k : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field K] [Algebra R K] [IsFractionRing R K] [DecidableEq K]
    (W : WeierstrassCurve R) {N : ℕ} (unit : IsUnit (N : R))

include unit in
theorem jetLabelDivisionPoint (P : (W.map (algebraMap R K)).toAffine.Point) (hp : P ≠ 0)
    (root : ((W.map (algebraMap R K)).ΨSq (N : ℤ)).eval
      (affineCoords (W.map (algebraMap R K)).toAffine P false) = 0) :
    ∃ a b : R, algebraMap R K a = affineCoords (W.map (algebraMap R K)).toAffine P false ∧
      algebraMap R K b = affineCoords (W.map (algebraMap R K)).toAffine P true := by
  have hn : ((N : ℤ) : R) ≠ 0 := by rw [Int.cast_natCast]; exact unit.ne_zero
  have hlead : IsUnit (W.ΨSq (N : ℤ)).leadingCoeff := by
    rw [W.leadingCoeff_ΨSq hn, Int.cast_natCast]
    exact unit.pow 2
  rw [WeierstrassCurve.map_ΨSq, eval_map] at root
  obtain ⟨a,ha⟩ := jetLabelIntegralRoot (W.ΨSq (N : ℤ)) hlead
    (affineCoords (W.map (algebraMap R K)).toAffine P false) (by rw [aeval_def]; exact root)
  obtain ⟨b,hb⟩ := jetLabelOrdinate W P hp a ha
  exact ⟨a,b,ha,hb⟩

variable [Field k] [DecidableEq k] {D : WeierstrassCurve k}

include unit in
theorem jetLabelDivisionInj (π : R →+* k)
    (r : (W.map (algebraMap R K)).toAffine.Point →+ D.toAffine.Point)
    (hr : TracePointResidue (algebraMap R K) π (W.map (algebraMap R K)) D r)
    (roots : ∀ P : (W.map (algebraMap R K)).toAffine.Point, N • P = 0 → P ≠ 0 →
      ((W.map (algebraMap R K)).ΨSq (N : ℤ)).eval
        (affineCoords (W.map (algebraMap R K)).toAffine P false) = 0) :
    Function.Injective (torsionProjection N r) :=
  jetReductionInj (algebraMap R K) π r hr
    (fun P hP hp => jetLabelDivisionPoint W unit P hp (roots P hP hp))

end Q484.CrystalFull
