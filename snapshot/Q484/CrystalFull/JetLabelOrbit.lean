import Q484.CrystalFull.JetLabelChord
import Q484.CrystalFull.JetLabelSum
import Q484.CrystalFull.JetLabelIntegral
import Q484.CrystalFull.JetSectionCoords
import Q484.Crystal.TraceNoTwoTorsion

namespace Q484.CrystalFull
open Q484.Crystal Q484.Height
set_option maxHeartbeats 1200000

variable {R K k : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field K] [Algebra R K] [IsFractionRing R K] [DecidableEq K]
    [Field k] [DecidableEq k]
    (W : WeierstrassCurve R) (π : R →+* k) (localUnit : ∀ z, π z ≠ 0 → IsUnit z)
    (r : (W.map (algebraMap R K)).toAffine.Point →+ (W.map π).toAffine.Point)
    (hr : TracePointResidue (algebraMap R K) π (W.map (algebraMap R K)) (W.map π) r)
    {N : ℕ} (unit : IsUnit (N : R))

include localUnit hr unit in
theorem jetLabelOrbit (Q : (W.map (algebraMap R K)).toAffine.Point)
    (hq : r Q ≠ 0)
    (good : 2 * affineCoords (W.map π).toAffine (r Q) true +
      π W.a₁ * affineCoords (W.map π).toAffine (r Q) false + π W.a₃ ≠ 0)
    (T : (W.map (algebraMap R K)).toAffine.Point) (hT : N • T = 0) (ht : T ≠ 0) :
    ∃ a b : R, algebraMap R K a = affineCoords (W.map (algebraMap R K)).toAffine T false ∧
      algebraMap R K b = affineCoords (W.map (algebraMap R K)).toAffine T true := by
  let i := algebraMap R K
  let E := W.map i
  let D := W.map π
  by_cases hz : r T = 0
  · suffices ∃ a : R, i a = affineCoords E.toAffine T false by
      obtain ⟨a,ha⟩ := this
      obtain ⟨b,hb⟩ := jetLabelOrdinate W T ht a ha
      exact ⟨a,b,ha,hb⟩
    by_contra hnon
    let P (j : ℕ) := Q + j • T
    have red (j : ℕ) : r (P j) = r Q := by simp [P,hz]
    have nz (j : ℕ) : r (P j) ≠ 0 := (red j).symm ▸ hq
    have coords (j : ℕ) : ∃ a b : R, i a = affineCoords E.toAffine (P j) false ∧
        i b = affineCoords E.toAffine (P j) true ∧
        π a = affineCoords D.toAffine (r Q) false ∧ π b = affineCoords D.toAffine (r Q) true := by
      have c := jetSection_coords i π E D r hr (P j) (nz j)
      rw [red j] at c
      exact c
    choose x y hx hy hxr hyr using coords
    have per : i (x N) = i (x 0) := by rw [hx,hx]; simp [P,hT]
    apply hnon
    refine jetLabelSum i π localUnit N unit x y W.a₁ W.a₃ _ _ hxr hyr good per _
      (affineCoords E.toAffine T true) ?_
    intro j
    have ne : affineCoords E.toAffine (P j) false ≠ affineCoords E.toAffine T false :=
      fun e => hnon ⟨x j, (hx j).trans e⟩
    have hp : P j ≠ 0 := fun e => nz j (by rw [e,map_zero])
    have nextP : P (j+1) = P j + T := by simp [P,add_smul,add_assoc]
    rw [hy j,hx j,hx (j+1),hy (j+1),nextP]
    exact jetLabelChord E.toAffine (P j) T hp ht ne
  · obtain ⟨a,b,ha,hb,_⟩ := jetSection_coords i π E D r hr T hz
    exact ⟨a,b,ha,hb⟩

end Q484.CrystalFull
