import Q484.Crystal.ExceptionNeroFirstCMPlaceModel

namespace Q484.Crystal.NeroFirstCopy
open IsLocalRing

theorem refModel00Curve (R : Type) [CommRing R] [IsLocalRing R]
    [CharP (ResidueField R) 3] :
    let E : WeierstrassCurve.Affine R := ⟨0,0,0,-1,0⟩
    E.Δ = 64 ∧ E.IsElliptic ∧
      E.map (residue R) = ⟨0,0,0,-1,0⟩ := by
  intro E
  have hd : E.Δ = 64 := by
    norm_num [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  refine ⟨hd, ?_, ?_⟩
  · constructor
    rw [hd]
    apply (IsLocalRing.residue_ne_zero_iff_isUnit (64 : R)).mp
    rw [map_ofNat]
    have h : (3 : ResidueField R) = 0 := by
      simpa using (CharP.cast_eq_zero (ResidueField R) 3)
    have h64 : (64 : ResidueField R) = 1 := by linear_combination 21 * h
    rw [h64]
    exact one_ne_zero
  · rw [WeierstrassCurve.ext_iff]
    simp [E]

#print axioms refModel00Curve
end Q484.Crystal.NeroFirstCopy
