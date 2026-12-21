import Q484.CrystalFull.Descend72NormScaleN7

namespace Q484.CrystalFull
open WeierstrassCurve IsLocalRing

theorem descend72NormElliptic23 {R : Type*} [CommRing R] [IsLocalRing R]
    (a : Fin 6 → R) (h : (descend72NormCurveN7 (residue R ∘ a)).Δ ≠ 0) :
    (descend72NormCurveN7 a).map (residue R) = descend72NormCurveN7 (residue R ∘ a) ∧
    (descend72NormCurveN7 a).IsElliptic := by
  have he : (descend72NormCurveN7 a).map (residue R) =
      descend72NormCurveN7 (residue R ∘ a) := by
    simp only [descend72NormCurveN7, WeierstrassCurve.map, Function.comp_apply,
      map_neg, map_mul, map_pow]
  refine ⟨he, ?_⟩
  constructor
  apply (residue_ne_zero_iff_isUnit _).mp
  rw [← map_Δ, he]
  exact h

#print axioms descend72NormElliptic23
end Q484.CrystalFull
