import Q484.HeightFull.MarkedUnitRawRigid
import Q484.HeightFull.SigmaChordFormula
namespace Q484.Height.MarkedUnit
open Q484.HeightGrid
theorem rawChord {S A X Y ζ : ℂ → ℂ} (disc : SlopeDisc S A X Y ζ ⊤)
    (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
    (z v q : ℂ) (sz : S z ≠ 0) (sv : S v ≠ 0) (sq : S q ≠ 0)
    (szv : S (z+v) ≠ 0) (svq : S (v+q) ≠ 0) (szq : S (z+q) ≠ 0)
    (szvq : S (z+v+q) ≠ 0)
    (n d : ℂ) (hd : d ≠ 0)
    (eq : n * sigmaRawDen S z v q = d * sigmaRawNum S z v q) :
    (n / d)⁻¹ = -coverSlope X Y z v - coverSlope X Y (z+v) q := by
  rw [← sigmaMultiply_slopes disc simple z v q sz sv sq szv svq szq szvq]
  apply congrArg Inv.inv
  have den : sigmaRawDen S z v q ≠ 0 := mul_ne_zero (mul_ne_zero szq svq) szv
  have hr : n / d = sigmaRawNum S z v q / sigmaRawDen S z v q :=
    (div_eq_div_iff hd den).mpr (eq.trans (mul_comm _ _))
  rw [hr]
  simp only [sigmaRawNum,sigmaRawDen,sigmaMultiply,sigmaInverse,sigmaLead,
    if_neg sz,if_neg sv,if_neg sq,if_neg szv,if_neg svq,if_neg szq,if_neg szvq]
  field_simp
  <;> ring

#print axioms rawChord
end Q484.Height.MarkedUnit
