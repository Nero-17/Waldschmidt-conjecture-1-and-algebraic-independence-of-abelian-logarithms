import Q484.HeightFull.MarkedUnitDirect
import Q484.HeightFull.SigmaChord

namespace Q484.Height.MarkedUnit
open Q484.HeightGrid
noncomputable section
variable {S A X Y ζ : ℂ → ℂ} (d : SlopeDisc S A X Y ζ ⊤)

def sigmaH (S : ℂ → ℂ) (q z : ℂ) := (sigmaInverse S z q)⁻¹

theorem sigmaC (S : ℂ → ℂ) (q u v : ℂ) :
    markedCocycle (sigmaH S q) u v = sigmaMultiply S u v q := by
  unfold markedCocycle sigmaH sigmaMultiply
  rw [← mul_inv, inv_div_inv]

include d in
theorem sigmaH_reflect (q z : ℂ) (hz : S z ≠ 0) (hq : S q ≠ 0)
    (hp : S (z+q) ≠ 0) (hm : S (-z+q) ≠ 0) :
    sigmaH S q z * sigmaH S q (-z) = (1 : ℂ)^2 * (X q - X z) := by
  have e := d.diff z trivial q trivial
  rw [d.coord z trivial hz,d.coord q trivial hq] at e
  have hh : S (z+q) * S (z-q) = (X q-X z)*(S z^2*S q^2) := by
    linear_combination e
  have hn : S (-z) ≠ 0 := by rw [d.odd z trivial]; exact neg_ne_zero.mpr hz
  unfold sigmaH sigmaInverse
  simp only [sigmaLead,if_neg hz,if_neg hq,if_neg hp,if_neg hn,if_neg hm,inv_div]
  rw [d.odd z trivial,show -z+q = -(z-q) by abel,d.odd _ trivial]
  field_simp
  linear_combination hh

include d in
theorem sigmaH_inverse (q u v : ℂ) (su : S u ≠ 0) (sv : S v ≠ 0) (sq : S q ≠ 0)
    (suv : S (u+v) ≠ 0) (svq : S (v+q) ≠ 0) (suq : S (u+q) ≠ 0)
    (suvq : S (u+v+q) ≠ 0) :
    (markedCocycle (sigmaH S q) u v)⁻¹ = 1 * (ζ u + ζ v + ζ q - ζ (u+v+q)) := by
  rw [sigmaC,sigmaMultiply_inverse d u v q su sv sq suv svq suq suvq]
  ring

include d in
theorem sigmaH_four (q u v t : ℂ) (su : S u ≠ 0) (sv : S v ≠ 0) (sq : S q ≠ 0)
    (suv : S (u+v) ≠ 0) (svq : S (v+q) ≠ 0) (suq : S (u+q) ≠ 0)
    (suvq : S (u+v+q) ≠ 0) (R : ℝ)
    (controls : let m := fun x y => ζ (x+y) - ζ x - ζ y
                SlopeControl X m R t (q-t) ∧ SlopeControl X m R u t ∧
                SlopeControl X m R v (q-t) ∧ SlopeControl X m R (u+t) (v+q-t)) :
    FourInverse (sigmaH S q) X ζ q u v 1 R :=
  ⟨sigmaH_inverse d q u v su sv sq suv svq suq suvq,t,controls⟩

#print axioms sigmaH_four
#print axioms sigmaH_reflect
#print axioms sigmaH_inverse
end
end Q484.Height.MarkedUnit
