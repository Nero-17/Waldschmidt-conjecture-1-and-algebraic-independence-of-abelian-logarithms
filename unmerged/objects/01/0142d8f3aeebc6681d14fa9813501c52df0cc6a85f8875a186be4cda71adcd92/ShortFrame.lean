import Q484.HeightFull.SigmaChordFormula

namespace Q484.Height
open Q484.HeightGrid
noncomputable section
variable {S A X Y ζ : ℂ → ℂ}
set_option maxHeartbeats 2000000

def shortFrame (S : ℂ → ℂ) (s q z t : ℂ) :=
  s * S (z+q) / (S z * S q) * Complex.exp (-t*q)

theorem shortFrame_mul (d : SlopeDisc S A X Y ζ ⊤)
    (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
    (s q z v t a : ℂ) (sz : S z ≠ 0) (sv : S v ≠ 0) (sq : S q ≠ 0)
    (szv : S (z+v) ≠ 0) (st : S (z+v+q) ≠ 0) :
    shortFrame S s q z t * shortFrame S s q v a =
      -s * (coverSlope X Y z v + coverSlope X Y (z+v) q) *
        shortFrame S s q (z+v) (t+a) := by
  have h := sigma_three S A ζ ⊤ d.nh d.diff d.odd d.zero d.one z v q trivial trivial trivial
    (d.ds _ trivial sz) (d.ds _ trivial sv) (d.ds _ trivial sq) (d.ds _ trivial szv)
    (d.ds _ trivial st)
  rw [coverSlope_eq d simple z v sz sv szv,coverSlope_eq d simple (z+v) q szv sq st]
  unfold shortFrame
  rw [show -(t+a)*q = -t*q + -a*q by ring,Complex.exp_add]
  field_simp
  linear_combination s^2 * Complex.exp (-t*q) * Complex.exp (-a*q) * h

theorem shortFrame_chord (d : SlopeDisc S A X Y ζ ⊤)
    (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
    (s q z v t a : ℂ) (sz : S z ≠ 0) (sv : S v ≠ 0) (sq : S q ≠ 0)
    (szv : S (z+v) ≠ 0) (diff : X (z+v) ≠ X q) :
    shortFrame S s q z t * shortFrame S s q v a =
      -s * (coverSlope X Y z v + (Y (z+v)-Y q)/(2*(X (z+v)-X q))) *
        shortFrame S s q (z+v) (t+a) := by
  have st : S (z+v+q) ≠ 0 := by
    have he : S (z+v+q)*S (z+v-q) = (X q-X (z+v))*(S (z+v)^2*S q^2) := by
      rw [d.diff _ trivial _ trivial,d.coord _ trivial szv,d.coord _ trivial sq]
      ring
    exact left_ne_zero_of_mul (he.trans_ne (mul_ne_zero (sub_ne_zero.mpr diff.symm)
      (mul_ne_zero (pow_ne_zero _ szv) (pow_ne_zero _ sq))))
  rw [shortFrame_mul d simple s q z v t a sz sv sq szv st]
  simp only [coverSlope,if_neg diff]

theorem shortFrame_opposite (d : SlopeDisc S A X Y ζ ⊤)
    (s q z t : ℂ) (sz : S z ≠ 0) (sq : S q ≠ 0) :
    shortFrame S s q z t * shortFrame S s q (-z) (-t) = s^2 * (X q - X z) := by
  have he : S (z+q)*S (-z+q) = (X z-X q)*(S q^2*S z^2) := by
    rw [add_comm z q,add_comm (-z) q,← sub_eq_add_neg,d.diff q trivial z trivial,
      d.coord q trivial sq,d.coord z trivial sz]
    ring
  unfold shortFrame
  rw [d.odd z trivial,mul_mul_mul_comm,← Complex.exp_add,
    show -t*q + - -t*q = 0 by ring,Complex.exp_zero,mul_one]
  field_simp
  linear_combination -s^2 * he

#print axioms shortFrame_chord
#print axioms shortFrame_opposite
end
end Q484.Height
