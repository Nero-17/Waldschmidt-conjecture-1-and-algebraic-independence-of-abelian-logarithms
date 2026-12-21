import Mathlib

namespace Q484.HeightDisk
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem chartUnique (E : WeierstrassCurve K) (t w w' : K)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (ht : ‖t‖ < 1) (hw : ‖w‖ < 1) (hw' : ‖w'‖ < 1)
    (h : w = t^3 + E.a₁*t*w + E.a₂*t^2*w + E.a₃*w^2 + E.a₄*t*w^2 + E.a₆*w^3)
    (h' : w' = t^3 + E.a₁*t*w' + E.a₂*t^2*w' + E.a₃*w'^2 + E.a₄*t*w'^2 + E.a₆*w'^3) :
    w = w' := by
  have add {a b : K} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a+b‖ < 1 :=
    (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt ha hb)
  have mul {a b : K} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ < 1) : ‖a*b‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg b) ha).trans_lt hb
  let c := E.a₁*t + E.a₂*t^2 + E.a₃*(w+w') + E.a₄*t*(w+w') +
    E.a₆*(w^2+w*w'+w'^2)
  have hc : ‖c‖ < 1 := by
    unfold c
    simp only [sq]
    exact add (add (add (add (mul h1 ht) (mul h2 (mul ht.le ht)))
      (mul h3 (add hw hw'))) (mul (mul h4 ht).le (add hw hw')))
      (mul h6 (add (add (mul hw.le hw) (mul hw.le hw')) (mul hw'.le hw')))
  have he : (1-c)*(w-w') = 0 := by
    unfold c
    linear_combination h - h'
  apply sub_eq_zero.mp
  exact (mul_eq_zero.mp he).resolve_left (fun hz => by
    rw [← sub_eq_zero.mp hz, norm_one] at hc
    exact lt_irrefl _ hc)

#print axioms chartUnique
end Q484.HeightDisk
