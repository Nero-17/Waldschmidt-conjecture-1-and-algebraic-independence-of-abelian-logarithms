import Q484.HeightFull.MarkedUnitAtlas

namespace Q484.Height.MarkedUnit

theorem slopeDifference {F : Type} [Field F] (x y q r m n : F)
    (h2 : (2 : F) ≠ 0) (hx : x ≠ q) (hr : r ≠ 0)
    (hm : m = (y-r)/(2*(x-q))) (hn : n = (y+r)/(2*(x-q))) :
    1 / (q-x) = (m-n)/r := by
  have h := sub_ne_zero.mpr hx
  rw [hm,hn,← sub_div,show q-x = -(x-q) by ring]
  field_simp
  <;> ring

variable {L : Type} [NormedField L] (x y q r m n a b : L)
    (h2 : (2 : L) ≠ 0) (hx : x ≠ q) (hr : r ≠ 0)
    (hm : m = (y-r)/(2*(x-q))) (hn : n = (y+r)/(2*(x-q)))
    (hma : m^2 = x+q+a) (hnb : n^2 = x+q+b)
    (R : ℝ) (X : ‖x‖ ≤ R) (Q : ‖q‖ ≤ R) (A : ‖a‖ ≤ R) (B : ‖b‖ ≤ R)

include h2 hx hr hm hn hma hnb X Q A B in
theorem slopeInverseBound :
    ‖1 / (q-x)‖ ≤ 2 * Real.sqrt (3*R) / ‖r‖ := by
  have bound (s t : L) (hs : s^2 = x+q+t) (ht : ‖t‖ ≤ R) : ‖s‖ ≤ Real.sqrt (3*R) := by
    rw [← Real.sqrt_sq (norm_nonneg s)]
    apply Real.sqrt_le_sqrt
    rw [← norm_pow,hs]
    exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
      (add_le_add X Q)) ht).trans (by linarith))
  rw [slopeDifference x y q r m n h2 hx hr hm hn,norm_div,two_mul]
  exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans
    (add_le_add (bound m a hma A) (bound n b hnb B))) (norm_nonneg _)

include h2 hx hr hm hn hma hnb X Q A B in
theorem slopeInverseUltra [IsUltrametricDist L] :
    ‖1 / (q-x)‖ ≤ Real.sqrt R / ‖r‖ := by
  have bound (s t : L) (hs : s^2 = x+q+t) (ht : ‖t‖ ≤ R) : ‖s‖ ≤ Real.sqrt R := by
    rw [← Real.sqrt_sq (norm_nonneg s)]
    apply Real.sqrt_le_sqrt
    rw [← norm_pow,hs]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le X Q)) ht)
  rw [slopeDifference x y q r m n h2 hx hr hm hn,norm_div,sub_eq_add_neg]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le (bound m a hma A) (by rw [norm_neg]; exact bound n b hnb B))

#print axioms slopeDifference
#print axioms slopeInverseBound
#print axioms slopeInverseUltra
end Q484.Height.MarkedUnit
