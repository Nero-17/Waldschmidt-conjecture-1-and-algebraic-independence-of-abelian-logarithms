import Q484.HeightFull.HValueChord
namespace Q484.HeightGrid
open PowerSeries
variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
  {q xq yq : K} {r : ℝ} {U V F B : PowerSeries K}
private theorem shift_add {a b : K} (h : Specializes q r U a) (k : Specializes q r V b) :
    Specializes q r (U+V) (a+b) := by
  have hz := Specializes.const h.1 h.2.1 0
  simpa only [map_zero,zero_sub,sub_neg_eq_add] using h.sub (hz.sub k)
private theorem shift_sq {a : K} (h : Specializes q r U a) :
    Specializes q r (U^2) (a^2) := by simpa only [pow_two] using h.mul h

theorem hValue_shift_form [CharZero K] (x y : K) (hn : q ≠ 0)
    (hu : Specializes q r U (hValue U q)) (hv : Specializes q r V (hValue V q))
    (hf : Specializes q r F (q^2*xq)) (hb : Specializes q r B (q^3*yq))
    (form : (X^2*C x-F)^2*(X^2*(U+C x)+F) = (X^3*C y-B)^2*C (1/4) ∧
      (X^2*C x-F)*X*(V+C y)=(X^3*C y-B)*(C x-U)) :
    (x-xq)^2*(hValue U q+x+xq)=(y-yq)^2/4 ∧
    (x-xq)*(hValue V q+y)=(y-yq)*(x-hValue U q) := by
  have h := Specializes.variableX hu.1 hu.2.1
  have hc := Specializes.const hu.1 hu.2.1
  have h2 := shift_sq h
  have h3 : Specializes q r (X^3) (q^3) := by simpa only [pow_succ] using h2.mul h
  have dx := (h2.mul (hc x)).sub hf
  have dy := (h3.mul (hc y)).sub hb
  have e := ((shift_sq dx).mul (shift_add (h2.mul (shift_add hu (hc x))) hf)).eq
    ((shift_sq dy).mul (hc (1/4))) form.1
  have f := ((dx.mul h).mul (shift_add hv (hc y))).eq (dy.mul ((hc x).sub hu)) form.2
  constructor
  · apply mul_left_cancel₀ (pow_ne_zero 6 hn)
    linear_combination e
  · apply mul_left_cancel₀ (pow_ne_zero 3 hn)
    linear_combination f
#print axioms hValue_shift_form
end Q484.HeightGrid
