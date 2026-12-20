import Q484.CrystalFull.JetSlopeDiff
namespace Q484.CrystalFull
variable {F K : Type*} [Field F] [Field K] [CharZero K] [Algebra F K]

structure JetPoint (K : Type*) where
  x : K
  y : K
  b : K

structure JetRate (D : Derivation F K K) (A B α β : K) (P : JetPoint K) (r s : K) : Prop where
  curve : P.y^2 = 4*P.x^3-A*P.x-B
  dx : D P.x = β*P.y*P.b-2*β*P.x^2-2*α*P.x+A*β/3+P.y*r
  dy : D P.y = β*(6*P.x^2-A/2)*P.b-(3*α+3*β*P.x)*P.y+(6*P.x^2-A/2)*r
  db : D P.b = (β*P.x-α)*P.b-β*P.y/2+P.x*r+s

structure JetChord (P Q R : JetPoint K) (m : K) : Prop where
  sep : P.x ≠ Q.x
  slope : m = (P.y-Q.y)/(2*(P.x-Q.x))
  x : R.x = m^2-P.x-Q.x
  y : R.y = 2*m*(P.x-R.x)-P.y
  b : R.b = P.b+Q.b-m

set_option maxHeartbeats 2500000 in
theorem jetRate_add {D : Derivation F K K} {A B α β : K} {P Q R : JetPoint K}
    {r s t u a c m : K}
    (p : JetRate D A B α β P r s) (q : JetRate D A B α β Q t u)
    (z : JetRate D A B α β R a c) (ch : JetChord P Q R m) (nz : R.y ≠ 0) :
    a = r+t ∧ c = s+u := by
  have dm := jet_slope_diff D A B α β P.x P.y Q.x Q.y P.b Q.b r t m R.x R.y
    p.curve q.curve ch.sep ch.slope ch.x ch.y p.dx p.dy q.dx q.dy
  have hn := sub_ne_zero.mpr ch.sep
  have slope := (eq_div_iff (mul_ne_zero (show (2:K) ≠ 0 by norm_num) hn)).mp ch.slope
  have secant : 2*m*(P.y+Q.y) = 4*(P.x^2+P.x*Q.x+Q.x^2)-A := by
    apply mul_left_cancel₀ hn
    linear_combination (P.y+Q.y)*slope + p.curve - q.curve
  have ry : R.y = 2*m*(Q.x-R.x)-Q.y := by
    linear_combination ch.y + slope
  have h := congrArg D ch.x
  rw [map_sub,map_sub,sq,Derivation.leibniz,smul_eq_mul,z.dx,p.dx,q.dx,dm,ch.b] at h
  have ha : a = r+t := by
    apply mul_left_cancel₀ nz
    linear_combination h - (β*P.b+r-β*m)*ch.y - (β*Q.b+t-β*m)*ry -
      β*secant - (2*β*(P.x+Q.x-R.x)-2*α)*ch.x
  refine ⟨ha,?_⟩
  have hb := congrArg D ch.b
  rw [map_sub,map_add,z.db,p.db,q.db,dm,ch.b,ha] at hb
  linear_combination hb

end Q484.CrystalFull

