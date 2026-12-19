import Q484.Crystal.ExceptionNeroFirstManyQuotients

namespace Q484.Crystal.NeroFirstCopy
open Q484.CrystalFull Q484.JointCrystal
set_option backward.isDefEq.respectTransparency true

/-- Read the square through a lift of just one special endomorphism.
The intermediate lift and the matrix C may vary with the arrow. -/
theorem firstLiftSquare {K : Type} [Field K] (U V X Y S T C G : Frame K)
    (act : X * C = C * G)
    (selected : Y * S = T * X)
    (src : U * (S * C) = 1)
    (dst : V * (T * C) = 1) :
    V * Y = G * U := by
  calc
    V * Y = V * Y * ((S * C) * U) := by rw [mul_eq_one_comm.mp src, mul_one]
    _ = V * ((Y * S) * C) * U := by simp only [mul_assoc]
    _ = V * (T * C) * G * U := by rw [selected, mul_assoc T X C, act]; simp only [mul_assoc]
    _ = G * U := by rw [dst, one_mul]

/-- Change the local coefficient field only after the square is established.
The reference frame change is common to every quotient. -/
theorem firstLiftFramed {L K : Type} [Field L] [Field K]
    (ι : L →+* K) (U V X Y S T C G : Frame L)
    (act : X * C = C * G)
    (selected : Y * S = T * X)
    (src : U * (S * C) = 1)
    (dst : V * (T * C) = 1)
    (R P Q : Frame K) (U' V' G' Y' : Frame K)
    (hp : IsUnit P)
    (ref : G' * R = R * G.map ι)
    (source : U' * P = R * U.map ι)
    (target : V' * Q = R * V.map ι)
    (pullback : Y' * P = Q * Y.map ι) :
    V' * Y' = G' * U' := by
  have eq : V.map ι * Y.map ι = G.map ι * U.map ι := by
    have e := congrArg ι.mapMatrix (firstLiftSquare U V X Y S T C G act selected src dst)
    rw [map_mul, map_mul] at e
    exact e
  apply hp.mul_right_cancel
  rw [mul_assoc, pullback, ← mul_assoc, target, mul_assoc, eq,
    ← mul_assoc, ← ref, mul_assoc, ← source, ← mul_assoc]

#print axioms firstLiftSquare
#print axioms firstLiftFramed
end Q484.Crystal.NeroFirstCopy
