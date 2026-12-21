import JPackFlexScaledGauge
namespace Q484.Katz
variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem flex_restore (D : R →+ R)
    (prodRule : ∀ a b, D (a*b) = D a*b+a*D b)
    (u w h : R) (huw : u*w=1) (du : D u=0) (dw : D w=0)
    (A Y : Matrix (Fin 2) (Fin 2) R)
    (hy : Y.map D = h • ((!![A 0 0,u^2*A 0 1;w^2*A 1 0,A 1 1] :
        Matrix (Fin 2) (Fin 2) R) * Y)) :
    (!![w,0;0,u] * Y * !![u,0;0,w]).map D =
      h • (A * (!![w,0;0,u] * Y * !![u,0;0,w])) := by
  have ht : !![w,0;0,u] * !![A 0 0,u^2*A 0 1;w^2*A 1 0,A 1 1] =
      A * !![w,0;0,u] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
    all_goals first | ring1 | linear_combination u*A 0 1*huw | linear_combination w*A 1 0*huw
  have hl : (!![w,0;0,u] * Y).map D = !![w,0;0,u] * Y.map D := by
    ext i j
    fin_cases i <;> simp [Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,prodRule,du,dw]
  have hr (Z : Matrix (Fin 2) (Fin 2) R) :
      (Z * !![u,0;0,w]).map D = Z.map D * !![u,0;0,w] := by
    ext i j
    fin_cases j <;> simp [Matrix.mul_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two,prodRule,du,dw]
  rw [hr,hl,hy,mul_smul_comm,← mul_assoc,ht,smul_mul_assoc]
  simp only [mul_assoc]

theorem flex_restore_second (D : R →+ R)
    (prodRule : ∀ a b, D (a*b) = D a*b+a*D b)
    (u w h k x : R) (huw : u*w=1) (du : D u=0) (dw : D w=0)
    (hk : h*k=1) (dh : D h=0) (dx : D x=h*(2*x*(x-1)))
    (Y : Matrix (Fin 2) (Fin 2) R)
    (hy : let A := entry77GaugeA x
          Y.map D = h • (!![A 0 0,u^2*A 0 1;w^2*A 1 0,A 1 1] * Y))
    (j : Fin 2) :
    let Z := entry77GaugeU x * (!![w,0;0,u] * Y * !![u,0;0,w])
    D (D (Z 0 j)) = -(h^2*(x*(x-1))) * Z 0 j :=
  entry77Gauge_scaled_second D prodRule h k hk dh x dx _
    (flex_restore D prodRule u w h huw du dw (entry77GaugeA x) Y hy) j

theorem flex_restore_initial (u w : R) (huw : u*w=1)
    (Y : Matrix (Fin 2) (Fin 2) R) (hY : Y=1) :
    !![w,0;0,u] * Y * !![u,0;0,w] = 1 := by
  rw [hY,mul_one]
  have hwu : w*u=1 := by rw [mul_comm,huw]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,huw,hwu,Matrix.one_apply]

end Q484.Katz
