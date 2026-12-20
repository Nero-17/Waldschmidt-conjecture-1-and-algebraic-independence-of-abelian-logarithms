import Q484.Crystal.ExceptionNeroConcrete

namespace Q484.Crystal

theorem exceptionNeroConcreteMate {K : Type} [Field K] [CharZero K]
    (bar : K ≃+* K) (w : K) (hw : w^2 = -3) (hb : bar w = -w) (i : Fin 4) :
    let p := neroConcreteNormalize (neroConcreteP w) i
    let q := neroConcreteNormalize (neroConcreteQ w) i
    q = (-bar p.2, bar p.1) ∧
      (!![p.1,p.2;q.1,q.2] : Matrix (Fin 2) (Fin 2) K).det = 1 := by
  dsimp only
  constructor
  · apply Prod.ext <;> fin_cases i <;>
      norm_num [neroConcreteNormalize,neroConcreteP,neroConcreteQ,hb,map_ofNat] <;> ring
  · rw [Matrix.det_fin_two]
    fin_cases i <;> norm_num [neroConcreteNormalize,neroConcreteP,neroConcreteQ]
    all_goals linear_combination (-9/196 : K) * hw

#print axioms exceptionNeroConcreteMate
end Q484.Crystal


