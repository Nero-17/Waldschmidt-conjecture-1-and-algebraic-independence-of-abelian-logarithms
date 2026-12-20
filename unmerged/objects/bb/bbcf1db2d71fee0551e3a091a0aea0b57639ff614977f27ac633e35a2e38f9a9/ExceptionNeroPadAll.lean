import Q484.Crystal.ExceptionNeroOrderedDet

namespace Q484.Crystal

theorem exceptionNeroPadPair (w : ℂ) (hw : w^2 = -3) (i : Fin 4)
    (g : NeroSL ℂ) (v : Fin 2 → Fin 2 → ℂ) :
    neroOrderedDet (neroConcreteNormalize (neroConcreteP w) i)
      (neroConcreteNormalize (neroConcreteQ w) i)
      (fun r => ∏ j : Fin 2, g.val.mulVec (v j) (r j)) =
      v 0 0 * v 1 1 - v 0 1 * v 1 0 := by
  have hd := exceptionNeroOrderedDetConcrete w hw i g
  rw [exceptionNeroOrderedDet] at hd
  have factor (p q : ℂ × ℂ) (u : Fin 2 → Fin 2 → ℂ) :
      neroOrderedDet p q (fun r => ∏ j : Fin 2, u j (r j)) =
        (p.1*q.2-p.2*q.1) * (u 0 0*u 1 1-u 0 1*u 1 0) := by
    simp only [neroOrderedDet, LinearMap.sub_apply, neroTensorRow_apply]
    simp [Fin.prod_univ_two, Fin.sum_univ_two]
    ring
  rw [factor _ _ (fun j => g.val.mulVec (v j)), hd, one_mul]
  have hg := g.property
  rw [Matrix.det_fin_two] at hg
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination (v 0 0 * v 1 1 - v 0 1 * v 1 0) * hg

theorem exceptionNeroPadAll {P : Type} [Fintype P] (w : ℂ) (hw : w^2 = -3)
    (tag : P → Fin 4) (g : P → NeroSL ℂ) (v : P → Fin 2 → Fin 2 → ℂ) :
    (∏ b, neroOrderedDet (neroConcreteNormalize (neroConcreteP w) (tag b))
      (neroConcreteNormalize (neroConcreteQ w) (tag b))
      (fun r => ∏ j : Fin 2, (g b).val.mulVec (v b j) (r j))) =
    ∏ b, (v b 0 0 * v b 1 1 - v b 0 1 * v b 1 0) :=
  Finset.prod_congr rfl fun b _ => exceptionNeroPadPair w hw (tag b) (g b) (v b)

#print axioms exceptionNeroPadAll
end Q484.Crystal
