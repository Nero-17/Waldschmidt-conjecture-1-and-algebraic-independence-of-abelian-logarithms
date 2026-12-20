import Q484.Crystal.ExceptionNeroGateMate

namespace Q484.Crystal
variable {L I : Type} [Field L]

theorem exceptionMateTwiceN6 (bar : L ≃+* L) (hb : ∀ x, bar (bar x) = x)
    (g : NeroSL L) : (neroMateSL bar (neroMateSL bar g)).val = -g.val := by
  ext i j
  fin_cases i <;> simp [neroMateSL, Matrix.vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, hb]

noncomputable def neroNormN6 (bar : L ≃+* L) (F : (I → NeroSL L) → L)
    (g : I → NeroSL L) : L :=
  F g * bar (F (fun i => neroMateSL bar (g i)))

theorem exceptionNormFixedN6 (bar : L ≃+* L) (hb : ∀ x, bar (bar x) = x)
    (F : (I → NeroSL L) → L)
    (even : ∀ x y : I → NeroSL L, (∀ i, (y i).val = -(x i).val) → F y = F x) :
    ∀ g, bar (neroNormN6 bar F (fun i => neroMateSL bar (g i))) = neroNormN6 bar F g := by
  intro g
  have h := even g (fun i => neroMateSL bar (neroMateSL bar (g i)))
    (fun i => exceptionMateTwiceN6 bar hb (g i))
  unfold neroNormN6
  rw [map_mul, hb, h, mul_comm]

#print axioms exceptionNormFixedN6
end Q484.Crystal

