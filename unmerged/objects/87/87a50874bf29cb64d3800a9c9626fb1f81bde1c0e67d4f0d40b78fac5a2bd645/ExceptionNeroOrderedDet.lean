import Q484.Crystal.ExceptionNeroFourOrdered
import Q484.Crystal.ExceptionNeroConcrete

namespace Q484.Crystal
noncomputable section

def neroOrderedDet (p q : ℂ × ℂ) : ((Fin 2 → Fin 2) → ℂ) →ₗ[ℂ] ℂ :=
  neroTensorRow ![![p.1,p.2],![q.1,q.2]] - neroTensorRow ![![q.1,q.2],![p.1,p.2]]

theorem exceptionNeroOrderedDet (p q : ℂ × ℂ) (g : NeroSL ℂ) :
    neroOrderedDet p q (fun r => ∏ j : Fin 2,
      g.val.mulVec (Pi.single j (1 : ℂ)) (r j)) = p.1*q.2-p.2*q.1 := by
  have hd := g.property
  rw [Matrix.det_fin_two] at hd
  simp only [neroOrderedDet, LinearMap.sub_apply, neroTensorRow_apply]
  simp [Fin.prod_univ_two, Fin.sum_univ_two, Matrix.mulVec, dotProduct, Pi.single_apply]
  linear_combination (p.1*q.2-p.2*q.1) * hd

theorem exceptionNeroOrderedDetConcrete (w : ℂ) (hw : w^2 = -3)
    (i : Fin 4) (g : NeroSL ℂ) :
    neroOrderedDet (neroConcreteNormalize (neroConcreteP w) i)
      (neroConcreteNormalize (neroConcreteQ w) i)
      (fun r => ∏ j : Fin 2, g.val.mulVec (Pi.single j (1 : ℂ)) (r j)) = 1 := by
  rw [exceptionNeroOrderedDet]
  fin_cases i <;> norm_num [neroConcreteNormalize, neroConcreteP, neroConcreteQ]
  all_goals linear_combination (-9/196 : ℂ) * hw

theorem exceptionNeroOrderedDetRead {I : Type} (a : I) (w : ℂ)
    (hw : w^2 = -3) (i : Fin 4) :
    (fun _ : I → NeroSL ℂ => (1 : ℂ)) ∈ LinearMap.range
      (neroOrderedRead (fun (_ : Unit) (_ : Fin 2) => a)
        (fun _ => neroOrderedDet (neroConcreteNormalize (neroConcreteP w) i)
          (neroConcreteNormalize (neroConcreteQ w) i))) := by
  simpa only [exceptionNeroOrderedDetConcrete w hw] using
    exceptionNeroOrderedPure (fun (_ : Unit) (_ : Fin 2) => a)
      (fun _ => neroOrderedDet (neroConcreteNormalize (neroConcreteP w) i)
        (neroConcreteNormalize (neroConcreteQ w) i)) () (fun j => Pi.single j (1 : ℂ))

#print axioms exceptionNeroOrderedDetRead
end
end Q484.Crystal
