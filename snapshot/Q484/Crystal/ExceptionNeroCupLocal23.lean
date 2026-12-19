import Q484.Crystal.ExceptionNeroCupOrdered23
import Q484.Crystal.ExceptionNeroCupCancel23
import Q484.Crystal.ExceptionNeroCupQDet23
import Q484.Crystal.ExceptionNeroCupArrowDet23
namespace Q484.Crystal.NeroFirstCopy
open Module MulOpposite
open scoped TensorProduct
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency true
theorem cupLocal23 {F k K H D E T : Type} [Field F] [Field k] [Field K]
    [CharZero K] [CharZero k] [CharZero F] [Algebra k K]
    [AddCommGroup H] [Module K H] [Ring D]
    [AddCommGroup E] [Module k E] [AddCommGroup T] [Module k T]
    (i : Fin 4) (τ : F →+* k) (A : Matrix (Fin 2) (Fin 2) F)
    (f : Basis (Fin 2) k T) (d : Basis (Fin 2) k E) (q : T →ₗ[k] E)
    (matrix : (LinearMap.toMatrix f d q).transpose = ((firstQuotientScale i : F) • A).map τ)
    (hA : A.det = 1)
    (p : Dᵐᵒᵖ →+* Module.End K H) (w j : D)
    (hw : w^2 = -3) (hj : j^2 = -1) (ha : j*w = -(w*j))
    (g : (K × K) ≃ₗ[K] H) (x : H ≃ₗ[K] (K ⊗[k] E)) (y : H ≃ₗ[K] (K ⊗[k] T))
    (nat : ∀ z, q.baseChange K (y z) = x (p (op (firstQuotientArrow w j i)) z))
    (source : (d.baseChange K).repr (x (g (1,0))) 0 * (d.baseChange K).repr (x (g (0,1))) 1 -
      (d.baseChange K).repr (x (g (1,0))) 1 * (d.baseChange K).repr (x (g (0,1))) 0 = 1) :
    (f.baseChange K).repr (y (g (1,0))) 0 * (f.baseChange K).repr (y (g (0,1))) 1 -
      (f.baseChange K).repr (y (g (1,0))) 1 * (f.baseChange K).repr (y (g (0,1))) 0 = 1 := by
  have hq := cupQDet23 (K := K) i τ A f d q matrix hA
  have hp := cupArrowDet23 p (cupOrderedBasis23 g) w j hw hj ha i
  rw [← cupOrdered23 g (f.baseChange K) y]
  exact cupCancel23 (cupOrderedBasis23 g) (f.baseChange K) (d.baseChange K)
    x y (q.baseChange K) (p (op (firstQuotientArrow w j i))) nat
    ((cupOrdered23 g (d.baseChange K) x).trans source)
    (hp.trans hq.1.symm) (fun h => hq.2 (hq.1.symm.trans h))
#print axioms cupLocal23
end Q484.Crystal.NeroFirstCopy
