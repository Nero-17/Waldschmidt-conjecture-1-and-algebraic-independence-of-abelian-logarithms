import Q484.Crystal.ExceptionNeroCupLocal23
import Q484.Crystal.ExceptionNeroCupCMRead23
namespace Q484.Crystal.NeroFirstCopy
open Module MulOpposite IsLocalRing
open scoped TensorProduct
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency true
theorem cupLocalRead23 {F k K H D L α : Type} [Field F] [Field k] [Field K]
    [CharZero K] [CharZero k] [CharZero F] [Algebra k K]
    [AddCommGroup H] [Module K H] [Ring D]
    [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L]
    {n : ℕ} (e : Fin n → α) (E : α → Type) (T : Fin n × Fin 4 → Type)
    [∀ i, AddCommGroup (E i)] [∀ i, Module k (E i)]
    [∀ l, AddCommGroup (T l)] [∀ l, Module k (T l)]
    (BV : ValuationSubring L) [CharP (ResidueField BV) 3] (lift : L →+* K)
    (g : (K × K) ≃ₗ[K] H)
    (d : ∀ i, Basis (Fin 2) k (E i)) (x : ∀ i, H ≃ₗ[K] (K ⊗[k] E i))
    (cup : ∀ i, (K ⊗[k] E i) →ₗ[K] (K ⊗[k] E i) →ₗ[K] K)
    (alt : ∀ i z, cup i z z = 0)
    (target : ∀ i, cup i ((d i).baseChange K 0) ((d i).baseChange K 1) = 1)
    (m : α → BV)
    (rows : ∀ i, cup i (x i (g (1,0))) (x i (g (0,1))) = lift (m i : L))
    (layers : ∀ i r, (-3 : firstCMLevelRing BV r) *
      algebraMap BV (firstCMLevelRing BV r) (m i) = -3)
    (τ : F →+* k) (A : Fin n × Fin 4 → Matrix (Fin 2) (Fin 2) F)
    (f : ∀ l, Basis (Fin 2) k (T l)) (y : ∀ l, H ≃ₗ[K] (K ⊗[k] T l))
    (qmap : ∀ l, T l →ₗ[k] E (e l.1))
    (matrix : ∀ l, (LinearMap.toMatrix (f l) (d (e l.1)) (qmap l)).transpose =
      ((firstQuotientScale l.2 : F) • A l).map τ)
    (hA : ∀ l, (A l).det = 1)
    (p : Dᵐᵒᵖ →+* Module.End K H) (w j : D)
    (hw : w^2 = -3) (hj : j^2 = -1) (ha : j*w = -(w*j))
    (nat : ∀ l z, (qmap l).baseChange K (y l z) =
      x (e l.1) (p (op (firstQuotientArrow w j l.2)) z)) :
    ∀ l : Fin n × Fin 4,
      ((f l).baseChange K).repr (y l (g (1,0))) 0 * ((f l).baseChange K).repr (y l (g (0,1))) 1 -
      ((f l).baseChange K).repr (y l (g (1,0))) 1 * ((f l).baseChange K).repr (y l (g (0,1))) 0 = 1 := by
  have source := cupCMRead23 (Z := fun i => K ⊗[k] E i) BV lift
    (fun i => (d i).baseChange K) x g cup alt target m rows layers
  intro l
  exact cupLocal23 l.2 τ (A l) (f l) (d (e l.1)) (qmap l) (matrix l) (hA l)
    p w j hw hj ha g (x (e l.1)) (y l) (nat l) (source (e l.1))
#print axioms cupLocalRead23
end Q484.Crystal.NeroFirstCopy
