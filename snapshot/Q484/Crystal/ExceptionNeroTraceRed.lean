import Q484.Crystal.ExceptionNeroTraceIndex
import Q484.Crystal.ExceptionNeroFirstClearComm
import Q484.Crystal.ExceptionNeroFirstTensorPlaces
namespace Q484.Crystal.NeroFirstCopy
open WeierstrassCurve MulOpposite
open scoped TensorProduct
set_option maxHeartbeats 1200000
variable {L : Type} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
  {V W : Affine L} [V.IsElliptic] [W.IsElliptic]

theorem traceIndex_red {K D H U : Type} [Field K] [CharZero K] [Ring D]
    [AddCommGroup H] [Module K H] [AddCommGroup U] [Module K U]
    (p : Dᵐᵒᵖ →+* Module.End K H) (v : Dᵐᵒᵖ →+* Module.End K U)
    (red : H →ₗ[K] U) (ref : (traceEndRing W ⊗[ℤ] ℚ) ≃+ D)
    (f : V.Point →+ W.Point) (g : W.Point →+ V.Point)
    [Finite f.ker] [Finite g.ker] (hf : TraceRationalMap f) (hg : TraceRationalMap g)
    (n : ℕ) (hn : n ≠ 0) (h : ∀ x, g (f x) = n • x) (j : ∀ y, f (g y) = n • y)
    (comm : ∀ s z, v (op (ref (tracePush f g hf hg s ⊗ₜ[ℤ] (1 : ℚ)))) (red z) =
      red (p (op (ref (tracePush f g hf hg s ⊗ₜ[ℤ] (1 : ℚ)))) z)) (d : D) (z : H) :
    v (op d) (red z) = red (p (op d) z) := by
  refine firstClearComm p v red (fun s => ref (tracePush f g hf hg s ⊗ₜ[ℤ] (1 : ℚ)))
    ?_ comm d z
  intro a
  obtain ⟨m, hm, s, hs⟩ := firstTensorDen ((traceIndex f g hf hg n hn h j).trans ref) a
  refine ⟨n * m, mul_ne_zero hn hm, s, ?_⟩
  rw [← smul_smul, ← hs]
  change _ = n • ref (tracePush f g hf hg s ⊗ₜ[ℤ] (1 / (n : ℚ) * 1))
  rw [← map_nsmul]
  have hq : n • (1 / (n : ℚ) * 1) = 1 := by
    rw [nsmul_eq_mul, mul_one, one_div, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn)]
  let F := TensorProduct.mk ℤ (↥(traceEndRing W)) ℚ (tracePush f g hf hg s)
  change ref (F 1) = ref (n • F (1 / (n : ℚ) * 1))
  rw [← map_nsmul, hq]

#print axioms traceIndex_red
end Q484.Crystal.NeroFirstCopy
