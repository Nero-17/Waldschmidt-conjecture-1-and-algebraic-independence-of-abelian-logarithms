import Q484.Crystal.ExceptionNeroFirstIntegralPlaces
namespace Q484.Crystal.NeroFirstCopy
open Module MulOpposite TensorProduct
open scoped Classical
set_option backward.isDefEq.respectTransparency true

theorem firstClearComm {K D H W S : Type} [Field K] [CharZero K] [Ring D]
    [AddCommGroup H] [Module K H] [AddCommGroup W] [Module K W]
    (p : Dᵐᵒᵖ →+* Module.End K H) (v : Dᵐᵒᵖ →+* Module.End K W)
    (red : H →ₗ[K] W) (inc : S → D)
    (clear : ∀ d, ∃ n : ℕ, n ≠ 0 ∧ ∃ s, inc s = n • d)
    (comm : ∀ s z, v (op (inc s)) (red z) = red (p (op (inc s)) z)) (d : D) (z : H) :
    v (op d) (red z) = red (p (op d) z) := by
  obtain ⟨n, hn, s, hs⟩ := clear d
  have e := comm s z
  have o : op (n • d) = n • op d := map_nsmul (opAddEquiv : D ≃+ Dᵐᵒᵖ) n d
  rw [hs, o, map_nsmul, map_nsmul, LinearMap.smul_apply, LinearMap.smul_apply,
    map_nsmul, ← Nat.cast_smul_eq_nsmul K, ← Nat.cast_smul_eq_nsmul K] at e
  have h := congrArg (fun a : W => (n : K)⁻¹ • a) e
  simpa only [inv_smul_smul₀ (Nat.cast_ne_zero.mpr hn : (n : K) ≠ 0)] using h

#print axioms firstClearComm
end Q484.Crystal.NeroFirstCopy
