import Q484.Crystal.ExceptionNeroTraceRed
namespace Q484.Crystal.NeroFirstCopy
open WeierstrassCurve MulOpposite
open scoped TensorProduct
set_option maxHeartbeats 1800000
variable {L : Type} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]

theorem traceManyIndex {K D H α : Type} [Field K] [CharZero K] [Ring D]
    [AddCommGroup H] [Module K H] (t : Finset α)
    (p : Dᵐᵒᵖ →+* Module.End K H)
    {W : α → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    (red : ∀ i, H ≃ₗ[K] W i)
    {R : Affine L} [R.IsElliptic] (A : α → Affine L) [∀ i, (A i).IsElliptic]
    (base : (traceEndRing R ⊗[ℤ] ℚ) ≃+ D)
    (f : ∀ i, (A i).Point →+ R.Point) (g : ∀ i, R.Point →+ (A i).Point)
    [∀ i, Finite (f i).ker] [∀ i, Finite (g i).ker]
    (hf : ∀ i, TraceRationalMap (f i)) (hg : ∀ i, TraceRationalMap (g i))
    (n : α → ℕ) (hn : ∀ i, n i ≠ 0)
    (h : ∀ i x, g i (f i x) = n i • x) (j : ∀ i y, f i (g i y) = n i • y)
    (u : ∀ i, traceEndRing (A i) → Module.End K (W i))
    (scaled : ∀ i ∈ t, ∀ s z, n i • u i s (red i z) =
      red i (p (op (base (tracePush (f i) (g i) (hf i) (hg i) s ⊗ₜ[ℤ] (1 : ℚ)))) z)) :
    ∃ index : ∀ i, (traceEndRing (A i) ⊗[ℤ] ℚ) ≃+ D,
      ∀ i ∈ t, ∀ s z, u i s (red i z) =
        red i (p (op (index i (s ⊗ₜ[ℤ] (1 : ℚ)))) z) := by
  let index := fun i => (traceIndex (f i) (g i) (hf i) (hg i) (n i) (hn i) (h i) (j i)).trans base
  refine ⟨index, ?_⟩
  intro i hi s z
  have eq : base (tracePush (f i) (g i) (hf i) (hg i) s ⊗ₜ[ℤ] (1 : ℚ)) =
      n i • index i (s ⊗ₜ[ℤ] (1 : ℚ)) := by
    let F := TensorProduct.mk ℤ (↥(traceEndRing R)) ℚ (tracePush (f i) (g i) (hf i) (hg i) s)
    change base (F 1) = n i • base (F (1 / (n i : ℚ) * 1))
    rw [← map_nsmul, ← map_nsmul, nsmul_eq_mul, mul_one, one_div,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (hn i))]
  have e := scaled i hi s z
  have o (a : D) : op (n i • a) = n i • op a :=
    map_nsmul (opAddEquiv : D ≃+ Dᵐᵒᵖ) (n i) a
  rw [eq, o, map_nsmul, LinearMap.smul_apply, map_nsmul,
    ← Nat.cast_smul_eq_nsmul K, ← Nat.cast_smul_eq_nsmul K] at e
  have he := congrArg (fun a : W i => (n i : K)⁻¹ • a) e
  simpa only [inv_smul_smul₀ (Nat.cast_ne_zero.mpr (hn i) : (n i : K) ≠ 0)] using he

#print axioms traceManyIndex
end Q484.Crystal.NeroFirstCopy
