import Q484.Crystal.ExceptionNeroTraceMany
namespace Q484.Crystal.NeroFirstCopy
open WeierstrassCurve MulOpposite
open scoped TensorProduct
set_option maxHeartbeats 1800000
variable {L : Type} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]

theorem traceManyPull {K D H α : Type} [Field K] [CharZero K] [Ring D]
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
    (u : ∀ i, traceEndRing (A i) →+ Module.End K (W i))
    (pull : ∀ i, ((A i).Point →+ R.Point) → H →ₗ[K] W i)
    (pre : ∀ i ∈ t, ∀ (s : traceEndRing (A i)) (a : (A i).Point →+ R.Point),
      TraceRationalMap a → ∀ z, pull i (a.comp s.val) z = u i s (pull i a z))
    (post : ∀ i ∈ t, ∀ (r : traceEndRing R) (a : (A i).Point →+ R.Point),
      TraceRationalMap a → ∀ z, pull i (r.val.comp a) z =
        pull i a (p (op (base (r ⊗ₜ[ℤ] (1 : ℚ)))) z))
    (nat : ∀ i ∈ t, ∀ z, pull i (f i) z = red i z) :
    ∃ index : ∀ i, (traceEndRing (A i) ⊗[ℤ] ℚ) ≃+ D,
      ∀ i ∈ t, ∀ s z, u i s (red i z) =
        red i (p (op (index i (s ⊗ₜ[ℤ] (1 : ℚ)))) z) := by
  refine traceManyIndex t p red A base f g hf hg n hn h j (fun i s => u i s) ?_
  intro i hi s z
  have eq : (tracePush (f i) (g i) (hf i) (hg i) s).val.comp (f i) =
      (f i).comp (n i • s).val := by
    ext x
    change f i (s.val (g i (f i x))) = f i (n i • s.val x)
    rw [h, map_nsmul]
  have e := post i hi (tracePush (f i) (g i) (hf i) (hg i) s) (f i) (hf i) z
  rw [eq, pre i hi (n i • s) (f i) (hf i), map_nsmul, LinearMap.smul_apply,
    nat i hi, nat i hi] at e
  exact e

#print axioms traceManyPull
end Q484.Crystal.NeroFirstCopy
