import Q484.Crystal.ExceptionNeroTraceMany
namespace Q484.Crystal.NeroFirstCopy
open WeierstrassCurve MulOpposite
open scoped TensorProduct
set_option maxHeartbeats 2700000
variable {L : Type} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]

open CategoryTheory AlgebraicGeometry
theorem traceManyUnitGraph {K D H α : Type} [Field K] [CharZero K] [Ring D]
    [AddCommGroup H] [Module K H] (t : Finset α)
    (p : Dᵐᵒᵖ →+* Module.End K H)
    {W : α → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    (red : ∀ i, H ≃ₗ[K] W i)
    {R : Affine L} [R.IsElliptic] (A : α → Affine L) [∀ i, (A i).IsElliptic]
    (base : (traceEndRing R ⊗[ℤ] ℚ) ≃+ D)
    (f : ∀ i, (A i).Point →+ R.Point) (g : ∀ i, R.Point →+ (A i).Point)
    [∀ i, Finite (f i).ker] [∀ i, Finite (g i).ker]
    (hf : ∀ i, TraceRationalMap (f i)) (hg : ∀ i, TraceRationalMap (g i))
    (u : ∀ i, traceEndRing (A i) →+ Module.End K (W i))
    (inv : ∀ i x, g i (f i x) = x) (inv' : ∀ i y, f i (g i y) = y)
    (X : α → Scheme.{0}) (Y : Scheme.{0})
    (π : ∀ i, X i ⟶ Y)
    (pts : ∀ i, (X i ⟶ Y) → (A i).Point → R.Point)
    (faith : ∀ i ∈ t, Function.Injective (pts i))
    (read : ∀ i, (X i ⟶ Y) → H →ₗ[K] W i)
    (redNat : ∀ i ∈ t, ∀ z, read i (π i) z = red i z)
    (charts : ∀ i ∈ t, ∀ s : traceEndRing (A i),
      ∃ (a : X i ⟶ X i) (b : Y ⟶ Y),
        (∀ x, pts i (a ≫ π i) x = f i (s.val x)) ∧
        (∀ x, pts i (π i ≫ b) x = (tracePush (f i) (g i) (hf i) (hg i) s).val (f i x)) ∧
        (∀ z, read i (a ≫ π i) z = u i s (read i (π i) z)) ∧
        (∀ z, read i (π i ≫ b) z = read i (π i)
          (p (op (base ((tracePush (f i) (g i) (hf i) (hg i) s) ⊗ₜ[ℤ] (1 : ℚ)))) z))) :
    ∃ index : ∀ i, (traceEndRing (A i) ⊗[ℤ] ℚ) ≃+ D,
      ∀ i ∈ t, ∀ s z, u i s (red i z) =
        red i (p (op (index i (s ⊗ₜ[ℤ] (1 : ℚ)))) z) := by
  refine traceManyIndex t p red A base f g hf hg (fun _ => 1) (fun _ => one_ne_zero)
    (fun i x => by rw [inv, one_smul]) (fun i y => by rw [inv', one_smul])
    (fun i s => u i s) ?_
  intro i hi s z
  obtain ⟨a,b,ha,hb,pre,post⟩ := charts i hi s
  have eq : a ≫ π i = π i ≫ b := by
    apply faith i hi
    funext x
    rw [ha,hb]
    change f i (s.val x) = f i (s.val (g i (f i x)))
    rw [inv]
  rw [one_smul, ← redNat i hi z, ← pre, eq, post, redNat i hi]

#print axioms traceManyUnitGraph
end Q484.Crystal.NeroFirstCopy
