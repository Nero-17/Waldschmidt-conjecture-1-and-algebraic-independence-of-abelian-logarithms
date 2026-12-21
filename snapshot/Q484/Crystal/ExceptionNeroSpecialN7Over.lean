import Q484.Crystal.ExceptionNeroSpecialN7PointExt
import Q484.Crystal.ExceptionNeroTraceMany
namespace Q484.Crystal.NeroFirstCopy
open WeierstrassCurve MulOpposite
open scoped TensorProduct
set_option maxHeartbeats 2700000
variable {L : Type} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]

open CategoryTheory AlgebraicGeometry MonoidalCategory
theorem traceManyUnitOver {K D H α : Type} [Field K] [CharZero K] [Ring D]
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
    (X : α → Over (Spec (.of L))) (Y : Over (Spec (.of L)))
    [∀ i, IsReduced (X i).left] [∀ i, LocallyOfFiniteType (X i).hom]
    [LocallyOfFiniteType Y.hom] [IsSeparated Y.hom]
    (π : ∀ i, X i ⟶ Y)
    (xpt : ∀ i, (𝟙_ (Over (Spec (.of L))) ⟶ X i) → (A i).Point)
    (ypt : (𝟙_ (Over (Spec (.of L))) ⟶ Y) ≃ R.Point)
    (hπ : ∀ i ∈ t, ∀ P, ypt (P ≫ π i) = f i (xpt i P))
    (read : ∀ i, (X i ⟶ Y) → H →ₗ[K] W i)
    (basis : Module.Basis (Fin 2) K H)
    (cols : ∀ i ∈ t, ∀ j, read i (π i) (basis j) = red i (basis j))
    (charts : ∀ i ∈ t, ∀ s : traceEndRing (A i),
      ∃ (a : X i ⟶ X i) (b : Y ⟶ Y),
        (∀ P, xpt i (P ≫ a) = s.val (xpt i P)) ∧
        (∀ P, ypt (P ≫ b) = (tracePush (f i) (g i) (hf i) (hg i) s).val (ypt P)) ∧
        (∀ j, read i (a ≫ π i) (basis j) = u i s (read i (π i) (basis j))) ∧
        (∀ j, read i (π i ≫ b) (basis j) = read i (π i)
          (p (op (base ((tracePush (f i) (g i) (hf i) (hg i) s) ⊗ₜ[ℤ] (1 : ℚ)))) (basis j)))) :
    ∃ index : ∀ i, (traceEndRing (A i) ⊗[ℤ] ℚ) ≃+ D,
      ∀ i ∈ t, ∀ s z, u i s (red i z) =
        red i (p (op (index i (s ⊗ₜ[ℤ] (1 : ℚ)))) z) := by
  refine traceManyIndex t p red A base f g hf hg (fun _ => 1) (fun _ => one_ne_zero)
    (fun i x => by rw [inv, one_smul]) (fun i y => by rw [inv', one_smul])
    (fun i s => u i s) ?_
  intro i hi s z
  obtain ⟨a,b,ha,hb,pre,post⟩ := charts i hi s
  have eq : a ≫ π i = π i ≫ b := by
    apply specialN7PointExt
    intro P
    apply ypt.injective
    rw [← Category.assoc, ← Category.assoc, hπ i hi, ha, hb, hπ i hi]
    change f i (s.val (xpt i P)) = f i (s.val (g i (f i (xpt i P))))
    rw [inv]
  have hr : read i (π i) = (red i).toLinearMap := by
    apply basis.ext
    exact cols i hi
  have comm : (u i s).comp (red i).toLinearMap = (red i).toLinearMap.comp
      (p (op (base ((tracePush (f i) (g i) (hf i) (hg i) s) ⊗ₜ[ℤ] (1 : ℚ))))) := by
    apply basis.ext
    intro j
    rw [← hr, LinearMap.comp_apply, LinearMap.comp_apply, ← pre, eq, post]
  rw [one_smul]
  exact LinearMap.congr_fun comm z

#print axioms traceManyUnitOver
end Q484.Crystal.NeroFirstCopy