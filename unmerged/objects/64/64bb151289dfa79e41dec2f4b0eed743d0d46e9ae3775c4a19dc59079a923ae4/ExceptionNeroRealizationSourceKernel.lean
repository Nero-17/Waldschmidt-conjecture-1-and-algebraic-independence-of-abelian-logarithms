import Q484.Crystal.ExceptionNeroRealizationSourceOriented
import Q484.Crystal.ExceptionNeroRealizationSourceFactors
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Crystal.NeroFirstCopy
open Q484.Geometry Q484.Readout Q484.Division Q484.Height Q484.JointCrystal
open Q484.Quant Q484.Mixed Q484.OneEquation Q484.Scales Filter WeierstrassCurve.Affine
attribute [local instance] weierstrassAction
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true

variable {K L I : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L]
    {A : AbelianVariety K} {W : I × Fin 4 → WeierstrassCurve.Affine K}
    (f : fieldRows A.variety L ≃+ (∀ a, Point ((W a).baseChange L)))
    (hf : ∀ (gal : L ≃ₐ[K] L) x a, f (gal • x) a = gal • f x a)

include hf in
theorem sourceZeroKernel (N : ℕ) (Q : fieldRows A.variety L) (hQ : N • Q = 0) :
    markedStabilizer K L N Q =
      ⨅ a, markedStabilizer K L N (0 : Point ((W a).baseChange L)) := by
  obtain ⟨incl,inj,eqv⟩ := sourceFactors f hf
  ext gal
  rw [mem_markedStabilizer,Subgroup.mem_iInf]
  constructor
  · intro h a
    apply mem_markedStabilizer.mpr
    intro x hx
    apply inj a
    rw [eqv]
    apply h
    rw [← map_nsmul,hx,smul_zero,map_zero,hQ]
  · intro h x hx
    apply f.injective
    funext a
    rw [hf]
    apply (mem_markedStabilizer.mp (h a))
    change (N • f x) a = _
    rw [← map_nsmul,hx,hQ,map_zero,smul_zero]
    rfl

include hf in
theorem sourceZeroUnramified [NumberField K] (S : Finset ℕ)
    (good : ∀ n : ℕ, 0 < n → ∀ D : IntermediateField K L, ∀ [NumberField D],
      D = IntermediateField.fixedField
        (⨅ a, markedStabilizer K L n (0 : Point ((W a).baseChange L))) →
        unramifiedOutside K D (S ∪ n.primeFactors)) :
    milneMarkedField (A := A) L 0 S := by
  intro n hn Q hQ D nf he
  rw [map_zero] at hQ
  rw [sourceZeroKernel f hf n Q hQ] at he
  exact good n hn D he

end Q484.Crystal.NeroFirstCopy
