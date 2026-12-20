import Q484.Crystal.ExceptionNeroRealizationSourceKernel
import Q484.Crystal.ExceptionNeroRealizationSourcePoint
import Q484.Crystal.ExceptionNeroRealizationSourceInertia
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
theorem sourceSingleUnramified [NumberField K] [IsGalois K L] (S : Finset ℕ)
    (good : ∀ a, ∀ n : ℕ, 0 < n → ∀ D : IntermediateField K L, ∀ [NumberField D],
      D = IntermediateField.fixedField
        (markedStabilizer K L n (0 : Point ((W a).baseChange L))) →
        unramifiedOutside K D (S ∪ n.primeFactors)) :
    milneMarkedField (A := A) L 0 S := by
  intro n hn Q hQ D nf he
  rw [map_zero] at hQ
  let H (a : I × Fin 4) := markedStabilizer K L n (0 : Point ((W a).baseChange L))
  have hd : D = IntermediateField.fixedField (⨅ a, H a) := by
    rwa [sourceZeroKernel f hf n Q hQ] at he
  haveI : (markedStabilizer K L n Q).Normal :=
    markedStabilizer_normal (fun τ => by rw [hQ,smul_zero])
  haveI : Normal K D := by rw [he]; infer_instance
  haveI : IsGalois K D := by constructor <;> infer_instance
  apply sourceIntersectionUnramified H _ _ D hd
  intro a
  let F := IntermediateField.fixedField (H a)
  have hle : F ≤ D := by
    rw [hd]
    intro x hx
    apply (IntermediateField.mem_fixedField_iff _ x).mpr
    intro τ hτ
    exact (IntermediateField.mem_fixedField_iff _ x).mp hx τ ((iInf_le H a) hτ)
  haveI : FiniteDimensional K D := Module.Finite.of_restrictScalars_finite ℚ K D
  haveI : FiniteDimensional K F := FiniteDimensional.of_injective
    (IntermediateField.inclusion hle).toLinearMap (IntermediateField.inclusion hle).injective
  haveI : NumberField F := by
    haveI : FiniteDimensional ℚ F := Module.Finite.trans K F
    constructor <;> infer_instance
  haveI : (H a).Normal := markedStabilizer_normal (fun τ => by rw [smul_zero,smul_zero])
  haveI : Normal K F := by unfold F; infer_instance
  exact ⟨inferInstance,by constructor <;> infer_instance, sourcePointClosed (K := K) (L := L) (W a) n,
    good a n hn F rfl⟩

end Q484.Crystal.NeroFirstCopy
