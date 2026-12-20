import Q484.Crystal.ExceptionNeroRealizationSourceCoordField
open scoped NumberField
import Q484.Division.Normalization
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

open NumberField
theorem sourceMilneOpen {K L : Type} [Field K] [NumberField K] [Field L]
    [Algebra K L] [IsAlgClosed L] [IsGalois K L] [DecidableEq L]
    (Y : AbelianVariety K) (W : WeierstrassCurve.Affine K)
    (f : fieldRows Y.variety L ≃+ Point (W.baseChange L))
    (hf : ∀ (gal : L ≃ₐ[K] L) x, f (gal • x) = gal • f x)
    (hg : milneGoodModel Y) (het : milneNormalization L Y) :
    ∃ U : (Spec (.of (𝓞 K))).Opens,
      (basePrimes U : Set (PrimeSpectrum (𝓞 K))).Nonempty ∧
      ∀ n : ℕ, 0 < n → ∀ D : IntermediateField K L, ∀ [NumberField D],
      D = IntermediateField.adjoin K (sourceTorsionCoords (L := L) W n) →
      ∀ (v : Ideal (𝓞 K)) [hv : v.IsMaximal],
        (⟨v, inferInstance⟩ : PrimeSpectrum (𝓞 K)) ∈ basePrimes U → (n : 𝓞 K) ∉ v →
        ∀ (w : Ideal (𝓞 D)) [w.IsMaximal] [w.LiesOver v],
          let := Localization.AtPrime.algebraOfLiesOver v w
          Algebra.FormallyEtale (Localization.AtPrime v) (Localization.AtPrime w) := by
  obtain ⟨U,⟨M⟩⟩ := hg
  refine ⟨U,goodModel_open_nonempty M,?_⟩
  intro n hn D nf he v hv hvU hnv w hw hwv
  have h : markedStabilizer K L n (0 : fieldRows Y.variety L) =
      markedStabilizer K L n (0 : Point (W.baseChange L)) := by
    ext gal
    rw [mem_markedStabilizer,mem_markedStabilizer]
    constructor
    · intro h x hx
      obtain ⟨y,rfl⟩ := f.surjective x
      rw [← hf,h y (by apply f.injective; rw [map_nsmul,hx,smul_zero,smul_zero,map_zero])]
    · intro h x hx
      apply f.injective
      rw [hf]
      exact h _ (by rw [← map_nsmul,hx,smul_zero,map_zero,smul_zero])
  rw [← sourceCoordField,← h,markedField_eq_adjoin,smul_zero] at he
  apply het U M 0 n hn D _ v hvU hnv w
  simpa only [AbelianVariety.extend,map_zero] using he

#print axioms sourceMilneOpen
end Q484.Crystal.NeroFirstCopy
