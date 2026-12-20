import Q484.Crystal.ExceptionNeroRealizationSourceCoordField
import Q484.Division.Normalization
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Crystal.NeroFirstCopy
open Q484.Geometry Q484.Readout Q484.Division Q484.Height Q484.JointCrystal
open Q484.Quant Q484.Mixed Q484.OneEquation Q484.Scales Filter WeierstrassCurve.Affine
attribute [local instance] weierstrassAction
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true

open NumberField
theorem sourceUniformPlaces {K L J : Type} [Field K] [NumberField K] [Field L]
    [Algebra K L] [IsGalois K L] [DecidableEq L] [Fintype J]
    (W : J → WeierstrassCurve.Affine K) [∀ a, (W a).IsElliptic]
    (model : ∀ a, ∃ B : Finset ℕ, ∀ n : ℕ, 0 < n →
      ∀ D : IntermediateField K L, ∀ [NumberField D],
      D = IntermediateField.adjoin K (sourceTorsionCoords (L := L) (W a) n) →
      ∀ q : ℕ, q.Prime → q ∉ B → ∀ v : Ideal (𝓞 K), ∀ [v.IsMaximal],
        v.LiesOver (Ideal.span {(q : ℤ)}) → (n : 𝓞 K) ∉ v →
        ∀ (w : Ideal (𝓞 D)) [w.IsMaximal] [w.LiesOver v],
          let := Localization.AtPrime.algebraOfLiesOver v w
          Algebra.FormallyEtale (Localization.AtPrime v) (Localization.AtPrime w)) :
    ∃ S : Finset ℕ, (∀ q ∈ S, Nat.Prime q) ∧
      ∀ a, ∀ n : ℕ, 0 < n → ∀ D : IntermediateField K L, ∀ [NumberField D],
        D = IntermediateField.fixedField (markedStabilizer K L n (0 : Point ((W a).baseChange L))) →
          unramifiedOutside K D (S ∪ n.primeFactors) := by
  classical
  choose B hB using model
  refine ⟨(Finset.univ.biUnion B).filter Nat.Prime,fun q h => (Finset.mem_filter.mp h).2,?_⟩
  intro a n hn D nf he q hq hex v hv hvq w hw hwv
  rw [sourceCoordField] at he
  have hb : q ∉ B a := fun h => hex (Finset.mem_union_left _ (Finset.mem_filter.mpr
    ⟨Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,h⟩,hq⟩))
  have hp := prime_to_level hn hq (fun h => hex (Finset.mem_union_right _ h)) v hvq

  exact ramificationIdx_one_of_formallyEtale v w (hB a n hn D he q hq hb v hvq hp w)

#print axioms sourceUniformPlaces
end Q484.Crystal.NeroFirstCopy
