import Q484.Refs25.TorsionGlobal
import Q484.Refs25.TorsionBase
import Q484.Refs25.TorsionFinite

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open AlgebraicGeometry.Scheme.IdealSheafData

namespace Q484.Local

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private theorem fw_range_snd {X Y T : Scheme.{0}} (i : Y ⟶ X) (p : T ⟶ X) :
    Set.range (pullback.snd i p) = p ⁻¹' Set.range i := by
  ext t
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨pullback.fst i p z, ?_⟩
    exact congrArg (fun h : pullback i p ⟶ X => h z) (pullback.condition (f := i) (g := p))
  · rintro ⟨y, hy⟩
    obtain ⟨z, _, hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := i) (g := p) y t hy
    exact ⟨z, hz⟩

private theorem fw_closed_dimension {K L : Type} [Field K] [Field L] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of K)) (s : Spec (.of L) ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    (Z : Set X) (hz : IsClosed Z) :
    topologicalKrullDim ((pullback.fst f s) ⁻¹' Z) ≤ topologicalKrullDim Z := by
  let I := vanishingIdeal (X := X) ⟨Z, hz⟩
  have hr : Set.range I.subschemeι = Z := I.range_subschemeι
  have hpre : Set.range (pullback.snd I.subschemeι (pullback.fst f s)) =
      (pullback.fst f s) ⁻¹' Z := by
    rw [fw_range_snd, hr]
  rw [← hpre, ← embeddingRangeDimension
    (pullback.snd I.subschemeι (pullback.fst f s)).isClosedEmbedding.toIsEmbedding]
  refine (Scheme.homeoOfIso (pullbackRightPullbackFstIso f s I.subschemeι)).isInducing.topologicalKrullDim_le.trans ?_
  refine (fwGlobalDimension (I.subschemeι ≫ f) s).trans ?_
  apply le_of_eq
  exact (embeddingRangeDimension I.subschemeι.isClosedEmbedding.toIsEmbedding).trans
    (congrArg (fun W : Set X => topologicalKrullDim W) hr)

theorem fw_baseDim {K L : Type} [Field K] [Field L]
    (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (d k : ℕ)
    (Z : Set (incidencePower (Fin k) A.variety).left) (hz : IsClosed Z)
    (hd : topologicalKrullDim Z ≤ d) : topologicalKrullDim (fwClosed A s k Z) ≤ d := by
  letI := fwFiniteType A k
  exact (fw_closed_dimension (incidencePower (Fin k) A.variety).hom s Z hz).trans hd

end Q484.Local

