import JMapSevenN9FWAbelianSpecialization
import Q484.Curve.StollScheme
import Mathlib.AlgebraicGeometry.Artinian

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped CategoryTheory.MonObj Classical

namespace Q484.Local
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 8192

variable {K L : Type} [Field K] [Field L]

private theorem n9_zero_closed_finite (B : AbelianVariety L)
    (W : Set B.variety.left) (hw : IsClosed W) (hd : topologicalKrullDim W ≤ 0) :
    W.Finite := by
  let I := vanishingIdeal (X := B.variety.left) ⟨W, hw⟩
  have hr : Set.range I.subschemeι = W := I.range_subschemeι
  let e : I.subscheme ≃ₜ W :=
    I.subschemeι.isEmbedding.toHomeomorph.trans (.setCongr hr)
  have hz : topologicalKrullDim I.subscheme ≤ 0 :=
    (IsHomeomorph.topologicalKrullDim_eq e e.isHomeomorph).le.trans hd
  haveI : IsLocallyNoetherian I.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (I.subschemeι ≫ B.variety.hom)
  haveI : CompactSpace I.subscheme :=
    QuasiCompact.compactSpace_of_compactSpace (I.subschemeι ≫ B.variety.hom)
  haveI : IsLocallyArtinian I.subscheme :=
    IsLocallyArtinian.of_topologicalKrullDim_le_zero hz
  haveI : Finite I.subscheme := finite_of_compact_of_discrete
  rw [← hr]
  exact Set.finite_range I.subschemeι

variable [NumberField K] [CharZero L] [IsAlgClosed L]
    (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (k : ℕ)

theorem n9_zero_dimensional_cosets (W : Set (fwBase A s k))
    (hw : IsClosed W) (hd : topologicalKrullDim W ≤ 0) :
    ∃ S : Finset (Fin k → (Over.mk s ⟶ A.variety)),
      (∀ u, u ∈ S ↔ fwEval A s k u ∈ W) ∧
      ∀ N : ℕ, 0 < N → ∀ b : Fin k → (Over.mk s ⟶ A.variety),
        ∃ T : Finset (Fin k → (Over.mk s ⟶ A.variety)),
          (∀ u, u ∈ T ↔ fwEval A s k u ∈ W ∧ ∀ i, (u i)^N = (b i)^N) ∧
          T.card ≤ S.card := by
  have hW : W.Finite := n9_zero_closed_finite (n9FWActualAbelian A s k) W hw hd
  have hinj : Function.Injective (fwEval A s k) := by
    intro u v huv
    apply (fwProductEquiv A s k).symm.injective
    apply (fwPointEquiv A s k).injective
    exact Q484.Curve.stoll_support_injective (n9FWActualAbelian A s k).variety huv
  have hS : (fwEval A s k ⁻¹' W).Finite := hW.preimage hinj.injOn
  refine ⟨hS.toFinset, fun u => hS.mem_toFinset, ?_⟩
  intro N _ b
  let p := fun u : Fin k → (Over.mk s ⟶ A.variety) => ∀ i, (u i)^N = (b i)^N
  refine ⟨hS.toFinset.filter p, ?_, Finset.card_filter_le _ _⟩
  intro u
  exact Finset.mem_filter.trans (and_congr hS.mem_toFinset Iff.rfl)

#print axioms n9_zero_dimensional_cosets
end Q484.Local
