import N9FWReducedSupport
import N9FWOverMono

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open AlgebraicGeometry.Scheme.IdealSheafData
namespace Q484.Local
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {K L : Type} [Field K] [Field L] (A : AbelianVariety K)
    (s : Spec (.of L) ⟶ Spec (.of K)) (k : ℕ)

theorem n9_fw_over_actual (W : Set (fwBase A s k)) (a : ℕ)
    (hw : IsClosed W) (hi : IsIrreducible W) (hd : topologicalKrullDim W = a) :
    let B := Over.mk (pullback.snd (incidencePower (Fin k) A.variety).hom s)
    let I := vanishingIdeal (X := fwBase A s k) ⟨W,hw⟩
    let Z := Over.mk (I.subschemeι ≫ B.hom)
    let j : Z ⟶ B := Over.homMk I.subschemeι rfl
    Mono j ∧ IsClosedImmersion j.left ∧ AlgebraicGeometry.IsReduced Z.left ∧
      IrreducibleSpace Z.left ∧ topologicalKrullDim Z.left = a ∧ Set.range j.left = W ∧
      ∀ x : fieldSource L ⟶ B, x.left (⊥ : PrimeSpectrum L) ∈ W ↔
        ∃! z : fieldSource L ⟶ Z, z ≫ j = x :=
  n9_fw_over_mono A s k W a hw hi hd
    (fun V b hv hir hdim => n9_fw_reduced_support A s k V b hv hir hdim)

#print axioms n9_fw_over_actual
end Q484.Local
