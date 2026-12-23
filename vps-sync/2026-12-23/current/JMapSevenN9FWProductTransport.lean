import N9FWOverActual
import N9FWPowerActual
import N9FWKernelTransport
import Q484.Refs25.TorsionBase
import Q484.Refs25.TorsionProduct

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped CategoryTheory.MonObj Classical
namespace Q484.Local
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 8192

variable {K L : Type} [Field K] [NumberField K] [Field L] [CharZero L] [IsAlgClosed L]
    (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (k : ℕ)

theorem n9_fw_product_transport (W : Set (fwBase A s k)) (a : ℕ)
    (hw : IsClosed W) (hi : IsIrreducible W) (hd : topologicalKrullDim W = a)
    (fw :
      letI : GrpObj (fwRepresentedBase A s k) := fwRepresentedGroup A s k
      letI : IsCommMonObj (fwRepresentedBase A s k) := fwRepresentedComm A s k
      let B := fwRepresentedBase A s k
      let I := vanishingIdeal (X := fwBase A s k) ⟨W,hw⟩
      let Z := Over.mk (I.subschemeι ≫ B.hom)
      let j : Z ⟶ B := Over.homMk I.subschemeι rfl
      Mono j → IsClosedImmersion j.left → AlgebraicGeometry.IsReduced Z.left →
      IrreducibleSpace Z.left → topologicalKrullDim Z.left = a → Set.range j.left = W →
      ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∀ b : fieldSource L ⟶ B,
        ∃ T : Finset (fieldSource L ⟶ B),
          (∀ x, x ∈ T ↔ (∃ z : fieldSource L ⟶ Z, z ≫ j = x) ∧
            ∃ v : fieldSource L ⟶ B, v^N = 1 ∧ x = b * v) ∧ T.card ≤ C * N^(2*a)) :
    ∃ C : ℕ, (k = 0 → C = 1) ∧ ∀ N : ℕ, 0 < N →
      ∀ b : Over.mk s ⟶ incidencePower (Fin k) A.variety,
        ∃ T : Finset (Over.mk s ⟶ incidencePower (Fin k) A.variety),
          (∀ x, x ∈ T ↔ fwProductPow A s k N x = fwProductPow A s k N b ∧
            fwEval A s k (fwProductEquiv A s k x) ∈ W) ∧ T.card ≤ C * N^(2*a) := by
  letI : GrpObj (fwRepresentedBase A s k) := fwRepresentedGroup A s k
  letI : IsCommMonObj (fwRepresentedBase A s k) := fwRepresentedComm A s k
  let B := fwRepresentedBase A s k
  let I := vanishingIdeal (X := fwBase A s k) ⟨W,hw⟩
  let Z := Over.mk (I.subschemeι ≫ B.hom)
  let j : Z ⟶ B := Over.homMk I.subschemeι rfl
  obtain ⟨mono,closed,red,irr,dim,rangeJ,support⟩ := n9_fw_over_actual A s k W a hw hi hd
  haveI : Mono j := mono
  obtain ⟨C,hzero,count⟩ := fwKernelTransport A s k a W Z j support
    (fwPowerActual A s k).2.2.2.2 (fw mono closed red irr dim rangeJ)
  refine ⟨C,hzero,?_⟩
  intro N hN b
  let e := fwProductEquiv A s k
  obtain ⟨T,hT,card⟩ := count N hN (e b)
  refine ⟨T.map e.symm.toEmbedding,?_,by simpa only [Finset.card_map] using card⟩
  intro x
  have mem : x ∈ T.map e.symm.toEmbedding ↔ e x ∈ T := by
    rw [Finset.mem_map]
    constructor
    · rintro ⟨u,hu,rfl⟩
      simpa using hu
    · exact fun h => ⟨e x,h,e.symm_apply_apply x⟩
  have powers := fwProductPow_iff A s k N (e x) (e b)
  change fwProductPow A s k N (e.symm (e x)) = fwProductPow A s k N (e.symm (e b)) ↔ _ at powers
  rw [e.symm_apply_apply,e.symm_apply_apply] at powers
  rw [mem,hT,← powers]

#print axioms n9_fw_product_transport
end Q484.Local
