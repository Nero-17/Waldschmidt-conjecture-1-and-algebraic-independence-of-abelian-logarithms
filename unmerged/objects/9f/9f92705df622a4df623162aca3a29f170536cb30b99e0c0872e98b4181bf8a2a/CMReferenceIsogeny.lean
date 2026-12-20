import Q484.JointCrystal.CMReferenceHodge
import Q484.Crystal.DefectConjugate

namespace Q484.JointCrystal
open Q484.Crystal
variable (k : Type) {K ι κ : Type} [Field k] [Field K] [Algebra k K]
local notation "M₂" => Matrix (Fin 2) (Fin 2) K

theorem cmOperatorTransport (X : ι → M₂) (Y : κ → M₂)
    (h : ∀ d, ∃ e, ∃ A B : (Matrix (Fin 2) (Fin 2) k)ˣ,
      (algebraMap k K).mapMatrix A.val * X d = Y e * (algebraMap k K).mapMatrix B.val) :
    cmOperatorField k X ≤ cmOperatorField k Y := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨⟨d,i,j⟩, rfl⟩
  obtain ⟨e,A,B,he⟩ := h d
  exact endo_entries_mem k (fun _ : Unit => Y) () (X d) e A B he i j

theorem cmReferenceIsogeny (X : ι → M₂) (Y : κ → M₂)
    (hxy : ∀ d, ∃ e, ∃ A B : (Matrix (Fin 2) (Fin 2) k)ˣ,
      (algebraMap k K).mapMatrix A.val * X d = Y e * (algebraMap k K).mapMatrix B.val)
    (hyx : ∀ e, ∃ d, ∃ A B : (Matrix (Fin 2) (Fin 2) k)ˣ,
      (algebraMap k K).mapMatrix A.val * Y e = X d * (algebraMap k K).mapMatrix B.val) :
    cmOperatorField k X = cmOperatorField k Y :=
  le_antisymm (cmOperatorTransport k X Y hxy) (cmOperatorTransport k Y X hyx)

#print axioms cmReferenceIsogeny
end Q484.JointCrystal
