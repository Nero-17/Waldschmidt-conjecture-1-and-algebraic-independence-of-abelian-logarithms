import Q484.JointCrystal.CMReferenceHodge
import Q484.Crystal.DefectConjugate
import Q484.Crystal.DefectCardinal

namespace Q484.JointCrystal
open Q484.Crystal
variable (k : Type) {K ι α : Type} [Field k] [Field K] [Algebra k K]
local notation "M₂" => Matrix (Fin 2) (Fin 2) K

theorem cmReferencePair (M : α → ι → M₂) (h : periodBounds k (endoEntries M))
    (x y : α) (hxy : x ≠ y) :
    5 ≤ Algebra.trdeg k ↥(cmOperatorField k (M x) ⊔ cmOperatorField k (M y)) := by
  classical
  have h₂ := (periodRank_bounds k _ h {x,y}).2
  rw [Finset.card_pair hxy] at h₂
  have h₅ : 5 ≤ periodRank k (endoEntries M) {x,y} := by omega
  have hl : 5 ≤ Algebra.trdeg k (periodField k (endoEntries M) {x,y}) := by
    rw [← periodRank_cast k _ h]
    exact_mod_cast h₅
  have hu : (⋃ i ∈ ({x,y} : Finset α), endoEntries M i) = endoEntries M x ∪ endoEntries M y := by simp
  rw [periodField, hu,
    IntermediateField.adjoin_union] at hl
  exact hl

theorem cmReferenceDefectOfBounds (M : α → ι → M₂) (h : periodBounds k (endoEntries M))
    {x y : α} (hx : Algebra.trdeg k (cmOperatorField k (M x)) < 3)
    (hy : Algebra.trdeg k (cmOperatorField k (M y)) < 3) : x = y :=
  cmReferenceDefect (fun i => cmOperatorField k (M i)) (cmReferencePair k M h) hx hy

theorem cmHodgeExceptionOfBounds {α : Type} (B : α → M₂) (hd : ∀ r, (B r).det ≠ 0)
    (A X : α → ι → M₂)
    (ha : ∀ r d i j, A r d i j ∈ Set.range (algebraMap k K))
    (he : ∀ r d, B r * X r d = A r d * B r)
    (h : periodBounds k (endoEntries X))
    {x y : α} (hx : cmHodgeLine k (B x)) (hy : cmHodgeLine k (B y)) : x = y := by
  exact cmHodgeException k B hd A X ha he (cmReferencePair k X h) hx hy

#print axioms cmReferencePair
#print axioms cmReferenceDefectOfBounds
#print axioms cmHodgeExceptionOfBounds
end Q484.JointCrystal

