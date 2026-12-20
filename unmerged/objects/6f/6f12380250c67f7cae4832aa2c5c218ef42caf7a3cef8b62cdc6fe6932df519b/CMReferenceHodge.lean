import Q484.JointCrystal.CMReferenceBetti
import Q484.JointCrystal.CMReferenceThree
import Q484.JointCrystal.CMReferenceUpper
import Q484.JointCrystal.CMReferenceUnion
import Q484.JointCrystal.CMReferenceDefect

namespace Q484.JointCrystal
variable (k : Type) {K ι : Type} [Field k] [Field K] [Algebra k K]
local notation "M₂" => Matrix (Fin 2) (Fin 2) K

noncomputable def cmOperatorField (X : ι → M₂) : IntermediateField k K :=
  IntermediateField.adjoin k (Set.range fun p : ι × Fin 2 × Fin 2 => X p.1 p.2.1 p.2.2)

def cmHodgeLine (B : M₂) : Prop :=
  ∃ (c : K) (a : Fin 2 → k), c ≠ 0 ∧ ∀ i, B i 0 = c * algebraMap k K (a i)

theorem cmOperatorUpper (B : M₂) (hd : B.det ≠ 0) (A X : ι → M₂)
    (ha : ∀ d i j, A d i j ∈ Set.range (algebraMap k K))
    (he : ∀ d, B * X d = A d * B) :
    Algebra.trdeg k (cmOperatorField k X) ≤ 3 ∧
    (cmHodgeLine k B → Algebra.trdeg k (cmOperatorField k X) ≤ 2) := by
  constructor
  · obtain ⟨u,v,w,h⟩ := cmReferenceThree k B hd A X ha he
    apply cmReferenceUpperThree _ u v w
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨d,i,j⟩,rfl⟩
    exact h d i j
  · rintro ⟨c,a,hc,col⟩
    obtain ⟨u,v,h⟩ := cmReferenceBetti k B hd c hc (fun i => algebraMap k K (a i))
      (fun i => IntermediateField.algebraMap_mem _ _) col A X
      (fun d i j => by obtain ⟨x,hx⟩ := ha d i j; rw [← hx]; exact IntermediateField.algebraMap_mem _ _) he
    apply cmReferenceUpperTwo _ u v
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨d,i,j⟩,rfl⟩
    exact h d i j

theorem cmFamilyUpper {s : ℕ} (B : Fin s → M₂) (hd : ∀ r, (B r).det ≠ 0)
    (A X : Fin s → ι → M₂)
    (ha : ∀ r d i j, A r d i j ∈ Set.range (algebraMap k K))
    (he : ∀ r d, B r * X r d = A r d * B r) :
    Algebra.trdeg k ↥(⨆ r, cmOperatorField k (X r)) ≤ ((3*s : ℕ) : Cardinal) :=
  cmReferenceUnion _ (fun r => (cmOperatorUpper k (B r) (hd r) (A r) (X r) (ha r) (he r)).1)

theorem cmHodgeException {α : Type} (B : α → M₂) (hd : ∀ r, (B r).det ≠ 0)
    (A X : α → ι → M₂)
    (ha : ∀ r d i j, A r d i j ∈ Set.range (algebraMap k K))
    (he : ∀ r d, B r * X r d = A r d * B r)
    (pairs : ∀ x y, x ≠ y → 5 ≤ Algebra.trdeg k ↥(cmOperatorField k (X x) ⊔ cmOperatorField k (X y)))
    {x y : α} (hx : cmHodgeLine k (B x)) (hy : cmHodgeLine k (B y)) : x = y := by
  have lt : (2 : Cardinal) < 3 := by norm_num
  exact cmReferenceDefect (fun i => cmOperatorField k (X i)) pairs
    (((cmOperatorUpper k _ (hd x) _ _ (ha x) (he x)).2 hx).trans_lt lt)
    (((cmOperatorUpper k _ (hd y) _ _ (ha y) (he y)).2 hy).trans_lt lt)

#print axioms cmHodgeException
#print axioms cmFamilyUpper
end Q484.JointCrystal
