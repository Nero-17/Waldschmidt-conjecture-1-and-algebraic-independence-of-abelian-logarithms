import Q484.HeightFull.MarkedCurveConstants
import Q484.AddChange.Union
import Q484.AddChange.LetterSum

namespace Q484.HeightFull
open Q484.Local Q484.AddChange Q484.Height Q484.Height.MarkedProjection

theorem markedAbscissasEnvelope {I F : Type} {K : I → Type} [Fintype I]
    [∀ i, Fintype (K i)] [Field F] [NumberField F]
    (a : Values (F:=F) K) (xp xm : ∀ i, K i → F) {D : ℝ}
    (hw : ∀ i, jointEnvelope (fun z => a.W i = z) D)
    (hp : ∀ i j, jointEnvelope (fun z => xp i j = z) D)
    (hm : ∀ i j, jointEnvelope (fun z => xm i j = z) D) :
    jointEnvelope (markedAbscissas a xp xm)
      (((Fintype.card I : ℝ) + 2 * Fintype.card (Σ i, K i)) * D) := by
  classical
  let x : I ⊕ (Σ i, K i) ⊕ (Σ i, K i) → F :=
    Sum.elim a.W (Sum.elim (fun ij => xp ij.1 ij.2) (fun ij => xm ij.1 ij.2))
  have h : ∀ k, jointEnvelope (fun z => x k = z) D := by
    rintro (i | ij | ij)
    · exact hw i
    · exact hp ij.1 ij.2
    · exact hm ij.1 ij.2
  refine (jointEnvelope_union (family := fun k z => x k = z) h Finset.univ).mono ?_ ?_
  · rintro z (⟨i,hi⟩ | ⟨i,j,hij | hij⟩)
    · exact ⟨.inl i, Finset.mem_univ _, hi⟩
    · exact ⟨.inr (.inl ⟨i,j⟩), Finset.mem_univ _, hij⟩
    · exact ⟨.inr (.inr ⟨i,j⟩), Finset.mem_univ _, hij⟩
  · simp only [Finset.card_univ, Fintype.card_sum, Nat.cast_add, two_mul, le_refl]

end Q484.HeightFull
