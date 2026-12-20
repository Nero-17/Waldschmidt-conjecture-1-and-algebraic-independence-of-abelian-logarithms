import Q484.HeightFull.MarkedCurveConstants
import Q484.AddChange.LetterSum

namespace Q484.HeightFull
open Q484.Local Q484.Height Q484.Height.MarkedProjection
variable {I F : Type} {K : I → Type} [Field F]
    (a : Values (F:=F) K) (xp xm : ∀ i, K i → F)

def markedXs : I ⊕ (Σ i, K i) ⊕ (Σ i, K i) → F :=
  Sum.elim a.W (Sum.elim (fun ij => xp ij.1 ij.2) (fun ij => xm ij.1 ij.2))

theorem markedXsEnvelope [NumberField F] {D : ℝ}
    (h : jointEnvelope (markedAbscissas a xp xm) D) :
    jointEnvelope (fun z => ∃ j, markedXs a xp xm j = z) D := by
  refine h.mono ?_ le_rfl
  rintro z ⟨i | ij | ij, hz⟩
  · exact .inl ⟨i,hz⟩
  · exact .inr ⟨ij.1,ij.2,.inl hz⟩
  · exact .inr ⟨ij.1,ij.2,.inr hz⟩

theorem markedXsSum [Fintype I] [∀ i, Fintype (K i)]
    {R : Type*} [AddCommMonoid R] (f : F → R) :
    (∑ j, f (markedXs a xp xm j)) =
      (∑ i, f (a.W i)) + ∑ i, ∑ k, (f (xm i k) + f (xp i k)) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma, markedXs, Sum.elim_inl,
    Sum.elim_inr, Finset.sum_add_distrib]
  rw [add_comm (∑ i, ∑ k, f (xp i k))]

end Q484.HeightFull
