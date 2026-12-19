import Q484.SignedFull.KatoTateActual28
namespace Q484.Signed
open Q484.Height

theorem katoTateCompact28 (p : ℕ) (E : Type*) [AddCommGroup E]
    [TopologicalSpace E] [T2Space E] [IsTopologicalAddGroup E]
    [∀ n : ℕ, Finite (killedBy (p ^ n) E)] :
    CompactSpace (katoTateActual28 p E) := by
  letI : ∀ n : ℕ, CompactSpace (killedBy (p ^ n) E) :=
    fun n => ⟨Set.finite_univ.isCompact⟩
  have closed : IsClosed (katoTateActual28 p E : Set (∀ n : ℕ, killedBy (p ^ n) E)) := by
    change IsClosed {t : ∀ n : ℕ, killedBy (p ^ n) E |
      ∀ n, p • (t (n+1)).val = (t n).val}
    rw [Set.setOf_forall]
    apply isClosed_iInter
    intro n
    exact isClosed_eq ((continuous_subtype_val.comp (continuous_apply (n+1))).const_smul p)
      (continuous_subtype_val.comp (continuous_apply n))
  exact isCompact_iff_compactSpace.mp closed.isCompact

#print axioms katoTateCompact28
end Q484.Signed
