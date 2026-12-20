import Q484.CrystalFull.LocalEmbedding

namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull IsLocalRing

theorem entry75ResidueExtend {K K' k : Type*}
    [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    [Field K'] [CharZero K'] [IsAlgClosed K'] [Algebra.IsAlgebraic ℚ K'] [Field k]
    (B : ValuationSubring K) (B' : ValuationSubring K')
    (u : k →+* ResidueField B) (v : k →+* ResidueField B') :
    ∃ σ : ResidueField B ≃+* ResidueField B', σ.toRingHom.comp u = v := by
  letI := u.toAlgebra
  letI := v.toAlgebra
  letI := trace_residue_closed B
  letI := trace_residue_closed B'
  letI := residue_algebraic_over_field B k
  letI := residue_algebraic_over_field B' k
  letI : IsAlgClosure k (ResidueField B) := ⟨inferInstance,inferInstance⟩
  letI : IsAlgClosure k (ResidueField B') := ⟨inferInstance,inferInstance⟩
  let e := IsAlgClosure.equiv k (ResidueField B) (ResidueField B')
  exact ⟨e.toRingEquiv, RingHom.ext fun x => e.commutes x⟩

#print axioms entry75ResidueExtend
end Q484.JointCrystal
