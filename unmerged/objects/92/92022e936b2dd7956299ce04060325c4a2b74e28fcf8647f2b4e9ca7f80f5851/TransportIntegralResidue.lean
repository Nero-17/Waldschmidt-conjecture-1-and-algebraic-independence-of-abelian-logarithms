import Q484.CrystalFull.LocalAlgebraic
import Q484.Crystal.TraceResidueClosed

namespace Q484.Crystal
open IsLocalRing Q484.CrystalFull

theorem transport_integral_residue {F : Type*} [Field F] [CharZero F] [IsAlgClosed F]
    [Algebra.IsAlgebraic ℚ F] (O : ValuationSubring F) (p : ℕ) [Fact p.Prime]
    [CharP (ResidueField O) p] [Algebra (ZMod p) (ResidueField O)] :
    Algebra.IsAlgebraic (ZMod p) (ResidueField O) ∧ Infinite (ResidueField O) := by
  letI := trace_residue_closed O
  exact ⟨residue_algebraic_over_field O (ZMod p), inferInstance⟩

#print axioms transport_integral_residue
end Q484.Crystal
