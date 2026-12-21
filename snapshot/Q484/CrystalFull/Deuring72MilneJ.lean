import Q484.Crystal.WeierstrassJ
import Q484.CrystalFull.Deuring72Complex

namespace Q484.CrystalFull
open Q484.Crystal WeierstrassCurve

/-- Invariance under the complex change of coordinates transports the
algebraic invariant of the descended model to the original curve. -/
theorem deuring72_milne_j (E : WeierstrassCurve ℂ) [E.IsElliptic]
    (W : WeierstrassCurve (algebraicClosure ℚ ℂ)) [W.IsElliptic]
    (v : VariableChange ℂ)
    (h : v • W.map (algebraMap (algebraicClosure ℚ ℂ) ℂ) = E) :
    IsAlgebraic ℚ E.j := by
  rw [← j_eq_of_change _ _ v h, map_j]
  exact mem_algebraicClosure_iff.mp W.j.property

theorem deuring72_milne_cm [DecidableEq ℂ]
    (descend : ∀ (E : WeierstrassCurve ℂ) [E.IsElliptic] (a : AddMonoid.End E.toAffine.Point),
      TraceRationalMap a → (∀ m : ℤ, a ≠ (m : AddMonoid.End E.toAffine.Point)) →
        ∃ W : WeierstrassCurve (algebraicClosure ℚ ℂ), W.IsElliptic ∧
          ∃ v : VariableChange ℂ, v • W.map (algebraMap (algebraicClosure ℚ ℂ) ℂ) = E)
    (E : WeierstrassCurve ℂ) [E.IsElliptic] (a : AddMonoid.End E.toAffine.Point)
    (rat : TraceRationalMap a) (ns : ∀ m : ℤ, a ≠ (m : AddMonoid.End E.toAffine.Point)) :
    IsAlgebraic ℚ E.j := by
  obtain ⟨W, hW, v, hv⟩ := descend E a rat ns
  exact deuring72_milne_j E W v hv

#print axioms deuring72_milne_j
#print axioms deuring72_milne_cm

end Q484.CrystalFull
