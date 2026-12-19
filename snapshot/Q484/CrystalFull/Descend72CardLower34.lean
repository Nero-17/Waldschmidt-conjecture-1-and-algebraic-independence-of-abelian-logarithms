import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.NumberTheory.Padics.Complex

namespace Q484.CrystalFull

theorem descend72CardLower34 (p : ℕ) [Fact p.Prime] :
    Cardinal.continuum ≤ Cardinal.mk (PadicComplex p) :=
  continuum_le_cardinal_of_nontriviallyNormedField (PadicComplex p)

#print axioms descend72CardLower34
end Q484.CrystalFull
