import Q484.Main.AffineRanks
namespace Q484.Main
open CategoryTheory Q484.Geometry
open scoped CategoryTheory.MonObj Classical

theorem actual35_cross_lift {K : Type} [Field K] {A B : AbelianVariety K}
    (E : VectorExtension B) (G : VectorExtension A)
    (j : E.total ⟶ G.total) [IsMonHom j] (R : G.points)
    (a b : ℕ) (Q Q' : E.points)
    (hz : G.project (fieldSource K) (a • R - E.pointMap G j Q) = 0)
    (hz' : G.project (fieldSource K) (b • R - E.pointMap G j Q') = 0) :
    G.project (fieldSource K) (b • E.pointMap G j Q - a • E.pointMap G j Q') = 0 := by
  rw [map_sub, map_nsmul, sub_eq_zero] at hz hz'
  rw [map_sub, map_nsmul, map_nsmul, ← hz, ← hz',
    smul_smul, smul_smul, Nat.mul_comm b a, sub_self]
end Q484.Main
