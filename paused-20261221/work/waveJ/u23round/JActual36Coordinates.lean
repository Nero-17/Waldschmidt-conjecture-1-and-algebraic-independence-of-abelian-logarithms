import Q484.Main.AffineRanks
namespace Q484.Main
open CategoryTheory Q484.Geometry
open scoped CategoryTheory.MonObj Classical

theorem actual36_affine_coordinates {K L : Type} [Field K] [Field L] [CharZero L]
    [Algebra K L] {A B : AbelianVariety K}
    (E : VectorExtension B) (G : VectorExtension A)
    (j : E.total ⟶ G.total) [IsMonHom j] (R : G.points)
    (a : ℕ) (ha : 0 < a) (Q : E.points) {n : ℕ}
    (log : G.points →+ (Fin n → L)) (c : Fin n → K)
    (he : log (a • R - E.pointMap G j Q) = algebraMap K L ∘ c) (i : Fin n) :
    log R i = algebraMap K L ((a : K)⁻¹ * c i) + (a : L)⁻¹ * log (E.pointMap G j Q) i := by
  have hi := congrFun he i
  rw [map_sub, map_nsmul] at hi
  change a • (log R i) - log (E.pointMap G j Q) i = algebraMap K L (c i) at hi
  rw [nsmul_eq_mul] at hi
  have haL : (a : L) ≠ 0 := by exact_mod_cast ha.ne'
  rw [map_mul, map_inv₀, map_natCast, ← mul_add]
  rw [← sub_eq_iff_eq_add.mp hi, ← mul_assoc, inv_mul_cancel₀ haL, one_mul]
end Q484.Main
