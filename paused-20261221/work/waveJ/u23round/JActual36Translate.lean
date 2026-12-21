import JActual36Coordinates
namespace Q484.Main
open CategoryTheory Q484.Geometry
open scoped CategoryTheory.MonObj Classical
theorem actual36_translate {K L : Type} [Field K] [Field L] [CharZero L]
    [Algebra K L] {A B : AbelianVariety K}
    (E : VectorExtension B) (G : VectorExtension A)
    (j : E.total ⟶ G.total) [IsMonHom j] (R : G.points)
    (a : ℕ) (ha : 0 < a) (Q U : E.points) {n : ℕ}
    (log : G.points →+ (Fin n → L)) (c d : Fin n → K)
    (he : log (a • R - E.pointMap G j Q) = algebraMap K L ∘ c)
    (hu : log (E.pointMap G j U) = algebraMap K L ∘ d)
    (hz : G.project (fieldSource K) (a • R - E.pointMap G j Q) = 0)
    (hk : G.project (fieldSource K) (E.pointMap G j U) = 0) :
    G.project (fieldSource K) (a • R - E.pointMap G j (Q + U)) = 0 ∧
    log (a • R - E.pointMap G j (Q + U)) = algebraMap K L ∘ (c - d) ∧
    ∀ i, log R i = algebraMap K L ((a : K)⁻¹ * (c - d) i) +
      (a : L)⁻¹ * log (E.pointMap G j (Q + U)) i := by
  have heq : a • R - E.pointMap G j (Q + U) =
      (a • R - E.pointMap G j Q) - E.pointMap G j U := by rw [map_add, sub_sub]
  have hlog : log (a • R - E.pointMap G j (Q + U)) = algebraMap K L ∘ (c - d) := by
    rw [heq, map_sub, he, hu]
    funext i
    simp only [Pi.sub_apply, Function.comp_apply, map_sub]
  refine ⟨?_,hlog,actual36_affine_coordinates E G j R a ha (Q + U) log (c - d) hlog⟩
  rw [heq, map_sub, hz, hk, sub_zero]
end Q484.Main
