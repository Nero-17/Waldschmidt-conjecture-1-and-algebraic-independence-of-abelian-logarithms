import JActual36Coordinates
namespace Q484.Main
open CategoryTheory Q484.Geometry
open scoped CategoryTheory.MonObj Classical
theorem actual36_center_difference
    {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L]
    {A B : AbelianVariety K} (E : VectorExtension B) (G : VectorExtension A)
    (j : E.total ⟶ G.total) [IsMonHom j] (R : G.points)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (Q Q' : E.points) {n : ℕ} (log : G.points →+ (Fin n → L))
    (c c' : Fin n → K)
    (he : log (a • R - E.pointMap G j Q) = algebraMap K L ∘ c)
    (he' : log (b • R - E.pointMap G j Q') = algebraMap K L ∘ c') :
    let W := Submodule.span L (Set.range (fun q => log (E.pointMap G j q)))
    (fun i => algebraMap K L ((a : K)⁻¹ * c i - (b : K)⁻¹ * c' i)) ∈ W := by
  intro W
  have e : (fun i => algebraMap K L ((a : K)⁻¹ * c i - (b : K)⁻¹ * c' i)) =
      (b : L)⁻¹ • log (E.pointMap G j Q') - (a : L)⁻¹ • log (E.pointMap G j Q) := by
    funext i
    have h₁ := actual36_affine_coordinates E G j R a ha Q log c he i
    have h₂ := actual36_affine_coordinates E G j R b hb Q' log c' he' i
    simp only [map_sub, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination h₂ - h₁
  rw [e]
  exact W.sub_mem (W.smul_mem _ (Submodule.subset_span ⟨Q',rfl⟩))
    (W.smul_mem _ (Submodule.subset_span ⟨Q,rfl⟩))
end Q484.Main
