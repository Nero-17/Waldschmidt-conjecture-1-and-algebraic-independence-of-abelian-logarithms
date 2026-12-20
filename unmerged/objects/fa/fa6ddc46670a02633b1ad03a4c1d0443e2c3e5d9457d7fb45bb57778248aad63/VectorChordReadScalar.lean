import Q484.Geometry.AmbientKernel

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K} (E : VectorExtension A)
    (deg : E.degree = 1) (i : ℂ →+ E.ambientPoints ℂ) (T : E.ambientPoints ℂ → ℂ)

include deg in
theorem vectorChordReadScaled (a : ℂ) (ha : a ≠ 0)
    (scale : ∀ c, i c = E.ambientKernel ℂ (fun _ => a*c))
    (read : ∀ x : E.ambientPoints ℂ, E.project _ x = 0 → i (T x) = x)
    (d : Fin E.degree) (x : Fin E.degree → ℂ) :
    T (E.ambientKernel ℂ x) = a⁻¹ * x d := by
  have p : E.project _ (E.ambientKernel ℂ x) = 0 := by
    apply (E.exactness _ _).mpr
    exact ⟨fun j => (Scheme.ΓSpecIso (.of ℂ)).inv (x j),rfl⟩
  have h := read _ p
  rw [scale] at h
  have hd := congrFun (E.faithful (Over.mk (fieldSpecMap K ℂ)) h) d
  have eq : a * T (E.ambientKernel ℂ x) = x d :=
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of ℂ)).inv).1 hd
  rw [← eq,inv_mul_cancel_left₀ ha]

include deg in
theorem vectorChordReadScalar
    (scale : ∀ c, i c = E.ambientKernel ℂ (fun _ => c))
    (read : ∀ x : E.ambientPoints ℂ, E.project _ x = 0 → i (T x) = x)
    (d : Fin E.degree) (x : Fin E.degree → ℂ) :
    T (E.ambientKernel ℂ x) = 1 * x d := by
  simpa only [inv_one] using vectorChordReadScaled E deg i T 1 one_ne_zero
    (fun c => by simpa only [one_mul] using scale c) read d x

#print axioms vectorChordReadScaled
#print axioms vectorChordReadScalar
end Q484.HeightFull

