import Q484.HeightFull.PicIdealBost

namespace Q484.HeightFull
open Q484.Geometry Q484.Geometry.VectorExtension

/-- One nonzero class on the chosen extension suffices. Only arrows out of
that extension enter the comparison with the other classes. -/
theorem actualBostTransferClass {K : Type} [Field K] [CharZero K] {A : AbelianVariety K}
    (E : VectorExtension A) (hd : E.degree = 1)
    (v : E.kernelCoordinates) (hv : v ≠ 0)
    (compare : ∀ F : VectorExtension A, ∃ w : F.kernelCoordinates,
      ∀ u : E.kernelCoordinates →ₗ[K] F.kernelCoordinates,
        (∃ f : arrows E F, arrowKernel f = u) ↔ u v = w) : E.universal := by
  apply universal_of_unique_pushout
  intro F
  obtain ⟨w,hw⟩ := compare F
  obtain ⟨i,hi⟩ : ∃ i : Fin E.degree, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  let u : E.kernelCoordinates →ₗ[K] F.kernelCoordinates :=
    (LinearMap.proj i).smulRight ((v i)⁻¹ • w)
  have hu (x : E.kernelCoordinates) : u x = (x i / v i) • w := by
    change x i • ((v i)⁻¹ • w) = _
    rw [smul_smul, div_eq_mul_inv]
  refine ⟨u,(hw u).mpr (by rw [hu, div_self hi, one_smul]), ?_⟩
  intro g hg
  apply LinearMap.ext
  intro x
  have hx : (x i / v i) • v = x := by
    funext j
    have eq : j = i := Fin.ext (by omega)
    subst j
    exact div_mul_cancel₀ (x i) hi
  rw [hu, ← (hw g).mp hg, ← map_smul, hx]

#print axioms actualBostTransferClass
end Q484.HeightFull
