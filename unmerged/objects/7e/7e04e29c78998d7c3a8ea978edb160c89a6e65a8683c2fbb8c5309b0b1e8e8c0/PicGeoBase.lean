import Q484.HeightFull.PicGeoIso
namespace Q484.HeightFull
open TensorProduct
variable {R : Type} [CommRing R]
noncomputable def picGeoGenerator (f : R) (reg : ∀ x y : R, x * f = y * f → x = y) :
    R ≃ₗ[R] (Ideal.span ({f} : Set R)) := by
  let g : R →ₗ[R] (Ideal.span ({f} : Set R)) :=
    { toFun := fun x => ⟨x*f,Ideal.mem_span_singleton.mpr (dvd_mul_left _ _)⟩
      map_add' := by intro x y; ext; exact add_mul x y f
      map_smul' := by intro x y; ext; exact mul_assoc x y f }
  apply LinearEquiv.ofBijective g
  constructor
  · exact fun x y h => reg x y (congrArg Subtype.val h)
  · intro z
    obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp z.property
    exact ⟨r,Subtype.ext ((mul_comm r f).trans hr.symm)⟩

noncomputable def picGeoBase (S : Type) [CommRing S] [Algebra R S]
    (f : R) (reg : ∀ x y : R, x * f = y * f → x = y) :
    S ⊗[R] (Ideal.span ({f} : Set R)) ≃ₗ[S] S :=
  (LinearEquiv.baseChange R S _ _ (picGeoGenerator f reg).symm).trans (Algebra.TensorProduct.rid R S S).toLinearEquiv

#print axioms picGeoBase
end Q484.HeightFull



