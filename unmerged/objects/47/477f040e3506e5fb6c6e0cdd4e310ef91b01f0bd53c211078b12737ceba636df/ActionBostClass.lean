import Q484.Geometry.BostRigidity

namespace Q484.HeightFull
open Q484.Geometry Q484.Geometry.VectorExtension
variable {K : Type} [Field K] [CharZero K] {A : AbelianVariety K}

/-- Fonseca–Matthes §2.1 (4) over a field, in kernel coordinates.
An extension represents the pushout class precisely when there is a
map over the identity inducing the prescribed linear map on kernels. -/
def ActionBostClass (B : AbelianVariety K) : Prop :=
  ∃ U : VectorExtension B, U.degree = 1 ∧
    ∀ F : VectorExtension B, ∃! u : U.kernelCoordinates →ₗ[K] F.kernelCoordinates,
      ∃ f : arrows U F, arrowKernel f = u

theorem actionBostClass (h : ActionBostClass A) :
    ∃ U : VectorExtension A, U.universal ∧ U.degree = 1 := by
  obtain ⟨U,hd,hpush⟩ := h
  exact ⟨U,universal_of_unique_pushout U hpush,hd⟩

#print axioms actionBostClass
end Q484.HeightFull
