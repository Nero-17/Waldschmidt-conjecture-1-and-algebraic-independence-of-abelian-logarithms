import Q484.CrystalFull.TransportTorsorResidue23

namespace Q484.CrystalFull
open Q484.Crystal
open scoped TensorProduct
universe u
attribute [local instance] traceTransportOverlapAlgebra

theorem torsorResidueBase23 {k B T : Type u} [Field k] [CommRing B] [CommRing T]
    [Algebra k B] [Algebra k T] (E : WeierstrassCurve.Affine k)
    (w : pdAffineIntersection E →ₐ[k] T) :
    ∃ F : pdAffineIntersection E →ₐ[k] B ⊗[k] T,
      F (pdLocX E (pdAffineIntersection E)) = (1 : B) ⊗ₜ[k] w (pdLocX E (pdAffineIntersection E)) ∧
      F (pdLocY E (pdAffineIntersection E)) = (1 : B) ⊗ₜ[k] w (pdLocY E (pdAffineIntersection E)) ∧
      F (pdInfX E (pdAffineIntersection E)) = (1 : B) ⊗ₜ[k] w (pdInfX E (pdAffineIntersection E)) ∧
      F (pdInfZ E (pdAffineIntersection E)) = (1 : B) ⊗ₜ[k] w (pdInfZ E (pdAffineIntersection E)) ∧
      F (pdInfX E (pdAffineIntersection E)) =
        F (pdLocX E (pdAffineIntersection E)) * F (pdInfZ E (pdAffineIntersection E)) ∧
      F (pdLocY E (pdAffineIntersection E)) * F (pdInfZ E (pdAffineIntersection E)) = 1 := by
  let F : pdAffineIntersection E →ₐ[k] B ⊗[k] T :=
    (Algebra.TensorProduct.includeRight : T →ₐ[k] B ⊗[k] T).comp w
  refine ⟨F,rfl,rfl,rfl,rfl,?_,?_⟩
  · rw [(trace_transport_overlap_coordinates E).1,map_mul]
  · rw [← map_mul,(trace_transport_overlap_coordinates E).2,map_one]

#print axioms torsorResidueBase23
end Q484.CrystalFull
