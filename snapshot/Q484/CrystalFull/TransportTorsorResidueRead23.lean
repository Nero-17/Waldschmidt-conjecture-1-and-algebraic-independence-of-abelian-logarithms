import Q484.CrystalFull.TransportTorsorResidueBase23

namespace Q484.CrystalFull
open Q484.Crystal
open scoped TensorProduct
universe u
attribute [local instance] traceTransportOverlapAlgebra

theorem torsorResidueRead23 {R S k T : Type u} [CommRing R] [CommRing S]
    [Field k] [CommRing T] [Algebra R S] [Algebra k T]
    (I : Ideal R) [Algebra k (R ⧸ I)] [Algebra k (S ⧸ I.map (algebraMap R S))]
    (E : WeierstrassCurve.Affine k) (w : pdAffineIntersection E →ₐ[k] T)
    (a : (R ⧸ I) →ₐ[k] S ⧸ I.map (algebraMap R S))
    (b : T →ₐ[k] S ⧸ I.map (algebraMap R S)) :
    ∃ read : ((R ⧸ I) ⊗[k] T) →ₐ[k] S ⧸ I.map (algebraMap R S),
      (∀ r t, read (r ⊗ₜ[k] t) = a r * b t) ∧
      (∀ x, read ((1 : R ⧸ I) ⊗ₜ[k] w x) = b (w x)) ∧
      read ((1 : R ⧸ I) ⊗ₜ[k] w (pdInfX E (pdAffineIntersection E))) =
        read ((1 : R ⧸ I) ⊗ₜ[k] w (pdLocX E (pdAffineIntersection E))) *
        read ((1 : R ⧸ I) ⊗ₜ[k] w (pdInfZ E (pdAffineIntersection E))) ∧
      read ((1 : R ⧸ I) ⊗ₜ[k] w (pdLocY E (pdAffineIntersection E))) *
        read ((1 : R ⧸ I) ⊗ₜ[k] w (pdInfZ E (pdAffineIntersection E))) = 1 := by
  let read := Algebra.TensorProduct.lift a b (fun _ _ => Commute.all _ _)
  have h (r : R ⧸ I) (t : T) : read (r ⊗ₜ[k] t) = a r * b t := by
    simp [read]
  have one (x : pdAffineIntersection E) :
      read ((1 : R ⧸ I) ⊗ₜ[k] w x) = b (w x) := by rw [h,map_one,one_mul]
  refine ⟨read,h,one,?_,?_⟩
  · simp only [one]
    rw [(trace_transport_overlap_coordinates E).1,map_mul,map_mul]
  · simp only [one]
    rw [← map_mul,← map_mul,(trace_transport_overlap_coordinates E).2,map_one,map_one]

#print axioms torsorResidueRead23
end Q484.CrystalFull
