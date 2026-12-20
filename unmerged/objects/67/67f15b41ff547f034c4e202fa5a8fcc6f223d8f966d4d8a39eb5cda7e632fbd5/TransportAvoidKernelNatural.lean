import Q484.CrystalFull.TransportAvoidKernelSource
namespace Q484.Crystal
open MvPolynomial
universe u
variable {B k A C X L K J : Type u} [CommRing B] [CommRing k] [CommRing A] [CommRing C]
  [CommRing L] [CommRing X] [CommRing K] [CommRing J]
  [Algebra B A] [Algebra k C] [Algebra A L] [Algebra C X]
  [Algebra k J] [Algebra C J] [IsScalarTower k C J] [Algebra k X] [Algebra k K]
set_option maxHeartbeats 1800000
theorem transport_vertical_natural (ρ : B →+* k) (s : Fin 2 → A) (s' : Fin 2 → C)
    (g : L →+* X) (F : X →ₐ[k] K) (f : J →ₐ[k] K)
    (ef : ∀ x, F (algebraMap C X x) = f (algebraMap C J x))
    (hg : ∀ p : MvPolynomial (Fin 2) B,
      g (algebraMap A L (eval₂Hom (algebraMap B A) s p)) =
      algebraMap C X (eval₂Hom (algebraMap k C) s' (MvPolynomial.map ρ p))) :
    (∀ x, F (g (algebraMap A L (algebraMap B A x))) = algebraMap k K (ρ x)) ∧
    ∀ i, F (g (algebraMap A L (s i))) = f (algebraMap C J (s' i)) := by
  constructor
  · intro x
    have h := hg (MvPolynomial.C x)
    rw [eval₂Hom_C,map_C,eval₂Hom_C] at h
    rw [h,ef,← IsScalarTower.algebraMap_apply,f.commutes]
  · intro i
    have h := hg (MvPolynomial.X i)
    rw [eval₂Hom_X',map_X,eval₂Hom_X'] at h
    rw [h,ef]
#print axioms transport_vertical_natural
end Q484.Crystal
