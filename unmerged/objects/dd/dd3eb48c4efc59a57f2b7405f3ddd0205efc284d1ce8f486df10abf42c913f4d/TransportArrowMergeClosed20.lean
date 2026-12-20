import Q484.CrystalFull.TransportArrowMergeSide20
import Q484.CrystalFull.TransportRefine
namespace Q484.Crystal
open KaehlerDifferential
universe u
variable (R : Type u) [CommRing R] {A B C T : Type u}
  [CommRing A] [CommRing B] [CommRing C] [CommRing T]
  [Algebra R A] [Algebra R B] [Algebra R C] [Algebra R T]
  [Algebra A B] [Algebra A C] [Algebra A T] [Algebra B T] [Algebra C T]
  [IsScalarTower R A B] [IsScalarTower R A C] [IsScalarTower R A T]
  [IsScalarTower R B T] [IsScalarTower R C T]
  [IsScalarTower A B T] [IsScalarTower A C T]
  (a b : A) (hab : IsCoprime a b)
  [IsLocalization.Away a B] [IsLocalization.Away b C]
  [IsLocalization.Away (a*b) T] [IsLocalization.Away (algebraMap A C a) T]
local notation "Ωm" => KaehlerDifferential.map R R
include hab in
theorem arrowMergeClosed20 (x s : B) (y t : C) (w v : Ω[A⁄R])
    (tri : algebraMap B T x - algebraMap C T y = algebraMap B T s - algebraMap C T t)
    (hx : Ωm A B w - Ωm A B v = D R B x - D R B s)
    (hy : Ωm A C w - Ωm A C v = D R C y - D R C t) :
    ∃ z : A, algebraMap A B z = x - s ∧ algebraMap A C z = y - t ∧
      w - v = D R A z ∧
      ∀ (s' : B) (t' : C) (f z' : A),
        algebraMap A B f = s'-s → algebraMap A C f = t'-t →
        algebraMap A B z' = x-s' → algebraMap A C z' = y-t' → z' = z-f := by
  obtain ⟨z,xb,yc,indep⟩ := arrowMergeSide20 a b hab
    (IsScalarTower.toAlgHom A B T) (IsScalarTower.toAlgHom A C T) x s y t tri
  refine ⟨z,xb,yc,?_,indep⟩
  apply (kahler_local_cech R a b hab (D' := T) (Ωm A B (w-v)) (Ωm A C (w-v))
    (forms_square R A B C T (w-v))).unique
  · exact ⟨rfl,rfl⟩
  · rw [KaehlerDifferential.map_D,KaehlerDifferential.map_D,xb,yc,map_sub,map_sub,map_sub,map_sub,hx,hy]
    exact ⟨rfl,rfl⟩
#print axioms arrowMergeClosed20
end Q484.Crystal
