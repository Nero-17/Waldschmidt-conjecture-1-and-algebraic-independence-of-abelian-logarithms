import Q484.CrystalFull.TransportArrowMergeBoundaryGlue20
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
theorem torsorCompositeGlue21
    (x x' : Ω[B⁄R]) (y y' : Ω[C⁄R]) (z z' : T)
    {L : Type u} (F : L → L → T) (add : ∀ i j k, F i k = F i j + F j k)
    (l r l' r' : L) (i u s s' : B) (j v t t' : C) (w w' : Ω[A⁄R])
    (old : z = -F l r)
    (new : z' = -F l' r' - algebraMap B T u + algebraMap C T v)
    (hi : algebraMap B T i = F l l') (hj : algebraMap C T j = F r r')
    (hx : x' - x = D R B (i-u)) (hy : y' - y = D R C (j-v))
    (st : algebraMap B T s - algebraMap C T t = z)
    (wx : Ωm A B w = x - D R B s) (wy : Ωm A C w = y - D R C t)
    (st' : algebraMap B T s' - algebraMap C T t' = z')
    (ex : Ωm A B w' = x' - D R B s') (ey : Ωm A C w' = y' - D R C t') :
    ∃! f : A, algebraMap A B f = (i-u) + s - s' ∧
      algebraMap A C f = (j-v) + t - t' ∧ w' - w = D R A f := by
  refine arrowMergeBoundaryGlue20 R a b hab x x' y y' z z' (i-u) s s' (j-v) t t' w w'
    ?_ st wx wy st' ex ey
  refine Prod.ext (Prod.ext hx hy) ?_
  change z' - z = algebraMap B T (i-u) - algebraMap C T (j-v)
  rw [old,new,map_sub,map_sub,hi,hj]
  have e := (add l l' r').symm.trans (add l r r')
  linear_combination -e
#print axioms torsorCompositeGlue21
end Q484.Crystal
