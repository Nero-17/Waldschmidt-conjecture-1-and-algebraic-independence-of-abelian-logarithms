import Q484.Crystal.ExceptionNeroCupN7Cover

namespace Q484.Crystal.NeroFirstCopy
open WeierstrassCurve

theorem cupY23_identity {B : Type*} [CommRing B]
    (x y X Y u r s t b d B₁ B₃ : B)
    (hx : X = u^2*x+r) (hy : Y = u^3*y+s*u^2*x+t)
    (hs : 2*s+B₁ = u*b) (ht : 2*t+B₁*r+B₃ = u^3*d) :
    2*Y+B₁*X+B₃ = u^3*(2*y+b*x+d) := by
  rw [hx, hy]
  linear_combination u^2*x*hs + ht

universe u
variable {R : Type u} [CommRing R] (W M : WeierstrassCurve.Affine R)
    [W.IsElliptic] [M.IsElliptic]
local notation "U" => WeierstrassCurve.Affine.CoordinateRing W
local notation "V" => pdInfinityRing W
local notation "T" => pdAffineIntersection W
local notation "S" => pdAffineIntersection M

theorem cupY23_transition {L N A : Type*} (J : Ideal R)
    (Q : PrimitiveCover R M.CoordinateRing (pdInfinityRing M) S U V T L N A)
    (i : L) (v : Rˣ) (h₂ : IsUnit (2 : R))
    (w₁ : W.a₁ ∈ J) (w₃ : W.a₃ ∈ J) (m₁ : M.a₁ ∈ J) (m₃ : M.a₃ ∈ J)
    (x X r s t : T)
    (hx : X = (algebraMap R T (v : R))^2*x+r)
    (hy : Q.both.f (Q.l i) (pdLocY M S) =
      (algebraMap R T (v : R))^3*pdLocY W T+s*(algebraMap R T (v : R))^2*x+t)
    (hs : 2*s+algebraMap R T M.a₁ = algebraMap R T (v : R)*algebraMap R T W.a₁)
    (ht : 2*t+algebraMap R T M.a₁*r+algebraMap R T M.a₃ =
      (algebraMap R T (v : R))^3*algebraMap R T W.a₃) :
    Q.both.f (Q.l i) (pdLocY M S) * algebraMap V T ((1 : Vˣ) : V) -
      pdLocY W T * algebraMap U T ((Units.map (algebraMap R U).toMonoidHom (v^3) : Uˣ) : U)
      ∈ J.map (algebraMap R T) := by
  let I := J.map (algebraMap R T)
  let q := Ideal.Quotient.mk I
  have z (a : R) (h : a ∈ J) : q (algebraMap R T a) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ h)
  have e := congrArg q (cupY23_identity x (pdLocY W T) X _ (algebraMap R T (v : R))
    r s t (algebraMap R T W.a₁) (algebraMap R T W.a₃)
    (algebraMap R T M.a₁) (algebraMap R T M.a₃) hx hy hs ht)
  simp only [map_add, map_mul, map_pow, z _ w₁, z _ w₃, z _ m₁, z _ m₃,
    zero_mul, add_zero] at e
  have two : IsUnit (q (2 : T)) := by
    have hm : algebraMap R T (2 : R) = 2 := by
      rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]
    have hu := (h₂.map (algebraMap R T)).map q
    rw [hm] at hu
    exact hu
  change _ * algebraMap V T 1 - _ * algebraMap U T (algebraMap R U ((v : R)^3)) ∈ I
  rw [map_one, mul_one, ← IsScalarTower.algebraMap_apply R U T, map_pow]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q (_ - _) = 0
  rw [map_sub, map_mul, map_pow, sub_eq_zero]
  apply two.mul_left_cancel
  exact e.trans (by ring)

#print axioms cupY23_identity
#print axioms cupY23_transition
end Q484.Crystal.NeroFirstCopy
