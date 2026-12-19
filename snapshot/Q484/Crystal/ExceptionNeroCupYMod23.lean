import Q484.Crystal.ExceptionNeroCupN7Cover
namespace Q484.Crystal.NeroFirstCopy
open WeierstrassCurve
universe u
variable {R : Type u} [CommRing R] (W M : WeierstrassCurve.Affine R)
    [W.IsElliptic] [M.IsElliptic]
local notation "U" => WeierstrassCurve.Affine.CoordinateRing W
local notation "V" => pdInfinityRing W
local notation "T" => pdAffineIntersection W
local notation "S" => pdAffineIntersection M

theorem cupYMod23_transition {L N A : Type*} (J : Ideal R)
    (Q : PrimitiveCover R M.CoordinateRing (pdInfinityRing M) S U V T L N A)
    (i : L) (v : Rˣ) (h₂ : IsUnit (2 : R))
    (w₁ : W.a₁ ∈ J) (w₃ : W.a₃ ∈ J) (m₁ : M.a₁ ∈ J) (m₃ : M.a₃ ∈ J)
    (x r s t : T)
    (hy : let q := Ideal.Quotient.mk (J.map (algebraMap R T))
          q (Q.both.f (Q.l i) (pdLocY M S)) =
            q (algebraMap R T (v : R))^3*q (pdLocY W T) +
              q s*q (algebraMap R T (v : R))^2*q (x)+q t)
    (hs : let q := Ideal.Quotient.mk (J.map (algebraMap R T))
          2*q s+q (algebraMap R T M.a₁) =
            q (algebraMap R T (v : R))*q (algebraMap R T W.a₁))
    (ht : let q := Ideal.Quotient.mk (J.map (algebraMap R T))
          2*q t+q (algebraMap R T M.a₁)*q r+q (algebraMap R T M.a₃) =
            q (algebraMap R T (v : R))^3*q (algebraMap R T W.a₃)) :
    Q.both.f (Q.l i) (pdLocY M S) * algebraMap V T ((1 : Vˣ) : V) -
      pdLocY W T * algebraMap U T ((Units.map (algebraMap R U).toMonoidHom (v^3) : Uˣ) : U)
      ∈ J.map (algebraMap R T) := by
  let I := J.map (algebraMap R T)
  let q := Ideal.Quotient.mk I
  have z (a : R) (h : a ∈ J) : q (algebraMap R T a) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ h)
  have two : IsUnit (2 : T ⧸ I) := by
    have hm : algebraMap R T (2 : R) = 2 := by
      rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]
    have hu := (h₂.map (algebraMap R T)).map q
    rw [hm] at hu
    have hq : q (2 : T) = 2 := by
      rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]
    rw [hq] at hu
    exact hu
  have es : 2*q s+q (algebraMap R T M.a₁) =
      q (algebraMap R T (v : R))*q (algebraMap R T W.a₁) := hs
  have et : 2*q t+q (algebraMap R T M.a₁)*q r+q (algebraMap R T M.a₃) =
      q (algebraMap R T (v : R))^3*q (algebraMap R T W.a₃) := ht
  rw [z _ m₁, z _ w₁, add_zero, mul_zero] at es
  rw [z _ m₁, z _ m₃, z _ w₃, zero_mul, add_zero, add_zero, mul_zero] at et
  have zs : q s = 0 := two.mul_left_cancel (es.trans (mul_zero _).symm)
  have zt : q t = 0 := two.mul_left_cancel (et.trans (mul_zero _).symm)
  have ey : q (Q.both.f (Q.l i) (pdLocY M S)) =
      q (algebraMap R T (v : R))^3*q (pdLocY W T) +
        q s*q (algebraMap R T (v : R))^2*q (x)+q t := hy
  change _ * algebraMap V T 1 - _ * algebraMap U T (algebraMap R U ((v : R)^3)) ∈ I
  rw [map_one, mul_one, ← IsScalarTower.algebraMap_apply R U T, map_pow]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q (_ - _) = 0
  rw [map_sub, map_mul, map_pow, ey, zs, zt]
  ring

#print axioms cupYMod23_transition
end Q484.Crystal.NeroFirstCopy
