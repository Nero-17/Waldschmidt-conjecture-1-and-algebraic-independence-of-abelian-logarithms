import Q484.CrystalFull.TransportAvoidKernelGlue
import Q484.CrystalFull.TransportAvoidKernelSource
namespace Q484.Crystal
universe u
variable {B L R K J H : Type u} [CommRing B] [CommRing L] [CommRing R] [Field K] [CommRing J] [CommRing H]
set_option maxHeartbeats 3200000
theorem transport_vertical_extend (D : WeierstrassCurve.Affine B)
    [Algebra D.CoordinateRing J] [Algebra (pdInfinityRing D) J] [Algebra R J]
    [Algebra (pdAffineIntersection D) J] [Algebra (pdInfinityRing D) R]
    [IsScalarTower D.CoordinateRing (pdAffineIntersection D) J]
    [IsScalarTower (pdInfinityRing D) (pdAffineIntersection D) J] [IsScalarTower (pdInfinityRing D) R J]
    [Algebra R H] [Algebra D.CoordinateRing H] [Algebra L H] [Algebra J H] [Algebra D.CoordinateRing L]
    [IsScalarTower R J H] [IsScalarTower D.CoordinateRing J H] [IsScalarTower D.CoordinateRing L H]
    (c : D.CoordinateRing) (b : pdInfinityRing D)
    [IsLocalization.Away (algebraMap D.CoordinateRing L c) H] [IsLocalization.Away b R]
    (F : L →+* K) (G : R →+* K) (nc : F (algebraMap D.CoordinateRing L c) ≠ 0)
    (const : ∀ x, F (algebraMap D.CoordinateRing L (algebraMap B D.CoordinateRing x)) =
      G (algebraMap (pdInfinityRing D) R (algebraMap B (pdInfinityRing D) x)))
    (t : G (algebraMap (pdInfinityRing D) R (traceFrobT D)) =
      F (pdLocX D L) * G (algebraMap (pdInfinityRing D) R (traceFrobZ D)))
    (z : F (pdLocY D L) * G (algebraMap (pdInfinityRing D) R (traceFrobZ D)) = 1)
    [Algebra B J] [IsScalarTower B D.CoordinateRing J] [IsScalarTower B (pdInfinityRing D) J] :
    ∃ j : H →+* K, (∀ x, j (algebraMap L H x) = F x) ∧ ∀ x, j (algebraMap R H x) = G x := by
  have hu := isUnit_iff_ne_zero.mpr nc
  let j : H →+* K := IsLocalization.Away.lift (algebraMap D.CoordinateRing L c) hu
  have jl (x) : j (algebraMap L H x) = F x := IsLocalization.Away.lift_eq _ hu x
  let a := (j.comp (algebraMap J H)).comp (algebraMap (pdAffineIntersection D) J)
  have al (x) : a (algebraMap D.CoordinateRing (pdAffineIntersection D) x) = F (algebraMap D.CoordinateRing L x) := by
    rw [← jl]
    simp only [a,RingHom.comp_apply,← IsScalarTower.algebraMap_apply D.CoordinateRing (pdAffineIntersection D) J,
      ← IsScalarTower.algebraMap_apply D.CoordinateRing J H,← IsScalarTower.algebraMap_apply D.CoordinateRing L H]
  have ar (x) : a (algebraMap (pdInfinityRing D) (pdAffineIntersection D) x) =
      j (algebraMap R H (algebraMap (pdInfinityRing D) R x)) := by
    simp only [a,RingHom.comp_apply,← IsScalarTower.algebraMap_apply (pdInfinityRing D) (pdAffineIntersection D) J,
      IsScalarTower.algebraMap_apply R J H,← IsScalarTower.algebraMap_apply (pdInfinityRing D) R J]
  have az : algebraMap D.CoordinateRing (pdAffineIntersection D) (traceFrobY D) *
      algebraMap (pdInfinityRing D) (pdAffineIntersection D) (traceFrobZ D) = 1 :=
    (pdOverlapIso_coordinates D).2.2.2
  have at' : algebraMap (pdInfinityRing D) (pdAffineIntersection D) (traceFrobT D) =
      algebraMap D.CoordinateRing (pdAffineIntersection D) (traceFrobX D) *
      algebraMap (pdInfinityRing D) (pdAffineIntersection D) (traceFrobZ D) :=
    (pdOverlapIso_coordinates D).2.2.1
  have ez := congrArg a az
  have et := congrArg a at'
  rw [map_mul,al,ar,map_one] at ez
  rw [map_mul,al,ar,ar] at et
  have eq := (eq_inv_of_mul_eq_one_right ez).trans (eq_inv_of_mul_eq_one_right z).symm
  refine ⟨j,jl,?_⟩
  have h := transport_vertical_source b _ (transport_plane_infinity D) G (RingHom.id R) j (algebraMap R H)
  have e : ∀ x, G x = j (algebraMap R H x) := by
    apply h
    · intro x
      rw [RingHom.id_apply,← const,← al,← ar,← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]
    · intro i
      rw [RingHom.id_apply]
      fin_cases i
      · exact t.trans ((congrArg (F (pdLocX D L) * ·) eq.symm).trans et.symm)
      · exact eq.symm
  exact fun x => (e x).symm
#print axioms transport_vertical_extend
end Q484.Crystal
