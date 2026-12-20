import Q484.CrystalFull.TransportAvoidKernelExtend
import Q484.CrystalFull.TransportAvoidKernelSource
namespace Q484.Crystal
open MvPolynomial
universe u
variable {B L R K J H : Type u} [CommRing B] [CommRing L] [CommRing R] [Field K] [CommRing J] [CommRing H]
set_option maxHeartbeats 3200000
theorem transport_vertical_nonzero (D : WeierstrassCurve.Affine B)
    [Algebra D.CoordinateRing J] [Algebra (pdInfinityRing D) J] [Algebra R J]
    [Algebra (pdAffineIntersection D) J] [Algebra (pdInfinityRing D) R]
    [IsScalarTower D.CoordinateRing (pdAffineIntersection D) J]
    [IsScalarTower (pdInfinityRing D) (pdAffineIntersection D) J] [IsScalarTower (pdInfinityRing D) R J]
    [Algebra D.CoordinateRing L] (c : D.CoordinateRing)
    [IsLocalization.Away c J]
    [IsLocalization.Away (algebraMap (pdInfinityRing D) R (traceFrobZ D)) J]
    (F : L →+* K) (G : R →+* K) 
    (const : ∀ x, F (algebraMap D.CoordinateRing L (algebraMap B D.CoordinateRing x)) =
      G (algebraMap (pdInfinityRing D) R (algebraMap B (pdInfinityRing D) x)))
    (t : G (algebraMap (pdInfinityRing D) R (traceFrobT D)) =
      F (pdLocX D L) * G (algebraMap (pdInfinityRing D) R (traceFrobZ D)))
    (z : F (pdLocY D L) * G (algebraMap (pdInfinityRing D) R (traceFrobZ D)) = 1)
    [Algebra B J] [IsScalarTower B D.CoordinateRing J] [IsScalarTower B (pdInfinityRing D) J] :
    F (algebraMap D.CoordinateRing L c) ≠ 0 := by
  have nz : G (algebraMap (pdInfinityRing D) R (traceFrobZ D)) ≠ 0 := by
    intro h
    rw [h,mul_zero] at z
    exact zero_ne_one z
  have hu := isUnit_iff_ne_zero.mpr nz
  let j : J →+* K := IsLocalization.Away.lift (algebraMap (pdInfinityRing D) R (traceFrobZ D)) hu
  have jr (x) : j (algebraMap R J x) = G x := IsLocalization.Away.lift_eq _ hu x
  let a := j.comp (algebraMap (pdAffineIntersection D) J)
  have al (x) : a (algebraMap D.CoordinateRing (pdAffineIntersection D) x) = j (algebraMap D.CoordinateRing J x) := by
    rw [RingHom.comp_apply,← IsScalarTower.algebraMap_apply]
  have ar (x) : a (algebraMap (pdInfinityRing D) (pdAffineIntersection D) x) =
      G (algebraMap (pdInfinityRing D) R x) := by
    rw [RingHom.comp_apply,← IsScalarTower.algebraMap_apply,← jr,← IsScalarTower.algebraMap_apply]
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
  have ey : j (algebraMap D.CoordinateRing J (traceFrobY D)) = F (pdLocY D L) :=
    mul_right_cancel₀ nz (ez.trans z.symm)
  have ex : j (algebraMap D.CoordinateRing J (traceFrobX D)) = F (pdLocX D L) :=
    mul_right_cancel₀ nz (et.symm.trans t)
  have eq : F.comp (algebraMap D.CoordinateRing L) = j.comp (algebraMap D.CoordinateRing J) := by
    let e := eval₂Hom (algebraMap B D.CoordinateRing) ![traceFrobX D,traceFrobY D]
    have h : (F.comp (algebraMap D.CoordinateRing L)).comp e =
        (j.comp (algebraMap D.CoordinateRing J)).comp e := by
      apply MvPolynomial.ringHom_ext
      · intro x
        simp only [RingHom.comp_apply,e,eval₂Hom_C]
        rw [const,← jr,← IsScalarTower.algebraMap_apply (pdInfinityRing D) R J,
          ← IsScalarTower.algebraMap_apply B (pdInfinityRing D) J,← IsScalarTower.algebraMap_apply B D.CoordinateRing J]
      · intro i
        simp only [RingHom.comp_apply,e,eval₂Hom_X']
        fin_cases i
        · exact ex.symm
        · exact ey.symm
    apply RingHom.ext
    intro x
    obtain ⟨p,rfl⟩ := transport_plane_affine D x
    exact DFunLike.congr_fun h p
  have e : F (algebraMap D.CoordinateRing L c) = j (algebraMap D.CoordinateRing J c) := DFunLike.congr_fun eq c
  rw [e]
  exact ((IsLocalization.Away.algebraMap_isUnit c (S:=J)).map j).ne_zero
#print axioms transport_vertical_nonzero
end Q484.Crystal
