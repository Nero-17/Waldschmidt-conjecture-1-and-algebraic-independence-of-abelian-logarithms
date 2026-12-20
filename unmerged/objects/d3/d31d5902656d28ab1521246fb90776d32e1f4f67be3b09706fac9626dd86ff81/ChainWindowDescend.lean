import Q484.SingleCrystal.ChainWindowChart
import Q484.SingleCrystal.WindowBettiPeriod
namespace Q484.HeightFull.WindowChart
open Q484.Height.MarkedProjection Q484.HeightGrid Q484.Height Q484.JointCrystal WeierstrassCurve.Affine
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2000000
variable {I : Type} {J : I → Type} [∀ i, Fintype (J i)]
    {K D : Type} [Field K] [Field D] [Algebra K D] [Algebra D ℂ]
    {chart : EllipticChart J} {periods : FW.Periods} {Λ quasi : ℤ × ℤ →+ ℂ}
    {i : I} {W : WeierstrassCurve.Affine K}
    (C : WindowChart chart periods Λ quasi i W D)
    (F : Type) [Field F] [Algebra K F] [Algebra F D] [IsScalarTower K F D]
    [Algebra F ℂ] [IsScalarTower F D ℂ]

private theorem cast_affine {U V : WeierstrassCurve.Affine ℂ} (h : U = V)
    {x y : ℂ} (a : U.Nonsingular x y) :
    ∃ b, bettiPointCast h (.some x y a) = .some x y b := by
  subst V
  exact ⟨a,rfl⟩

def descend (C : WindowChart chart periods Λ quasi i W D)
    (F : Type) [Field F] [Algebra K F] [Algebra F D] [IsScalarTower K F D]
    [Algebra F ℂ] [IsScalarTower F D ℂ] : WindowChart chart periods Λ quasi i W F where
  fwData := C.fwData
  aux := C.aux
  disc := C.disc
  u := (bettiPointCast (bettiComplexEq W F D)).toAddMonoidHom.comp C.u
  aff := by
    intro x hx
    obtain ⟨a,ha⟩ := C.aff x hx
    change ∃ b, bettiPointCast (bettiComplexEq W F D) (C.u x) = .some _ _ b
    rw [ha]
    exact cast_affine _ a
  zeroes := by
    intro x
    exact (C.zeroes x).trans (map_eq_zero_iff (bettiPointCast (bettiComplexEq W F D)) (bettiPointCast (bettiComplexEq W F D)).injective).symm
  hs := C.hs
  exactness := by
    intro x
    exact (map_eq_zero_iff (bettiPointCast (bettiComplexEq W F D)) (bettiPointCast (bettiComplexEq W F D)).injective).trans (C.exactness x)
  onto := (bettiPointCast (bettiComplexEq W F D)).surjective.comp C.onto

theorem descend_u (x : ℂ) : (C.descend F).u x = bettiPointCast (bettiComplexEq W F D) (C.u x) := rfl

#print axioms descend
#print axioms descend_u
end
end Q484.HeightFull.WindowChart
