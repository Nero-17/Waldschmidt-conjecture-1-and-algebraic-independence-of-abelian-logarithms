import Q484.Crystal.TraceFinitePull
import Q484.Crystal.TraceDegreeSeparable

namespace Q484.MixedSlots
open Q484.Crystal WeierstrassCurve.Affine

set_option maxHeartbeats 1200000 in
theorem firstPeriodVeluSeparable {L : Type*} [Field L] [DecidableEq L]
    [IsAlgClosed L] [Infinite L] [CharP L 3] [PerfectRing L 3]
    {V W : WeierstrassCurve.Affine L} [V.IsElliptic] [W.IsElliptic]
    [CharP V.FunctionField 3] [DecidableEq V.FunctionField] [DecidableEq W.FunctionField]
    (A : TraceAtlas V) (f : W.FunctionField →ₐ[L] V.FunctionField)
    (ord : (A.F 0 (f (-traceGenericX W / traceGenericY W))).order = 1) :
    letI := f.toRingHom.toAlgebra
    Algebra.IsSeparable W.FunctionField V.FunctionField := by
  letI := f.toRingHom.toAlgebra
  haveI : IsScalarTower L W.FunctionField V.FunctionField :=
    IsScalarTower.of_algebraMap_eq fun a => (f.commutes a).symm
  haveI : Module.Finite W.FunctionField V.FunctionField := trace_finite_pull V W f
  by_contra h
  obtain ⟨g,hg,_⟩ := frob_weierstrass_twist (M := W.FunctionField) V 3 h
  let z := -traceGenericX W / traceGenericY W
  have e := congrArg (A.F 0) (hg z)
  change A.F 0 (_ ^ (3 : ℕ)) = A.F 0 (f z) at e
  change (A.F 0 (f z)).order = 1 at ord
  rw [map_pow] at e
  rw [← e,HahnSeries.order_pow,nsmul_eq_mul] at ord
  norm_num at ord
  omega

#print axioms firstPeriodVeluSeparable
end Q484.MixedSlots
