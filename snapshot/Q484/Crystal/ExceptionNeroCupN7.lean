import Q484.CrystalFull.TransportTraceClass
import Q484.CrystalFull.TransportCanonicalGenerator

namespace Q484.Crystal.NeroFirstCopy
open WeierstrassCurve
noncomputable section
variable {K H : Type} [Field K] [CharZero K] [AddCommGroup H] [Module K H]

def cupN7Pair (e : H ≃ₗ[K] K × K) : H →ₗ[K] H →ₗ[K] K where
  toFun x :=
    { toFun := fun y => (e x).1 * (e y).2 - (e x).2 * (e y).1
      map_add' := by
        intro y z
        simp only [map_add, Prod.fst_add, Prod.snd_add]
        ring
      map_smul' := by
        intro a y
        simp only [map_smul, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul]
        ring }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    change (e (x + y)).1 * (e z).2 - (e (x + y)).2 * (e z).1 =
      ((e x).1 * (e z).2 - (e x).2 * (e z).1) +
      ((e y).1 * (e z).2 - (e y).2 * (e z).1)
    simp only [map_add, Prod.fst_add, Prod.snd_add]
    ring
  map_smul' := by
    intro a x
    apply LinearMap.ext
    intro y
    change (e (a • x)).1 * (e y).2 - (e (a • x)).2 * (e y).1 =
      a * ((e x).1 * (e y).2 - (e x).2 * (e y).1)
    simp only [map_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

theorem cupN7_normalize (g : (K × K) ≃ₗ[K] H) :
    cupN7Pair g.symm (g (1,0)) (g (0,1)) = 1 := by
  change (g.symm (g (1,0))).1 * (g.symm (g (0,1))).2 -
    (g.symm (g (1,0))).2 * (g.symm (g (0,1))).1 = 1
  simp

set_option maxHeartbeats 4000000
theorem cupN7_read (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (F : pdAffineIntersection W →ₗ[K] K)
    (bd : ∀ b c, F (algebraMap W.CoordinateRing (pdAffineIntersection W) b -
      algebraMap (pdInfinityRing W) (pdAffineIntersection W) c) = 0)
    (y : ∀ δ : Derivation K (pdAffineIntersection W) (pdAffineIntersection W),
      (∀ t, (traceTransportBasis W).transportResidue (δ t) = 0) →
      (traceTransportBasis W).transportResidue
        (pdInfZ W (pdAffineIntersection W) * δ (pdLocY W (pdAffineIntersection W))) = -3 →
      F (pdInfZ W (pdAffineIntersection W) * δ (pdLocY W (pdAffineIntersection W))) = -3) :
    F (traceTransportBasis W).η.val.2 = 1 := by
  obtain ⟨δ,ω,v,canonical,left,right,glue,normal,hδ,ex,ord,_⟩ :=
    transport_curve_canonical_generator W
  apply mul_left_cancel₀ (show (-3 : K) ≠ 0 by norm_num)
  exact (traceTransportBasis W).transport_trace_degree F bd _ ord 1
    ((y δ ex ord).trans (mul_one _).symm)

end
end Q484.Crystal.NeroFirstCopy
