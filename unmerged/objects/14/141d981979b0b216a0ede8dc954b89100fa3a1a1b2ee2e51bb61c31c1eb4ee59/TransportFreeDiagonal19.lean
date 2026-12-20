import Q484.CrystalFull.TransportMixedEdge
import Q484.CrystalFull.TransportFreeEval
namespace Q484.CrystalFull
open Q484.Crystal Polynomial
universe u
variable {R B U : Type u} [CommRing R] [CommRing B] [CommRing U]
    [Algebra R B] [Algebra R U] {L : Type*} {N : ℕ} {E : PrimitiveSystem R B U L}
    {I : Ideal U} {d : DividedPowers I} {pos : 0 < N} {hs : (N : U) = 0}

theorem freePathDiagonal (H : TraceChartSystem E I d pos hs) (k i : L) (b : B) :
    freeEval d 0 I.zero_mem
      (algebraMap U (DividedPowerAlgebra U U) (E.f i b) -
        freePath pos hs (H.atlas.path k b)) ∈ I := by
  have he : (Ideal.Quotient.mkₐ U I).comp
      ((freeEval d 0 I.zero_mem).comp (freePath pos hs)) =
      (Ideal.Quotient.mkₐ U I).comp (H.atlas.ev k i) := by
    ext
    change Ideal.Quotient.mk I (freeEval d 0 I.zero_mem (freePath pos hs (AdjoinRoot.root _))) =
      Ideal.Quotient.mk I (H.atlas.ev k i (AdjoinRoot.root _))
    rw [freeEval_path, map_zero, Ideal.Quotient.eq_zero_iff_mem.mpr (H.atlas.mem k i)]
  have hb := DFunLike.congr_fun he (H.atlas.path k b)
  change Ideal.Quotient.mk I (freeEval d 0 I.zero_mem (freePath pos hs (H.atlas.path k b))) =
    Ideal.Quotient.mk I (H.atlas.ev k i (H.atlas.path k b)) at hb
  rw [H.atlas.target, ← H.ef] at hb
  rw [map_sub, AlgHom.commutes]
  exact Ideal.Quotient.eq.mp hb.symm

#print axioms freePathDiagonal
end Q484.CrystalFull

