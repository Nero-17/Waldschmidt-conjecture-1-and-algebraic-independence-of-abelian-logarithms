import Q484.MixedSlots.FirstPeriodBetaFinite
import Q484.Crystal.TraceEndRing

namespace Q484.MixedSlots
open Q484.Crystal

theorem firstPeriodBetaRational {L : Type*} [Field L] [DecidableEq L]
    [IsAlgClosed L] [Infinite L] {V : WeierstrassCurve.Affine L} [V.IsElliptic]
    (ζ J : V.Point →+ V.Point) (hζ : TraceRationalMap ζ) (hJ : TraceRationalMap J)
    (j : Fin 4) :
    TraceRationalMap (firstPeriodPointMaps J (firstPeriodPointW ζ) j) ∧
    TraceRationalMap (firstPeriodPointAdj J (firstPeriodPointW ζ) j) := by
  let S := traceEndRing V
  have hz : (ζ : AddMonoid.End V.Point) ∈ S := hζ
  have hj : (J : AddMonoid.End V.Point) ∈ S := hJ
  have hw : (firstPeriodPointW ζ : AddMonoid.End V.Point) ∈ S :=
    S.add_mem (S.zsmul_mem hz (2 : ℤ)) S.one_mem
  have h4 := S.zsmul_mem S.one_mem (-4 : ℤ)
  have h13 := S.zsmul_mem S.one_mem (-13 : ℤ)
  have h3 := S.zsmul_mem hj (3 : ℤ)
  have h3w := S.zsmul_mem (S.mul_mem hw hj) (3 : ℤ)
  fin_cases j
  · exact ⟨S.add_mem h4 h3, S.sub_mem h4 h3⟩
  · exact ⟨S.one_mem, S.one_mem⟩
  · exact ⟨S.sub_mem h4 h3, S.add_mem h4 h3⟩
  · exact ⟨S.add_mem h13 h3w, S.sub_mem h13 h3w⟩

#print axioms firstPeriodBetaRational
end Q484.MixedSlots
