import Q484.CrystalFull.Deuring72Torsion
import Q484.CrystalFull.Deuring72PointRange

namespace Q484.CrystalFull
open Q484.Crystal MvPolynomial
universe u

theorem deuring72_torsion_values {K L : Type u} [Field K] [Field L] [Algebra K L]
    [DecidableEq K] [DecidableEq L] [IsAlgClosed K] [IsAlgClosed L] [CharZero K] [CharZero L]
    (count : TraceTorsionCount.{u} 0) (E : WeierstrassCurve K) [E.IsElliptic]
    (b : AddMonoid.End (E.map (algebraMap K L)).toAffine.Point)
    (P Q : MvPolynomial Bool L) (i : Bool) (x : E.toAffine.Point)
    (n : ℕ) (hn : 0 < n) (hx : n • x = 0)
    (hq : eval (algebraMap K L ∘ affineCoords E.toAffine x) Q ≠ 0)
    (he : eval (algebraMap K L ∘ affineCoords E.toAffine x) P /
      eval (algebraMap K L ∘ affineCoords E.toAffine x) Q =
      affineCoords (E.map (algebraMap K L)).toAffine (b (traceKernelPointHom E L x)) i) :
    ∃ y : K, eval (algebraMap K L ∘ affineCoords E.toAffine x) P =
      algebraMap K L y * eval (algebraMap K L ∘ affineCoords E.toAffine x) Q := by
  have killed : n • b (traceKernelPointHom E L x) = 0 := by
    rw [← map_nsmul, ← map_nsmul, hx, map_zero, map_zero]
  obtain ⟨z,_,hz⟩ := deuring72_torsion count E n hn (b (traceKernelPointHom E L x)) killed
  rw [← traceKernelPointHom_apply] at hz
  refine ⟨affineCoords E.toAffine z i, (div_eq_iff hq).mp ?_⟩
  exact he.trans (by rw [← hz, deuring72_point_coords])

#print axioms deuring72_torsion_values

end Q484.CrystalFull
