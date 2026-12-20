import Q484.Curve.EllipticProjective
import Q484.Main.ProjectiveCoordinates

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Curve Q484.Main Q484.Projection.ProjectiveChart

theorem actionArchRepresentative {K : Type} [Field K]
    (W : WeierstrassCurve.Projective ℂ) [W.IsElliptic] [DecidableEq ℂ]
    (P Q : ellipticTriple W) (f : Spec (.of ℂ) ⟶ space (Fin 3) K) [Algebra K ℂ]
    (hp : Normalized (L := ℂ) (K := K) (I := Fin 3) f P.val)
    (hq : Normalized (L := ℂ) (K := K) (I := Fin 3) f Q.val) :
    tripleToAffine W P = tripleToAffine W Q := by
  obtain ⟨i, hi⟩ := hq.unit
  have hm := (hq.mem i).mp (by rw [hi]; exact one_ne_zero)
  apply (tripleToAffine_eq_iff W P Q).mpr
  refine ⟨Units.mk0 (P.val i) ((hp.mem i).mpr hm), ?_⟩
  funext j
  change P.val i * Q.val j = P.val j
  rw [hq.chart i hm j, hi, one_mul]
  exact (hp.chart i hm j).symm

end Q484.HeightFull
#print axioms Q484.HeightFull.actionArchRepresentative
