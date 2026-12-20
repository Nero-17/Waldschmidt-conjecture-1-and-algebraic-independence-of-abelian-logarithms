import Q484.HeightFull.VectorPlaneTriple
import Q484.HeightFull.VectorPlaneOneToOne
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.Main Q484.AddGraph
open Q484.Projection.ProjectiveChart Q484.Curve
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

theorem vectorPlaneTripleInj {K F : Type} [Field K] [NormedField F] [Algebra K F]
    [DecidableEq F] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (W : WeierstrassCurve.Projective F) [W.IsElliptic]
    (P : A.pointsOver F → ellipticTriple W)
    (hp : ∀ y, Normalized (L := F) (K := K) (I := Fin 3) (y.toMul.left ≫ e) (P y).val) :
    Function.Injective (fun y => tripleToAffine W (P y)) := by
  intro x y eq
  obtain ⟨u,hu⟩ := (tripleToAffine_eq_iff W (P x) (P y)).mp eq
  have co (j : Fin 3) : (u : F) * (P y).val j = (P x).val j := congrFun hu j
  obtain ⟨i,hi⟩ := (hp y).unit
  have hx : (P x).val i = (u : F) := by rw [← co,hi,mul_one]
  have mx := ((hp x).mem i).mp (hx.trans_ne u.ne_zero)
  have my := ((hp y).mem i).mp (hi.trans_ne one_ne_zero)
  apply vectorPlaneOneToOne e he i x y mx my
  funext j
  unfold pivotRatios
  rw [chartEval,chartEval]
  have ex := (hp x).chart i mx j
  have ey := (hp y).chart i my j
  rw [hx] at ex
  rw [hi,one_mul] at ey
  exact mul_left_cancel₀ u.ne_zero (ex.symm.trans ((co j).symm.trans (congrArg (fun a => (u : F)*a) ey)))

#print axioms vectorPlaneTripleInj
end Q484.HeightFull
