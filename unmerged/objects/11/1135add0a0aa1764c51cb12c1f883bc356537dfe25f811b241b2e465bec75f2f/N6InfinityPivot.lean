import Q484.HeightFull.PicMilneCurve
import Q484.HeightFull.VectorPlaneOneToOne
import Q484.HeightFull.VectorCubicValue
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.AddGraph Q484.Main
open Q484.Projection.ProjectiveChart Q484.Height Q484.Curve
open scoped CategoryTheory.MonObj Classical
attribute [local instance] ActionJinModel.group ActionJinModel.comm
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency true


section
variable {K : Type} [NormedField K] {A : AbelianVariety K}
private theorem n6Off (p : Spec (.of K) ⟶ space (Fin 3) K) (i : Fin 3)
    (h : inChart (L:=K) (K:=K) (I:=Fin 3) p i)
    (hz : p (⊥ : PrimeSpectrum K) ∉ U K (2 : Fin 3)) :
    affineCoord (L:=K) (K:=K) (I:=Fin 3) p i h 2 = 0 := by
  by_contra hn
  exact hz ((affineCoord_ne (L:=K) (K:=K) (I:=Fin 3) p i h 2).mp hn)

theorem n6InfinityPivot (a b : K)
    (e : A.variety.left ⟶ space (Fin 3) K)
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet a b)) (x : A.pointsOver K)
    (hz : (x.toMul.left ≫ e) (⊥ : PrimeSpectrum K) ∉ U K (2 : Fin 3)) :
    ∃ h : x.toMul.left (⊥ : PrimeSpectrum K) ∈ e ⁻¹ᵁ U K 1,
      pivotRatios (A:=A) (F:=K) e 1 x h = ![0,1,0] := by
  have coord (i : Fin 3) (h : x.toMul.left (⊥ : PrimeSpectrum K) ∈ e ⁻¹ᵁ U K i) :
      pivotRatios (A:=A) (F:=K) e i x h 0 = 0 ∧ pivotRatios (A:=A) (F:=K) e i x h 2 = 0 := by
    have z : pivotRatios (A:=A) (F:=K) e i x h 2 = 0 := by
      unfold pivotRatios
      rw [Q484.AddGraph.chartEval e _ x.toMul]
      exact n6Off (K:=K) (x.toMul.left ≫ e) i h hz
    have eq := vectorCubicValue (A:=A) (F:=K) e he a b image x i h
    simp [vectorCubicForm,z] at eq
    exact ⟨eq,z⟩
  obtain ⟨v,n⟩ := normalized_exists (L:=K) (K:=K) (I:=Fin 3) (x.toMul.left ≫ e)
  obtain ⟨j,hj⟩ := n.unit
  have hm := (n.mem j).mp (hj.trans_ne one_ne_zero)
  have h : x.toMul.left (⊥ : PrimeSpectrum K) ∈ e ⁻¹ᵁ U K 1 := by
    fin_cases j
    · have bad := (coord 0 hm).1
      unfold pivotRatios at bad
      exact (one_ne_zero ((affineCoord_self (L:=K) (K:=K) (I:=Fin 3) (x.toMul.left ≫ e) 0 hm).symm.trans ((Q484.AddGraph.chartEval e 0 x.toMul hm 0).symm.trans bad))).elim

    · exact hm
    · exact (hz hm).elim
  refine ⟨h,?_⟩
  funext j
  fin_cases j
  · exact (coord 1 h).1
  · unfold pivotRatios
    exact (Q484.AddGraph.chartEval e 1 x.toMul h 1).trans (affineCoord_self (L:=K) (K:=K) (I:=Fin 3) (x.toMul.left ≫ e) 1 h)

  · exact (coord 1 h).2

end
end Q484.HeightFull



