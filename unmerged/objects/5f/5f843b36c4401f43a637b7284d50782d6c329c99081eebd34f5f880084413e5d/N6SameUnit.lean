import Q484.HeightFull.PicMilneCurve
import Q484.HeightFull.VectorPlaneOneToOne
import Q484.HeightFull.VectorCubicValue
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.AddGraph Q484.Main
open Q484.Projection.ProjectiveChart Q484.Height Q484.Curve
open scoped CategoryTheory.MonObj Classical
attribute [local instance] ActionJinModel.group ActionJinModel.comm
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true
variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}

private theorem n6Off (p : Spec (.of K) ⟶ space (Fin 3) K) (i : Fin 3)
    (h : inChart (L:=K) (K:=K) (I:=Fin 3) p i)
    (hz : p (⊥ : PrimeSpectrum K) ∉ U K (2 : Fin 3)) :
    affineCoord (L:=K) (K:=K) (I:=Fin 3) p i h 2 = 0 := by
  by_contra hn
  exact hz ((affineCoord_ne (L:=K) (K:=K) (I:=Fin 3) p i h 2).mp hn)

private theorem n6InfinityPivot (a b : K)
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
      rw [Q484.AddGraph.chartEval e _ x.toMul,affineCoord_self] at bad
      exact (one_ne_zero bad).elim
    · exact hm
    · exact (hz hm).elim
  refine ⟨h,?_⟩
  funext j
  fin_cases j
  · exact (coord 1 h).1
  · unfold pivotRatios
    rw [Q484.AddGraph.chartEval e _ x.toMul,affineCoord_self]
    rfl
  · exact (coord 1 h).2

theorem n6SameUnit (g₂ g₃ : K)
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆))
    (org : ((1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety).left ≫ e) (⊥ : PrimeSpectrum K) ∉ U K (2 : Fin 3))
    (jin : ActionJinModel (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆)
    (ho : ActionJinOrigin jin) :
    ∃ i : A.variety ≅ jin.X, i.hom.left ≫ jin.i = e ∧
      (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety) ≫ i.hom = 1 := by
  haveI : AlgebraicGeometry.IsReduced A.variety.left := by
    obtain ⟨h⟩ := (inferInstance : GeometricallyReduced A.variety.hom)
    exact h (𝟙 (Spec (.of K))) (𝟙 A.variety.left) A.variety.hom (IsPullback.of_horiz_isIso ⟨by simp⟩)
  obtain ⟨j,hj⟩ := actionCubicIso (X:=A.variety) _ _ e he image
  obtain ⟨_,_,_,_,k,_,_,hk⟩ := actionCubicJin jin
  let i := j ≪≫ k.symm
  have hi : i.hom.left ≫ jin.i = e := by
    rw [← hk,← Category.assoc]
    change (i.hom ≫ k.hom).left ≫ _ = _
    rw [show i.hom ≫ k.hom = j.hom by simp only [i,Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.inv_hom_id,Category.comp_id]]
    exact hj
  refine ⟨i,hi,?_⟩
  let x : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety := 1
  let y : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety :=
    (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ jin.X) ≫ i.inv
  have hy : (y.left ≫ e) (⊥ : PrimeSpectrum K) ∉ U K (2 : Fin 3) := by
    rw [← hi,← Category.assoc]
    change ((y ≫ i.hom).left ≫ jin.i) _ ∉ _
    simp only [y,Category.assoc,Iso.inv_hom_id,Category.comp_id]
    exact ho
  have self : fieldSpecMap K K = 𝟙 (Spec (.of K)) := by
    unfold fieldSpecMap
    change Spec.map (𝟙 (CommRingCat.of K)) = _
    exact Spec.map_id _
  let liftPoint (z : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety) : A.pointsOver K :=
    Additive.ofMul (Over.homMk z.left (by rw [Over.w]; exact self.symm) :
      Over.mk (fieldSpecMap K K) ⟶ A.variety)
  obtain ⟨hx,ex⟩ := n6InfinityPivot (A:=A) _ _ e he image (liftPoint x) org
  obtain ⟨hy',ey⟩ := n6InfinityPivot (A:=A) _ _ e he image (liftPoint y) hy
  have eq := vectorPlaneOneToOne (A:=A) (F:=K) e he 1 (liftPoint x) (liftPoint y) hx hy' (ex.trans ey.symm)
  have xy : x = y := Over.OverMorphism.ext (congrArg (fun z : A.pointsOver K => z.toMul.left) eq)
  change x ≫ i.hom = _
  rw [xy]
  simp [y]
#print axioms n6SameUnit
end Q484.HeightFull




