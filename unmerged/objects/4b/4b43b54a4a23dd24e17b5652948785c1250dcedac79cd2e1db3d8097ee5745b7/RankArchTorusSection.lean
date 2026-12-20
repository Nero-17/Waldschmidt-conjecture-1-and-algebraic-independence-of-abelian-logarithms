import Q484.HeightFull.MarkedOrbitMilneRow
import Q484.HeightFull.MarkedUnitSection
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
namespace Q484.HeightFull
open Q484.Height Q484.Geometry Q484.Readout Q484.Height.IntegralTorus
open Q484.Projection.ProjectiveChart Q484.JointCrystal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra K ℂ]
  {C : AbelianVariety K} {T : Over (Spec (.of K))} [GrpObj T] [IsCommMonObj T]
  {π : T ⟶ C.variety} [IsMonHom π]
  [GrpObj (Q484.Mixed.schemeTorus K Unit)]
  {e : C.variety.left ⟶ space (Fin 3) K} {r : C.pointsOver ℂ}

theorem rankArchTorusSection (P : C.points)
    (m : ActionMilneModel (C:=C) π e (restrictPoints C.variety (fieldPointArrow K ℂ) P))
    (p : fieldRows T L →+ C.pointsOver L)
    (hp : ∀ y, (p y).toMul = y.toMul ≫ π) (onto : Function.Surjective p) :
    ∃ S : C.pointsOver L → fieldRows T L, (∀ x, p (S x) = x) ∧
      (∀ x (w : Over.mk (fieldSpecMap K L) ⟶ vectorOpen C m.Uₐ),
        w ≫ vectorOpenMap C m.Uₐ = x.toMul →
        S x = Additive.ofMul (w ≫ actionMilneSection m)) ∧
      ∀ b : C.points, b ≠ 0 → b ≠ -P →
        ∃ w : Over.mk (fieldSpecMap K L) ⟶ vectorOpen C m.Uₐ,
          w ≫ vectorOpenMap C m.Uₐ = fieldPointArrow K L ≫ b.toMul ∧
          S (C.extend L b) = Additive.ofMul (w ≫ actionMilneSection m) := by
  letI := actionVectorOpenMono C m.Uₐ
  have pick (x : C.pointsOver L) : ∃ y : fieldRows T L, p y = x ∧
      ∀ w : Over.mk (fieldSpecMap K L) ⟶ vectorOpen C m.Uₐ,
        w ≫ vectorOpenMap C m.Uₐ = x.toMul → y = Additive.ofMul (w ≫ actionMilneSection m) := by
    by_cases h : ∃ w : Over.mk (fieldSpecMap K L) ⟶ vectorOpen C m.Uₐ,
        w ≫ vectorOpenMap C m.Uₐ = x.toMul
    · obtain ⟨v,hv⟩ := h
      refine ⟨Additive.ofMul (v ≫ actionMilneSection m),?_,?_⟩
      · apply Additive.toMul.injective
        rw [hp]
        change (v ≫ actionMilneSection m) ≫ π = x.toMul
        rw [Category.assoc,rankArchChosenSection,hv]
      · intro w hw
        rw [(cancel_mono (vectorOpenMap C m.Uₐ)).mp (hv.trans hw.symm)]
    · obtain ⟨y,hy⟩ := onto x
      exact ⟨y,hy,fun w hw => (h ⟨w,hw⟩).elim⟩
  choose S hs chart using pick
  refine ⟨S,hs,chart,?_⟩
  intro b hb hn
  obtain ⟨v,hv,_⟩ := markedOrbitChart π P b hb hn m
  have hw : (fieldPointArrow K L ≫ v) ≫ vectorOpenMap C m.Uₐ =
      fieldPointArrow K L ≫ b.toMul := by rw [Category.assoc,hv]
  exact ⟨_,hw,chart (C.extend L b) _ hw⟩
#print axioms rankArchTorusSection
end Q484.HeightFull
