import Q484.HeightFull.MarkedOrbitMilneAxis
import Q484.HeightFull.ActionFieldCover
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


local notation "O" => Over.mk (𝟙 (Spec (CommRingCat.of K)))

theorem markedOrbitMilneRow (law : CurveFieldTorusLaw K)
    (P b : schemePoints C.variety O) (hb : b ≠ 0) (hne : b ≠ -P)
    (m : ActionMilneModel (C:=C) π e (restrictPoints C.variety (fieldPointArrow K ℂ) P))
    (s D : Kˣ) :
    ∃ (y : schemePoints T O) (coord : fieldRows T L → L),
      y.toMul ≫ π = b.toMul ∧
      (∀ x (t : Lˣ), coord (x + Additive.ofMul (unitPoint K L Unit
        (fun _ => Additive.ofMul t) ≫ m.inc)) = coord x * (t : L)) ∧
      coord (restrictPoints T (fieldPointArrow K L) y) =
        algebraMap K L (s : K) * algebraMap K L (D : K) ∧
      ∀ v : Over.mk (fieldSpecMap K L) ⟶ vectorOpen C m.Uₐ,
        v ≫ vectorOpenMap C m.Uₐ = fieldPointArrow K L ≫ b.toMul →
        coord (Additive.ofMul (v ≫ actionMilneSection m)) = algebraMap K L (s : K) := by
  obtain ⟨w,hw,hwπ⟩ := markedOrbitChart π P b hb hne m
  let x : schemePoints T O := Additive.ofMul (w ≫ actionMilneSection m)
  let z : Unit → Additive Kˣ := fun _ => Additive.ofMul D
  let u : schemePoints T O := Additive.ofMul (unitSections K Unit z ≫ m.inc)
  obtain ⟨coord,haxis,hbase⟩ := markedOrbitAxis law m
    (restrictPoints T (fieldPointArrow K L) x) (algebraMap K L (s : K))
  refine ⟨x + u,coord,?_,haxis,?_,?_⟩
  · have hu : u.toMul ≫ π = 1 := by
      change (unitSections K Unit z ≫ m.inc) ≫ π = 1
      rw [Category.assoc,m.sq.w,MonObj.comp_one,MonObj.comp_one]
    change (x.toMul * u.toMul) ≫ π = _
    rw [MonObj.mul_comp,hu,mul_one]
    exact hwπ
  · let t := Units.map (algebraMap K L).toMonoidHom D
    have ht : fieldPointArrow K L ≫ unitSections K Unit z =
        unitPoint K L Unit (fun _ => Additive.ofMul t) := by
      apply Over.OverMorphism.ext
      exact unitSections_change K L Unit z
    have hu : restrictPoints T (fieldPointArrow K L) u =
        Additive.ofMul (unitPoint K L Unit (fun _ => Additive.ofMul t) ≫ m.inc) := by
      apply Additive.toMul.injective
      change fieldPointArrow K L ≫ unitSections K Unit z ≫ m.inc = _
      rw [← Category.assoc,ht]
      rfl
    rw [map_add,hu]
    exact hbase t
  · intro v hv
    letI := actionVectorOpenMono C m.Uₐ
    have heq : v = fieldPointArrow K L ≫ w := by
      apply (cancel_mono (vectorOpenMap C m.Uₐ)).mp
      rw [hv,Category.assoc,hw]
    rw [heq,Category.assoc]
    have h := (haxis (restrictPoints T (fieldPointArrow K L) x) 1).symm.trans (hbase 1)
    change coord (restrictPoints T (fieldPointArrow K L) x) = _
    simpa only [Units.val_one,mul_one] using h

#print axioms markedOrbitMilneRow
end Q484.HeightFull
