import Q484.HeightFull.MarkedOrbitMilneRow
import Q484.HeightFull.ActionProductLift
import Q484.HeightFull.MarkedOrbitLocalCast
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
namespace Q484.HeightFull
open Q484.Height Q484.Geometry Q484.Readout Q484.Height.IntegralTorus
open Q484.Projection.ProjectiveChart Q484.JointCrystal Q484.Height.MarkedProjection
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
variable {K L I : Type} [Field K] [Field L] [Algebra K L] [Algebra K ℂ]
  [Fintype I] [LinearOrder I] {C : AbelianVariety K}
  [GrpObj (Q484.Mixed.schemeTorus K Unit)]
  {e : C.variety.left ⟶ space (Fin 3) K}
local notation "O" => Over.mk (𝟙 (Spec (CommRingCat.of K)))

theorem markedOrbitMilneLift (law : CurveFieldTorusLaw K)
    {T : PairIndex I → Over (Spec (.of K))} [∀ j, GrpObj (T j)] [∀ j, IsCommMonObj (T j)]
    (π : ∀ j, T j ⟶ C.variety) [∀ j, IsMonHom (π j)]
    {G : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G]
    (u : G ⟶ (∏ᶜ fun _ : I => C.variety)) (v : G ⟶ (∏ᶜ T))
    (sq : IsPullback u v (fibreBaseArrow I C.variety) (fibreTupleArrow π))
    [∀ i, IsMonHom (u ≫ Pi.π (fun _ : I => C.variety) i)] [∀ j, IsMonHom (v ≫ Pi.π T j)]
    (P : PairIndex I → C.points) (b : I → C.points)
    (hb : ∀ i, b i ≠ 0) (hne : ∀ j, b j.val.1 ≠ -P j)
    (m : ∀ j, ActionMilneModel (C:=C) (π j) e (restrictPoints C.variety (fieldPointArrow K ℂ) (P j)))
    (s D : PairIndex I → Kˣ) :
    ∃ (R : schemePoints G O) (coord : ∀ j, fieldRows (T j) L → L),
      (∀ i, mapFieldPoints (u ≫ Pi.π (fun _ : I => C.variety) i)
        (restrictPoints G (fieldPointArrow K L) R) = C.extend L (b i)) ∧
      (∀ j x (t : Lˣ), coord j (x + Additive.ofMul (unitPoint K L Unit
        (fun _ => Additive.ofMul t) ≫ (m j).inc)) = coord j x * (t : L)) ∧
      (∀ j, coord j (mapFieldPoints (v ≫ Pi.π T j) (restrictPoints G (fieldPointArrow K L) R)) =
        algebraMap K L (s j : K) * algebraMap K L (D j : K)) ∧
      ∀ j (w : Over.mk (fieldSpecMap K L) ⟶ vectorOpen C (m j).Uₐ),
        w ≫ vectorOpenMap C (m j).Uₐ = fieldPointArrow K L ≫ (b j.val.1).toMul →
        coord j (Additive.ofMul (w ≫ actionMilneSection (m j))) = algebraMap K L (s j : K) := by
  choose y coord proj axis base sectionLaw using fun j =>
    markedOrbitMilneRow (L:=L) law (P j) (b j.val.1) (hb _) (hne j) (m j) (s j) (D j)
  obtain ⟨R,hR,hT⟩ := actionProduct_mark π u v sq (fun i => (b i).toMul) (fun j => (y j).toMul) proj
  refine ⟨R,coord,?_,axis,?_,sectionLaw⟩
  · intro i
    apply Additive.toMul.injective
    change (fieldPointArrow K L ≫ R.toMul) ≫ u ≫ Pi.π (fun _ : I => C.variety) i =
      fieldPointArrow K L ≫ (b i).toMul
    rw [Category.assoc,hR]
  · intro j
    have ht : mapFieldPoints (v ≫ Pi.π T j) (restrictPoints G (fieldPointArrow K L) R) =
        restrictPoints (T j) (fieldPointArrow K L) (y j) := by
      apply Additive.toMul.injective
      change (fieldPointArrow K L ≫ R.toMul) ≫ v ≫ Pi.π T j =
        fieldPointArrow K L ≫ (y j).toMul
      rw [Category.assoc,hT]
    rw [ht,base]

#print axioms markedOrbitMilneLift
end Q484.HeightFull
