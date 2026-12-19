import Q484.HeightFull.GoodLineDiagonal
import Q484.HeightFull.GoodLineSingleSections
import Q484.HeightFull.GoodLineSingleKernel
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open IntegralTorus
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option maxRecDepth 5000
variable {R K I : Type} [CommRing R] [Field K] [Algebra R K] [LinearOrder I] [Fintype I]
    {X Y Z : Over (Spec (.of R))} {G B : Over (Spec (.of K))}
    {S : PairIndex I → Over (Spec (.of K))}
local notation "F" => (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K))))

theorem goodLineMarked [GrpObj Z] [IsCommMonObj Z] [GrpObj Y] [IsCommMonObj Y]
    [GrpObj B] [IsCommMonObj B]
    [GrpObj (∏ᶜ fun _ : I => B)] [∀ i, IsMonHom (Pi.π (fun _ : I => B) i)]
    (f : ∀ j, S j ⟶ B)
    (arrow : G ⟶ (∏ᶜ fun _ : I => B)) (v : G ⟶ (∏ᶜ S))
    (sq : IsPullback arrow v (fibreBaseArrow I B) (fibreTupleArrow f))
    (incl : ∀ j, schemeTorus K Unit ⟶ S j)
    (π : X ⟶ Z) (pr : I → (Z ⟶ Y)) [∀ i, IsMonHom (pr i)]
    (fan : IsLimit (Fan.mk (f := fun _ : I => Y) Z pr))
    (E : PairIndex I → Over Z.left) (zero : ∀ j, Z.left ⟶ (E j).left)
    (charts : ∀ j, ∀ y : Z.left, ∃ V : Z.left.Opens, y ∈ V ∧ GoodLineChart (E j) (zero j) V)
    (split : Over.mk π.left ≅ ∏ᶜ fun j => goodLinePunctured (charts j))
    (rigid : ∀ j, schemeTorus R Unit ≅ pullback
      (lineProjection Z (goodLinePunctured (charts j))) (1 : Over.mk (𝟙 _) ⟶ Z))
    (e : G ⟶ (F).obj X) (d : B ≅ (F).obj Y) [IsMonHom d.hom]
    (q : ∀ j, (F).obj (lineFactor Z (goodLinePunctured (charts j))) ⟶ S j)
    (hs : ∀ j, IsPullback ((F).map (lineProjection Z (goodLinePunctured (charts j)))) (q j)
      ((F).map (pr j.val.1) ≫ d.inv) (f j))
    (he : ∀ j, e ≫ (F).map (lineComponent π
      (split.hom ≫ Pi.π (fun k => goodLinePunctured (charts k)) j)) ≫ q j = v ≫ Pi.π S j)
    (hb : ∀ j, torusLift R K Unit ≫ (F).map (goodLineAxis (rigid j)) ≫ q j = incl j) :
    (∀ j, ∀ y : B.left, ∃ V : B.left.Opens, y ∈ V ∧
      ∃ s : V.toScheme ⟶ (S j).left, s ≫ (f j).left = V.ι) ∧
    (∀ j, IsPullback (incl j) (lineBase _) (f j) 1) ∧
    (∀ i, (arrow ≫ Pi.π (fun _ : I => B) i) ≫ d.hom = e ≫ (F).map (π ≫ pr i)) ∧
    ∃ c : schemeTorus K (PairIndex I) ⟶ G, c ≫ arrow = lineBase _ ≫ 1 ∧
      (∀ j, c ≫ v ≫ Pi.π S j = torusProjection K (PairIndex I) j ≫ incl j) ∧
      ∀ j, c ≫ e ≫ (F).map (lineComponent π
        (split.hom ≫ Pi.π (fun k => goodLinePunctured (charts k)) j)) =
        torusLift R K (PairIndex I) ≫ (F).map (torusProjection R (PairIndex I) j ≫
          goodLineAxis (rigid j)) := by
  have hk := fun j : PairIndex I => goodLineSingleKernel (pr j.val.1) (goodLinePunctured (charts j))
    (rigid j) d (f j) (q j) (hs j) (incl j) (hb j)
  have hp := goodLineDiagonal f arrow v sq π pr (fun k => goodLinePunctured (charts k))
    split e d q hs he
  obtain ⟨c, hc, ht⟩ := goodLineTorus f arrow v sq incl hk
  refine ⟨fun j => goodLineSingleSections _ pr fan j.val.1 d (E j) (zero j) (charts j)
    (f j) (q j) (hs j), hk, hp, c, hc, ht, ?_⟩
  have hz : c ≫ e ≫ (F).map π = 1 := by
    apply (baseChangeFan (Spec.map (CommRingCat.ofHom (algebraMap R K))) pr fan).hom_ext
    rintro ⟨i⟩
    change (c ≫ e ≫ (F).map π) ≫ (F).map (pr i) = 1 ≫ (F).map (pr i)
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, ← hp,
      ← Category.assoc, ← Category.assoc c, hc]
    simp only [Category.assoc, MonObj.one_comp, MonObj.comp_one]
  intro j
  apply (hs j).hom_ext
  · rw [Category.assoc, Category.assoc, ← Functor.map_comp, lineComponent_projection, hz,
      Category.assoc, ← Functor.map_comp, Category.assoc, (goodLineAxis_kernel (rigid j)).w,
      MonObj.comp_one, MonObj.comp_one, Functor.map_one, MonObj.comp_one]
  · rw [Category.assoc, Category.assoc, he, ht, Functor.map_comp,
      ← Category.assoc (torusLift R K (PairIndex I)), torusLift_projection,
      Category.assoc, Category.assoc, hb]

end Q484.Height
