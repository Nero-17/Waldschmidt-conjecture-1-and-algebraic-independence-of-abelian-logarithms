import Q484.HeightFull.GoodLinePullback
import Q484.Height.SchemeFibre

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open IntegralTorus
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
variable {R K I : Type} [CommRing R] [Field K] [Algebra R K] [LinearOrder I] [Fintype I]
    {X Y Z : Over (Spec (.of R))} {G B : Over (Spec (.of K))}
    {S : PairIndex I → Over (Spec (.of K))}
local notation "F" => (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K))))

theorem goodLineGenericFiniteType {T U : Scheme.{0}} (u : U ⟶ T)
    {A : Over T} [LocallyOfFiniteType A.hom] {D : Over U}
    (e : D ≅ (Over.pullback u).obj A) : LocallyOfFiniteType D.hom := by
  have : IsIso e.hom.left := (Over.forget U).map_isIso e.hom
  rw [← Over.w e.hom]
  change LocallyOfFiniteType (e.hom.left ≫ pullback.snd A.hom u)
  infer_instance

theorem goodLineDiagonal (f : ∀ j, S j ⟶ B)
    (arrow : G ⟶ (∏ᶜ fun _ : I => B)) (v : G ⟶ (∏ᶜ S))
    (sq : IsPullback arrow v (fibreBaseArrow I B) (fibreTupleArrow f))
    (π : X ⟶ Z) (pr : I → (Z ⟶ Y))
    (L : PairIndex I → Over Z.left) (split : Over.mk π.left ≅ ∏ᶜ L)
    (e : G ⟶ (F).obj X) (d : B ≅ (F).obj Y)
    (q : ∀ j, (F).obj (lineFactor Z (L j)) ⟶ S j)
    (hs : ∀ j, IsPullback ((F).map (lineProjection Z (L j))) (q j)
      ((F).map (pr j.val.1) ≫ d.inv) (f j))
    (he : ∀ j, e ≫ (F).map (lineComponent π (split.hom ≫ Pi.π L j)) ≫ q j = v ≫ Pi.π S j) :
    ∀ i, (arrow ≫ Pi.π (fun _ : I => B) i) ≫ d.hom =
      e ≫ (F).map (π ≫ pr i) := by
  intro i
  let j : PairIndex I := ⟨(i,i), le_rfl⟩
  have hf : arrow ≫ Pi.π (fun _ : I => B) i = (v ≫ Pi.π S j) ≫ f j := by
    simpa only [fibreBaseArrow, fibreTupleArrow, Category.assoc, Pi.lift_comp_π, j] using
      congrArg (fun a => a ≫ Pi.π (fun _ : PairIndex I => B) j) sq.w
  rw [hf, ← he, Category.assoc e, Category.assoc _ (q j), ← (hs j).w,
    ← Category.assoc ((F).map (lineComponent π (split.hom ≫ Pi.π L j))),
    ← Functor.map_comp, lineComponent_projection]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Functor.map_comp, j]

theorem goodLineTorus (f : ∀ j, S j ⟶ B) [GrpObj B]
    [GrpObj (∏ᶜ fun _ : I => B)] [∀ i, IsMonHom (Pi.π (fun _ : I => B) i)]
    (arrow : G ⟶ (∏ᶜ fun _ : I => B)) (v : G ⟶ (∏ᶜ S))
    (sq : IsPullback arrow v (fibreBaseArrow I B) (fibreTupleArrow f))
    (incl : ∀ j, schemeTorus K Unit ⟶ S j)
    (kernel₁ : ∀ j, IsPullback (incl j) (lineBase _) (f j) 1) :
    ∃ c : schemeTorus K (PairIndex I) ⟶ G, c ≫ arrow = lineBase _ ≫ 1 ∧
      ∀ j, c ≫ v ≫ Pi.π S j = torusProjection K (PairIndex I) j ≫ incl j := by
  let t := Pi.lift (f := S) (fun j => torusProjection K (PairIndex I) j ≫ incl j)
  have hw : (lineBase (schemeTorus K (PairIndex I)) ≫ 1) ≫ fibreBaseArrow I B =
      t ≫ fibreTupleArrow f := by
    apply Pi.hom_ext
    intro j
    rw [Category.assoc, Category.assoc t, fibreBaseArrow, fibreTupleArrow, Pi.lift_comp_π,
      Pi.lift_comp_π, ← Category.assoc t, show t ≫ Pi.π S j =
        torusProjection K (PairIndex I) j ≫ incl j from Pi.lift_comp_π _ _,
      Category.assoc _ (incl j), (kernel₁ j).w]
    simp only [Category.assoc, MonObj.one_comp, MonObj.comp_one]
  refine ⟨sq.lift _ _ hw, sq.lift_fst _ _ _, fun j => ?_⟩
  rw [← Category.assoc, sq.lift_snd]
  exact Pi.lift_comp_π _ _

end Q484.Height
