import Q484.HeightFull.ActionMilneModel
import Q484.HeightFull.GoodLineMarked
import Q484.HeightFull.GoodLineFixed
import Q484.HeightFull.GoodOpenFixed
import Q484.HeightFull.GoodOpenPoincare

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull
open Q484.Height Q484.Geometry Q484.Readout Q484.Division Q484.Height.IntegralTorus Filter
open Q484.Projection.ProjectiveChart IsLocalRing
set_option maxHeartbeats 4500000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false

variable {I K L A : Type} [LinearOrder I] [Fintype I] [Field K] [NumberField K]
  [Field L] [Algebra K L] [AddCommGroup A] [Algebra K ℂ]
  {G : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G]
  {C : AbelianVariety K} {S : PairIndex I → Over (Spec (.of K))}
local notation "B" => C.variety
variable {D : Type} [CommRing D] [Algebra (𝓞 K) D] [Algebra D K]
local notation "F" => (Over.pullback (goodOpenSpec D K))

/-- A single integral family with the selected generic axes suffices at every good prime. -/
theorem actionSpreadOutside
    (f : ∀ j, S j ⟶ B)
    (arrow : G ⟶ (∏ᶜ fun _ : I => B)) (v : G ⟶ (∏ᶜ S))
    (sq : IsPullback arrow v (fibreBaseArrow I B) (fibreTupleArrow f))
    [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]
    [∀ j, IsMonHom (f j)] [∀ k, IsMonHom (arrow ≫ Pi.π (fun _ : I => B) k)]
    [∀ j, IsMonHom (v ≫ Pi.π S j)]
    [GrpObj (∏ᶜ fun _ : I => B)] [∀ s, IsMonHom (Pi.π (fun _ : I => B) s)]
    [GrpObj (Q484.Mixed.schemeTorus K Unit)]
    {e : C.variety.left ⟶ space (Fin 3) K} {r : PairIndex I → fieldRows B ℂ}
    (models : ∀ j, ActionMilneModel (C := C) (f j) e (r j))
    (identify : fieldRows B L ≃+ A)
    (incMap : ∀ j, Additive Lˣ →+ fieldRows (S j) L)
    (hi : ∀ j z, (incMap j z).toMul = unitPoint K L Unit (fun _ => z) ≫ (models j).inc)
    (hex : ∀ j y, identify (mapFieldPoints (L := L) (f j) y) = 0 ↔ ∃ z, incMap j z = y)
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (s : 𝓞 K) (hs : s ≠ 0) [IsLocalization.Away s D]
    (hu : ∀ x : 𝓞 K, algebraMap D K (algebraMap (𝓞 K) D x) = (x : K))
    {X Y Z : Over (Spec (.of D))} [GrpObj X] [IsCommMonObj X]
    [GrpObj Y] [IsCommMonObj Y] [GrpObj Z] [IsCommMonObj Z]
    [IsSeparated Y.hom] [LocallyOfFiniteType Y.hom]
    (π : X ⟶ Z) [IsMonHom π] (pr : I → (Z ⟶ Y)) [∀ i, IsMonHom (pr i)]
    (fan : IsLimit (Fan.mk (f := fun _ : I => Y) Z pr))
    (E : PairIndex I → Over Z.left) (zero : ∀ j, Z.left ⟶ (E j).left)
    (charts : ∀ j, ∀ y : Z.left, ∃ V : Z.left.Opens, y ∈ V ∧ GoodLineChart (E j) (zero j) V)
    (split : Over.mk π.left ≅ ∏ᶜ fun j => goodLinePunctured (charts j))
    (rigid : ∀ j, schemeTorus D Unit ≅ pullback
      (lineProjection Z (goodLinePunctured (charts j))) (1 : Over.mk (𝟙 _) ⟶ Z))
    (e₀ : G ≅ (F).obj X) [IsMonHom e₀.hom]
    (d₀ : B ≅ (F).obj Y) [IsMonHom d₀.hom]
    (q : ∀ j, (F).obj (lineFactor Z (goodLinePunctured (charts j))) ⟶ S j)
    (hq : ∀ j, IsPullback ((F).map (lineProjection Z (goodLinePunctured (charts j)))) (q j)
      ((F).map (pr j.val.1) ≫ d₀.inv) (f j))
    (he : ∀ j, e₀.hom ≫ (F).map (lineComponent π
      (split.hom ≫ Pi.π (fun k => goodLinePunctured (charts k)) j)) ≫ q j = v ≫ Pi.π S j)
    (hb : ∀ j, torusLift D K Unit ≫ (F).map (goodLineAxis (rigid j)) ≫ q j = (models j).inc)
    (finite : ∀ N : ℕ, N ≠ 0 → IsFinite (modelMultiply Y N).left)
    (etale : ∀ N : ℕ, N ≠ 0 →
      Etale (modelMultiply ((Over.pullback (invertMultiply D N)).obj Y) N).left) :
      let π := fun j => identify.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))
      let φ := (schemeFibreEquiv (L := L) f arrow v sq).trans
        (fibreChange identify (fun j => mapFieldPoints (L := L) (f j)))
      let i' := realizedInjection π incMap hex φ
      let p₀ := realizedProjection π φ
      ∃ T' : Finset ℕ, ∀ p' : fieldRows G L →+ (I → fieldRows B L),
        (∀ y j, identify (p' y j) = p₀ y j) →
        ∀ᶠ N in atTop, HasModelsOutside G B N R i' p' T' := by
  obtain ⟨_,_,hp,c,kernel,hc,axis⟩ := goodLineMarked f arrow v sq
    (fun j => (models j).inc) π pr fan E zero charts split rigid e₀.hom d₀ q hq he hb
  obtain ⟨incR,kerSq,hcc⟩ := goodLineFixed (goodOpenSpec D K) π pr fan
    (fun k => goodLinePunctured (charts k)) split rigid c
    (fun i => arrow ≫ Pi.π (fun _ : I => B) i) e₀.hom d₀.hom (torusLift D K (PairIndex I))
    (by intro i; rw [← Category.assoc, kernel, Category.assoc, MonObj.one_comp, MonObj.comp_one])
    hp axis
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) D))) :=
    IsOpenImmersion.of_isLocalization s
  obtain ⟨hsep,hft,lineCharts,_⟩ := goodLineCanonical π pr fan E zero charts split
  have compare := goodOpenFixed (Ω := L) s hu π pr incR c
    (fun j => arrow ≫ Pi.π (fun _ : I => B) j) e₀ d₀ hp hcc
  exact poincare_models_good_open f arrow v sq identify incMap hex R c kernel
    (fun j => (models j).inc) hc hi s hs π pr fan E
    (fun j => goodLinePunctured (charts j)) zero (fun j => goodLine_zero_section (charts j))
    (fun j => goodLineInclusion (charts j)) (fun j => goodLineInclusion_range (charts j))
    (fun j => split.hom ≫ Pi.π (fun k => goodLinePunctured (charts k)) j)
    (goodLineFanIso split) lineCharts incR (lineBase _) kerSq
    (e₀.hom.left ≫ pullback.fst X.hom (goodOpenSpec D K))
    (goodOpenFixed_over hu e₀) finite etale compare

#print axioms actionSpreadOutside
end Q484.HeightFull
