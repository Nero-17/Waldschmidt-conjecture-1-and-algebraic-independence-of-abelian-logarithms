import Q484.HeightFull.ActionRankOutside
import Q484.HeightFull.ActionSpreadChoose
import Q484.HeightFull.ActionGround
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


open Q484.JointCrystal
theorem actionRankSpread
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
    (c : schemeTorus K (PairIndex I) ⟶ G)
    (hk : c ≫ arrow = lineBase _ ≫ 1)
    (hc : ∀ j, c ≫ v ≫ Pi.π S j = torusProjection K (PairIndex I) j ≫ (models j).inc)
    {D : Type} (l : Filter D) [NeBot l]
    (s : D → 𝓞 K) (hs : ∀ d, s d ≠ 0)
    (R : D → Type) [∀ d, CommRing (R d)] [∀ d, Algebra (𝓞 K) (R d)]
    [∀ d, IsLocalization.Away (s d) (R d)] [∀ d, Algebra (R d) K]
    (hu : ∀ d (x : 𝓞 K), algebraMap (R d) K (algebraMap (𝓞 K) (R d) x) = (x : K))
    (X Y Z : ∀ d, Over (Spec (.of (R d)))) [∀ d, GrpObj (X d)] [∀ d, IsCommMonObj (X d)]
    [∀ d, GrpObj (Y d)] [∀ d, IsCommMonObj (Y d)] [∀ d, GrpObj (Z d)] [∀ d, IsCommMonObj (Z d)]
    [∀ d, IsSeparated (Y d).hom] [∀ d, LocallyOfFiniteType (X d).hom]
    (π : ∀ d, X d ⟶ Z d) (pr : ∀ d, I → (Z d ⟶ Y d))
    (n : ℕ) (V : D → Fin n → Scheme) (emb : ∀ d j, V d j ⟶ (Z d).left)
    (lift : ∀ d j, V d j ⟶ (X d).left) (incl : ∀ d, schemeTorus (R d) (PairIndex I) ⟶ X d)
    (e₀ : ∀ d, G ≅ (Over.pullback (goodOpenSpec (R d) K)).obj (X d)) [∀ d, IsMonHom (e₀ d).hom]
    (d₀ : ∀ d, B ≅ (Over.pullback (goodOpenSpec (R d) K)).obj (Y d)) [∀ d, IsMonHom (d₀ d).hom]
    (hproj : ∀ d j, (arrow ≫ Pi.π (fun _ : I => B) j) ≫ (d₀ d).hom = (e₀ d).hom ≫
      (Over.pullback (goodOpenSpec (R d) K)).map (π d ≫ pr d j))
    (htor : ∀ d, c ≫ (e₀ d).hom = torusLift (R d) K (PairIndex I) ≫
      (Over.pullback (goodOpenSpec (R d) K)).map (incl d))
    (finite : ∀ d (N : ℕ), N ≠ 0 → IsFinite (modelMultiply (Y d) N).left)
    (etale : ∀ d (N : ℕ), N ≠ 0 →
      Etale (modelMultiply ((Over.pullback (invertMultiply (R d) N)).obj (Y d)) N).left)
    (sep : ∀ᶠ d in l, IsSeparated (X d).hom)
    (hom : ∀ᶠ d in l, IsMonHom (π d))
    (projections : ∀ j, ∀ᶠ d in l, IsMonHom (pr d j))
    (product : ∀ᶠ d in l, IsIso (Pi.lift (f:=fun _ : I => Y d) (pr d)))
    (opens : ∀ j, ∀ᶠ d in l, IsOpenImmersion (emb d j))
    (cover : ∀ᶠ d in l, ∀ y : (Z d).left, ∃ j, y ∈ Set.range (emb d j))
    (sec : ∀ j, ∀ᶠ d in l, lift d j ≫ (π d).left = emb d j)
    (zero : ∀ᶠ d in l, incl d ≫ π d = lineBase _ ≫ (1 : Over.mk (𝟙 _) ⟶ Z d))
    (kernel : ∀ᶠ d in l, ∀ h : incl d ≫ π d = lineBase _ ≫ (1 : Over.mk (𝟙 _) ⟶ Z d),
       IsIso (pullback.lift (incl d) (lineBase _) h)) :
    ActionRankOutside f arrow v sq identify (fun j => (models j).inc) := by
  intro P incMap hex hi π₀ φ axis p₀
  let out : fieldRows G L →+ (I → fieldRows B L) := AddMonoidHom.pi fun j =>
    mapFieldPoints (arrow ≫ Pi.π (fun _ : I => B) j)
  obtain ⟨_,_,_,_,hout,c',ker,hc',ht,hp,_⟩ :=
    actionGround f arrow v sq models identify incMap hi hex
  have eq : c' = c := by
    apply sq.hom_ext (ker.w.trans hk.symm)
    apply Pi.hom_ext
    intro j
    rw [Category.assoc,Category.assoc,hc',hc]
  subst c'
  obtain ⟨T,good⟩ := actionSpreadChoose G B P axis out c
    (fun j => arrow ≫ Pi.π (fun _ : I => B) j) ht hp l s hs R hu X Y Z π pr n V emb lift
    incl e₀ d₀ hproj htor finite etale sep hom projections product opens cover sec zero kernel
  refine ⟨T,?_⟩
  intro p' h
  have he : p' = out := AddMonoidHom.ext fun y => funext fun j =>
    identify.injective ((h y j).trans (hout y j).symm)
  rw [he]
  exact good

#print axioms actionRankSpread
end Q484.HeightFull
