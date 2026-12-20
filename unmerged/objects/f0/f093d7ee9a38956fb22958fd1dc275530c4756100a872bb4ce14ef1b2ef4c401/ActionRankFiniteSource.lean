import Q484.HeightFull.ActionRankDescent
import Q484.HeightFull.ActionRankSigmaFinite
import Q484.HeightFull.ActionRankBinaryFP
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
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

theorem actionRankFiniteSource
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
    (spread : ∀ (c : schemeTorus K (PairIndex I) ⟶ G) (ker : IsPullback c (lineBase _) arrow 1),
      IsIso (pullback.lift c (lineBase _) ker.w) →
      QuasiCompact (schemeTorus K (PairIndex I)).hom →
      LocallyOfFinitePresentation (schemeTorus K (PairIndex I)).hom →
      QuasiSeparated (schemeTorus K (PairIndex I)).hom →
      (let p := pullback.snd arrow.left (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ (∏ᶜ fun _ : I => B)).left
       QuasiCompact p ∧ LocallyOfFinitePresentation p ∧ QuasiSeparated p) →
      (QuasiCompact (∏ᶜ fun _ : I => B).hom ∧ LocallyOfFinitePresentation (∏ᶜ fun _ : I => B).hom ∧
       QuasiSeparated (∏ᶜ fun _ : I => B).hom ∧ IsSeparated (∏ᶜ fun _ : I => B).hom) →
      IsMonHom arrow → IsSeparated G.hom → QuasiCompact G.hom →
      LocallyOfFinitePresentation G.hom → QuasiSeparated G.hom →
      (∀ (J : Type) [Finite J], QuasiCompact (∏ᶜ fun _ : J => G).hom ∧
        LocallyOfFinitePresentation (∏ᶜ fun _ : J => G).hom ∧
        QuasiSeparated (∏ᶜ fun _ : J => G).hom) →
      (QuasiCompact (G ⊗ G).hom ∧ LocallyOfFinitePresentation (G ⊗ G).hom ∧
       QuasiSeparated (G ⊗ G).hom ∧ IsSeparated (G ⊗ G).hom) →
      ((QuasiCompact ((G ⊗ G) ⊗ G).hom ∧ LocallyOfFinitePresentation ((G ⊗ G) ⊗ G).hom ∧
        QuasiSeparated ((G ⊗ G) ⊗ G).hom ∧ IsSeparated ((G ⊗ G) ⊗ G).hom) ∧
       (QuasiCompact (G ⊗ (G ⊗ G)).hom ∧ LocallyOfFinitePresentation (G ⊗ (G ⊗ G)).hom ∧
        QuasiSeparated (G ⊗ (G ⊗ G)).hom ∧ IsSeparated (G ⊗ (G ⊗ G)).hom)) →
      ∀ (n : ℕ) (U : Fin n → (∏ᶜ (fun _ : I => B)).left.Opens),
        Surjective (Sigma.desc (fun i => (U i).ι)) →
        (let a := Sigma.desc (fun i => (U i).ι) ≫ (∏ᶜ fun _ : I => B).hom
         QuasiCompact a ∧ LocallyOfFinitePresentation a ∧ QuasiSeparated a) →
        (∀ i, QuasiCompact ((U i).ι ≫ (∏ᶜ fun _ : I => B).hom) ∧
          LocallyOfFinitePresentation ((U i).ι ≫ (∏ᶜ fun _ : I => B).hom) ∧
          QuasiSeparated ((U i).ι ≫ (∏ᶜ fun _ : I => B).hom)) →
        (∀ i, ∃ s : (U i).toScheme ⟶ G.left, s ≫ arrow.left = (U i).ι) →
        ActionRankDescent G B arrow c n) :
    ActionRankOutside f arrow v sq identify (fun j => (models j).inc) := by
  refine actionRankDescent f arrow v sq models identify ?_
  intro c ker ki tq tf ts kfp bfp hom sep qc fp qs n U sur dom sections
  have ft : LocallyOfFiniteType G.hom := LocallyOfFinitePresentation.iff_locallyOfFiniteType.mp fp
  exact spread c ker ki tq tf ts kfp bfp hom sep qc fp qs (fun J _ => actionRankProductsFP G J)
    (actionRankBinaryFP G G) (actionRankTripleFP G) n U sur (actionRankSigmaFinite I C U) dom sections

#print axioms actionRankFiniteSource
end Q484.HeightFull
