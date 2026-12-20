import Q484.HeightFull.ActionRankFlat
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
/-- Milne AVs, Prop. 20.7, applied on a noetherian affine base and its N-invertible open. -/
def ActionRankMultiplication : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsDomain R]
    (Y : Over (Spec (.of R))) [GrpObj Y] [IsCommMonObj Y]
    [IsProper Y.hom] [Smooth Y.hom] [GeometricallyConnected Y.hom]
    (N : ℕ), N ≠ 0 → IsFinite (modelMultiply Y N).left ∧
      Etale (modelMultiply ((Over.pullback (invertMultiply R N)).obj Y) N).left

/-- Finite diagram on localizations. The group over the base is the abelian scheme
of Milne AVs 20.9.  The arrows and their generic comparisons use Stacks 01ZM.
Only the five indicated properties of this fixed finite diagram are spread out. -/
def ActionRankStages {K I J : Type} [Field K] [NumberField K] [Finite I] [Finite J]
    (G B₀ : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G]
    [GrpObj B₀] [IsCommMonObj B₀] (arrow : G ⟶ (∏ᶜ fun _ : I => B₀))
    (c : schemeTorus K J ⟶ G) (n : ℕ) : Prop :=
  ∀ P : Prop, (∀ (D : Type) (l : Filter D) [NeBot l]
    (s : D → 𝓞 K) (hs : ∀ d, s d ≠ 0)
    (R : D → Type) [∀ d, CommRing (R d)] [∀ d, Algebra (𝓞 K) (R d)]
    [∀ d, IsLocalization.Away (s d) (R d)] [∀ d, Algebra (R d) K]
    (hu : ∀ d (x : 𝓞 K), algebraMap (R d) K (algebraMap (𝓞 K) (R d) x) = (x : K))
    (X Y : ∀ d, Over (Spec (.of (R d)))) [∀ d, GrpObj (X d)] [∀ d, IsCommMonObj (X d)]
    [∀ d, GrpObj (Y d)] [∀ d, IsCommMonObj (Y d)]
    [∀ d, IsProper (Y d).hom] [∀ d, Smooth (Y d).hom] [∀ d, GeometricallyConnected (Y d).hom]
     [∀ d, LocallyOfFiniteType (X d).hom]
    (π : ∀ d, X d ⟶ (∏ᶜ fun _ : I => Y d))
    (V : D → Fin n → Scheme)
    (lift : ∀ d j, V d j ⟶ (X d).left) (incl : ∀ d, schemeTorus (R d) J ⟶ X d)
    (e₀ : ∀ d, G ≅ (Over.pullback (goodOpenSpec (R d) K)).obj (X d)) [∀ d, IsMonHom (e₀ d).hom]
    (d₀ : ∀ d, B₀ ≅ (Over.pullback (goodOpenSpec (R d) K)).obj (Y d)) [∀ d, IsMonHom (d₀ d).hom]
    (hproj : ∀ d j, (arrow ≫ Pi.π (fun _ : I => B₀) j) ≫ (d₀ d).hom = (e₀ d).hom ≫
      (Over.pullback (goodOpenSpec (R d) K)).map (π d ≫ Pi.π (fun _ : I => Y d) j))
    (htor : ∀ d, c ≫ (e₀ d).hom = torusLift (R d) K J ≫
      (Over.pullback (goodOpenSpec (R d) K)).map (incl d))
    (sep : ∀ᶠ d in l, IsSeparated (X d).hom)
    (flat : ∀ᶠ d in l, Flat (X d).hom)
    (opens : ∀ j, ∀ᶠ d in l, IsOpenImmersion (lift d j ≫ (π d).left))
    (cover : ∀ᶠ d in l, Surjective (Sigma.desc (fun j => lift d j ≫ (π d).left)))
    (kernel : ∀ᶠ d in l, letI := actionRankPi I (Y d); ∀ h : incl d ≫ π d = lineBase _ ≫ (1 : Over.mk (𝟙 _) ⟶ (∏ᶜ fun _ : I => Y d)),
       IsIso (pullback.lift (incl d) (lineBase _) h)), P) → P

/-- The stages depend only on a finite diagram, independently of marks, labels,
division numbers, heights, choices of periods, fields of division, and points. -/
def ActionRankSpread (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (I J : Type) [Finite I] [Finite J] (C : AbelianVariety K)
    (G : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G]
    [GrpObj (∏ᶜ fun _ : I => C.variety)] [∀ i, IsMonHom (Pi.π (fun _ : I => C.variety) i)]
    (arrow : G ⟶ (∏ᶜ fun _ : I => C.variety))
    (c : schemeTorus K J ⟶ G) (ker : IsPullback c (lineBase _) arrow 1),
      IsIso (pullback.lift c (lineBase _) ker.w) →
      QuasiCompact (schemeTorus K J).hom →
      LocallyOfFinitePresentation (schemeTorus K J).hom →
      QuasiSeparated (schemeTorus K J).hom →
      (let p := pullback.snd arrow.left (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ (∏ᶜ fun _ : I => C.variety)).left
       QuasiCompact p ∧ LocallyOfFinitePresentation p ∧ QuasiSeparated p) →
      (QuasiCompact (∏ᶜ fun _ : I => C.variety).hom ∧ LocallyOfFinitePresentation (∏ᶜ fun _ : I => C.variety).hom ∧
       QuasiSeparated (∏ᶜ fun _ : I => C.variety).hom ∧ IsSeparated (∏ᶜ fun _ : I => C.variety).hom) →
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
      ∀ (n : ℕ) (U : Fin n → (∏ᶜ (fun _ : I => C.variety)).left.Opens),
        Surjective (Sigma.desc (fun i => (U i).ι)) →
        (let a := Sigma.desc (fun i => (U i).ι) ≫ (∏ᶜ fun _ : I => C.variety).hom
         QuasiCompact a ∧ LocallyOfFinitePresentation a ∧ QuasiSeparated a) →
        (∀ i, QuasiCompact ((U i).ι ≫ (∏ᶜ fun _ : I => C.variety).hom) ∧
          LocallyOfFinitePresentation ((U i).ι ≫ (∏ᶜ fun _ : I => C.variety).hom) ∧
          QuasiSeparated ((U i).ι ≫ (∏ᶜ fun _ : I => C.variety).hom)) →
        (∀ i, ∃ s : (U i).toScheme ⟶ G.left, s ≫ arrow.left = (U i).ι) →
        ActionRankStages G C.variety arrow c n

theorem actionRankStandard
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
    (extend : ActionRankSpread K) (multiply : ActionRankMultiplication) :
    ActionRankOutside f arrow v sq identify (fun j => (models j).inc) := by
  refine actionRankFlat f arrow v sq models identify ?_
  intro c ker ki tq tf ts kfp bfp hom sep qc fp qs powers binary triple n U sur sigma dom sections
  apply extend I (PairIndex I) C G arrow c ker ki tq tf ts kfp bfp hom sep qc fp qs powers binary triple n U sur sigma dom sections
  intro D l hl s hs R ring alg loc ext hu X Y gx cx gy cy proper smooth conn ft π V lift incl e₀ he d₀ hd
  intro hproj htor hsep flat opens hcover kernel P done
  have laws (d : D) (N : ℕ) (hn : N ≠ 0) :
      IsFinite (modelMultiply (Y d) N).left ∧
      Etale (modelMultiply ((Over.pullback (invertMultiply (R d) N)).obj (Y d)) N).left := by
    obtain ⟨noeth, domain, _⟩ := actionRankBaseRing (s d) (hs d) (R d) (hu d)
    exact multiply (R d) (Y d) N hn
  haveI : ∀ d, IsSeparated (Y d).hom := fun d => by infer_instance
  exact done D l s hs R hu X Y π V lift incl e₀ d₀ hproj htor
    (fun d N hn => (laws d N hn).1) (fun d N hn => (laws d N hn).2)
    hsep flat opens hcover kernel

#print axioms actionRankStandard
end Q484.HeightFull
