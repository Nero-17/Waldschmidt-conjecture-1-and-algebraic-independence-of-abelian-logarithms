import Q484.HeightFull.ActionRankKernelFinite
import Q484.HeightFull.ActionRankBase
import Q484.HeightFull.ActionRankZero
import Q484.HeightFull.ActionRankHom
import Q484.HeightFull.ActionRankTorus
import Q484.HeightFull.ActionRankOpenCover
import Q484.HeightFull.ActionRankProduct
import Q484.HeightFull.ActionRankMilneGeneric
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
def ActionRankDescent (G B₀ : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G]
    [GrpObj B₀] [IsCommMonObj B₀] (arrow : G ⟶ (∏ᶜ fun _ : I => B₀))
    (c : schemeTorus K (PairIndex I) ⟶ G) (n : ℕ) : Prop :=
  ∀ P : Prop, (∀ (D : Type) (l : Filter D) [NeBot l]
    (s : D → 𝓞 K) (hs : ∀ d, s d ≠ 0)
    (R : D → Type) [∀ d, CommRing (R d)] [∀ d, Algebra (𝓞 K) (R d)]
    [∀ d, IsLocalization.Away (s d) (R d)] [∀ d, Algebra (R d) K]
    (hu : ∀ d (x : 𝓞 K), algebraMap (R d) K (algebraMap (𝓞 K) (R d) x) = (x : K))
    (X Y : ∀ d, Over (Spec (.of (R d)))) [∀ d, GrpObj (X d)] [∀ d, IsCommMonObj (X d)]
    [∀ d, GrpObj (Y d)] [∀ d, IsCommMonObj (Y d)]
    [∀ d, IsSeparated (Y d).hom] [∀ d, LocallyOfFiniteType (X d).hom]
    (π : ∀ d, X d ⟶ (∏ᶜ fun _ : I => Y d))
    (V : D → Fin n → Scheme)
    (lift : ∀ d j, V d j ⟶ (X d).left) (incl : ∀ d, schemeTorus (R d) (PairIndex I) ⟶ X d)
    (e₀ : ∀ d, G ≅ (Over.pullback (goodOpenSpec (R d) K)).obj (X d)) [∀ d, IsMonHom (e₀ d).hom]
    (d₀ : ∀ d, B₀ ≅ (Over.pullback (goodOpenSpec (R d) K)).obj (Y d)) [∀ d, IsMonHom (d₀ d).hom]
    (hproj : ∀ d j, (arrow ≫ Pi.π (fun _ : I => B₀) j) ≫ (d₀ d).hom = (e₀ d).hom ≫
      (Over.pullback (goodOpenSpec (R d) K)).map (π d ≫ Pi.π (fun _ : I => Y d) j))
    (htor : ∀ d, c ≫ (e₀ d).hom = torusLift (R d) K (PairIndex I) ≫
      (Over.pullback (goodOpenSpec (R d) K)).map (incl d))
    (finite : ∀ d (N : ℕ), N ≠ 0 → IsFinite (modelMultiply (Y d) N).left)
    (etale : ∀ d (N : ℕ), N ≠ 0 →
      Etale (modelMultiply ((Over.pullback (invertMultiply (R d) N)).obj (Y d)) N).left)
    (sep : ∀ᶠ d in l, IsSeparated (X d).hom)
    (one : ∀ j : I, ∀ᶠ d in l,
      (1 : 𝟙_ (Over (Spec (.of (R d)))) ⟶ X d) ≫ (π d ≫ Pi.π (fun _ : I => Y d) j) = 1)
    (mul : ∀ j : I, ∀ᶠ d in l,
      (fst (X d) (X d) * snd (X d) (X d)) ≫ (π d ≫ Pi.π (fun _ : I => Y d) j) =
      (fst (X d) (X d) ≫ (π d ≫ Pi.π (fun _ : I => Y d) j)) *
      (snd (X d) (X d) ≫ (π d ≫ Pi.π (fun _ : I => Y d) j)))
    (opens : ∀ j, ∀ᶠ d in l, IsOpenImmersion (lift d j ≫ (π d).left))
    (cover : ∀ᶠ d in l, Surjective (Sigma.desc (fun j => lift d j ≫ (π d).left)))
    (zero : ∀ j : I, ∀ᶠ d in l, incl d ≫ (π d ≫ Pi.π (fun _ : I => Y d) j) = lineBase _ ≫ (1 : Over.mk (𝟙 _) ⟶ Y d))
    (kernel : ∀ᶠ d in l, letI := actionRankPi I (Y d); ∀ h : incl d ≫ π d = lineBase _ ≫ (1 : Over.mk (𝟙 _) ⟶ (∏ᶜ fun _ : I => Y d)),
       IsIso (pullback.lift (incl d) (lineBase _) h)), P) → P

theorem actionRankDescent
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
      ∀ (n : ℕ) (U : Fin n → (∏ᶜ (fun _ : I => B)).left.Opens),
        Surjective (Sigma.desc (fun i => (U i).ι)) →
        (∀ i, QuasiCompact ((U i).ι ≫ (∏ᶜ fun _ : I => B).hom) ∧
          LocallyOfFinitePresentation ((U i).ι ≫ (∏ᶜ fun _ : I => B).hom) ∧
          QuasiSeparated ((U i).ι ≫ (∏ᶜ fun _ : I => B).hom)) →
        (∀ i, ∃ s : (U i).toScheme ⟶ G.left, s ≫ arrow.left = (U i).ι) →
        ActionRankDescent G B arrow c n) :
    ActionRankOutside f arrow v sq identify (fun j => (models j).inc) := by
  obtain ⟨hom,sep,_,qc,fp,qs,c,ker,hc,n,U,cover,dom,sections⟩ :=
    actionRankMilneGeneric f arrow v sq models
  obtain ⟨tq,tf,ts⟩ := actionRankTorus K (PairIndex I)
  have sur : Surjective (Sigma.desc (fun i => (U i).ι)) := by
    apply (actionRankSigmaCover _).mpr
    intro y
    obtain ⟨i,h⟩ := cover y
    exact ⟨i,⟨y,h⟩,rfl⟩
  apply spread c ker (actionRankTorusIso ker).1 tq tf ts (actionRankKernelFinite ker) (actionRankBase I C) hom sep qc fp qs n U sur dom sections
  intro D l hl s hs R ring alg loc ext hu X Y gx cx gy cy sy ft π V lift incl e₀ he d₀ hd
  intro hproj htor finite etale hsep hone hmul opens hcover zero kernel
  exact actionRankOpenCover f arrow v sq models identify c ker.w hc l s hs R hu X Y π n V lift
    incl e₀ d₀ hproj htor finite etale hsep (actionRankHom l X Y π hone hmul) opens hcover (actionRankZero l X Y π incl zero) kernel

#print axioms actionRankDescent
end Q484.HeightFull
