import Q484.HeightFull.ActionRankLocalizeBase
import Q484.HeightFull.ActionRankLimit
import Q484.HeightFull.ActionRankStandard
import Q484.HeightFull.ActionRankStageCover
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
namespace Q484.HeightFull
open Q484.Height Q484.Geometry Q484.Readout Q484.Division Q484.Height.IntegralTorus Filter
open Q484.Projection.ProjectiveChart IsLocalRing
set_option maxHeartbeats 4500000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false

open Q484.JointCrystal


/-- A single common stage, with the chosen base arrow. -/
def ActionRankLocalStage {K I J : Type} [Field K] [NumberField K] [Finite I] [Finite J]
    (G B₀ : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G]
    [GrpObj B₀] [IsCommMonObj B₀] (arrow : G ⟶ (∏ᶜ fun _ : I => B₀))
    (c : schemeTorus K J ⟶ G) {R₀ : Type} [CommRing R₀] (Z : Over (Spec (.of R₀)))
    {n : ℕ} (V : Fin n → Z.left.Opens) {R : Type} [CommRing R] [Algebra R K]
    (base : R₀ →+* R) : Prop :=
  ∀ P : Prop, (∀ (X Y : Over (Spec (.of R))) [GrpObj X] [IsCommMonObj X]
    [GrpObj Y] [IsCommMonObj Y] [IsProper Y.hom] [Smooth Y.hom] [GeometricallyConnected Y.hom]
    [LocallyOfFiniteType X.hom]
    (π : X ⟶ (∏ᶜ fun _ : I => Y))
    (b : (∏ᶜ fun _ : I => Y).left ⟶ Z.left)
    (hover : b ≫ Z.hom = (∏ᶜ fun _ : I => Y).hom ≫ Spec.map (CommRingCat.ofHom base))
    (lift : ∀ j, (b ⁻¹ᵁ V j).toScheme ⟶ X.left)
    (sections : ∀ j, lift j ≫ π.left = (b ⁻¹ᵁ V j).ι)
    (incl : schemeTorus R J ⟶ X)
    (e₀ : G ≅ (Over.pullback (goodOpenSpec R K)).obj X) [IsMonHom e₀.hom]
    (d₀ : B₀ ≅ (Over.pullback (goodOpenSpec R K)).obj Y) [IsMonHom d₀.hom]
    (hproj : ∀ j, (arrow ≫ Pi.π (fun _ : I => B₀) j) ≫ d₀.hom = e₀.hom ≫
      (Over.pullback (goodOpenSpec R K)).map (π ≫ Pi.π (fun _ : I => Y) j))
    (htor : c ≫ e₀.hom = torusLift R K J ≫ (Over.pullback (goodOpenSpec R K)).map incl)
    (sep : IsSeparated X.hom) (flat : Flat X.hom)
    (kernel : letI := actionRankPi I Y
              ∀ h : incl ≫ π = lineBase _ ≫ (1 : Over.mk (𝟙 _) ⟶ (∏ᶜ fun _ : I => Y)),
              IsIso (pullback.lift incl (lineBase _) h)), P) → P

def ActionRankLocalizeInput (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (I J : Type) [Finite I] [Finite J] (B₀ : Over (Spec (.of K))) [GrpObj B₀] [IsCommMonObj B₀]
    (G : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G]
    [GrpObj (∏ᶜ fun _ : I => B₀)] [∀ i, IsMonHom (Pi.π (fun _ : I => B₀) i)]
    (arrow : G ⟶ (∏ᶜ fun _ : I => B₀))
    (c : schemeTorus K J ⟶ G) (ker : IsPullback c (lineBase _) arrow 1),
      IsIso (pullback.lift c (lineBase _) ker.w) →
      QuasiCompact (schemeTorus K J).hom →
      LocallyOfFinitePresentation (schemeTorus K J).hom →
      QuasiSeparated (schemeTorus K J).hom →
      (let p := pullback.snd arrow.left (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ (∏ᶜ fun _ : I => B₀)).left
       QuasiCompact p ∧ LocallyOfFinitePresentation p ∧ QuasiSeparated p) →
      (QuasiCompact (∏ᶜ fun _ : I => B₀).hom ∧ LocallyOfFinitePresentation (∏ᶜ fun _ : I => B₀).hom ∧
       QuasiSeparated (∏ᶜ fun _ : I => B₀).hom ∧ IsSeparated (∏ᶜ fun _ : I => B₀).hom) →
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
      ∀ (n : ℕ) (U : Fin n → (∏ᶜ (fun _ : I => B₀)).left.Opens),
        (let a := Sigma.desc (fun i => (U i).ι) ≫ (∏ᶜ fun _ : I => B₀).hom
         QuasiCompact a ∧ LocallyOfFinitePresentation a ∧ QuasiSeparated a) →
        (∀ i, QuasiCompact ((U i).ι ≫ (∏ᶜ fun _ : I => B₀).hom) ∧
          LocallyOfFinitePresentation ((U i).ι ≫ (∏ᶜ fun _ : I => B₀).hom) ∧
          QuasiSeparated ((U i).ι ≫ (∏ᶜ fun _ : I => B₀).hom)) →
        (∀ i, ∃ s : (U i).toScheme ⟶ G.left, s ≫ arrow.left = (U i).ι) →
        ∀ (a : 𝓞 K) (_ : a ≠ 0)
          (R₀ : Type) [CommRing R₀] [Algebra (𝓞 K) R₀]
          [IsLocalization.Away a R₀] [Algebra R₀ K]
          (_ : ∀ x : 𝓞 K, algebraMap R₀ K (algebraMap (𝓞 K) R₀ x) = (x : K))
          (Y : Over (Spec (.of R₀))) [GrpObj Y] [IsCommMonObj Y]
          [IsProper Y.hom] [Smooth Y.hom] [GeometricallyConnected Y.hom]
          (d : B₀ ≅ (Over.pullback (goodOpenSpec R₀ K)).obj Y)
          [IsMonHom d.hom]
          (w : (∏ᶜ fun _ : I => B₀) ≅ (Over.pullback (goodOpenSpec R₀ K)).obj (∏ᶜ fun _ : I => Y))
          (_ : ∀ i, w.hom ≫ (Over.pullback (goodOpenSpec R₀ K)).map (Pi.π (fun _ : I => Y) i) =
            Pi.π (fun _ : I => B₀) i ≫ d.hom)
          (V : Fin n → (∏ᶜ fun _ : I => Y).left.Opens)
          (_ : ∀ i, (pullback.fst (∏ᶜ fun _ : I => Y).hom (goodOpenSpec R₀ K)) ⁻¹ᵁ V i =
            w.inv.left ⁻¹ᵁ U i)

          (i : actionRankIndex K) (f : R₀ →+* actionRankRing i),
          (actionRankIn i).comp f = algebraMap R₀ K →
          Nonempty (IsLimit (actionRankCone K)) →
          (∀ i, IsAffine ((actionRankDiagram K).obj i)) →
          (∀ i j (p : i ⟶ j), IsAffineHom ((actionRankDiagram K).map p)) →
          ∃ j : actionRankIndex K, ∃ hj : i ≤ j,
            letI : Algebra (actionRankRing j) K := (actionRankIn j).toAlgebra
            ActionRankLocalStage G B₀ arrow c (∏ᶜ fun _ : I => Y) V ((actionRankTransition hj).comp f)

theorem actionRankLocalizeLimit {K : Type} [Field K] [NumberField K]
    (refs : ActionRankLocalizeInput K) : ActionRankLimit K := by
  intro I J fi fj B gb cb G gx cx gp hp arrow c ker ki tq tf ts kfp bfp hom sep qc fp qs
  intro powers binary triple n U sigma dom sections a ha R₀ r₀ alg₀ loc₀ ext₀ hu₀
  intro Y₀ gy₀ cy₀ proper₀ smooth₀ conn₀ d hd w hw V hV t ht
  obtain ⟨i,f,hf,_,tail⟩ := actionRankLocalizeTail a ha hu₀ t ht
  obtain ⟨lim,aff,maps⟩ := actionRankLimitSystem K
  obtain ⟨j,hj,stage⟩ := refs I J B G arrow c ker ki tq tf ts kfp bfp hom sep qc fp qs
    powers binary triple n U sigma dom sections a ha R₀ hu₀ Y₀ d w hw V hV i f hf lim aff maps
  letI : Algebra (actionRankRing j) K := (actionRankIn j).toAlgebra
  intro P done
  apply stage P
  intro X Y gx' cx' gy cy proper smooth conn ft π b hover lift hsec incl e₀ he d₀ hd₀ hproj htor hsep flat kernel
  refine done Unit (pure ()) (fun _ => actionRankDen j) (fun _ => actionRankDen_ne j)
    (fun _ => actionRankRing j) (fun _ => actionRankIn_base j) (fun _ => X) (fun _ => Y)
    (fun _ => π) (fun _ => b) (fun _ => (actionRankTransition hj).comp f)
    (fun _ => (tail j hj).2) (fun _ => hover) (fun _ => lift) (fun _ => hsec)
    (fun _ => incl) (fun _ => e₀) (fun _ => d₀) (fun _ => hproj) (fun _ => htor) ?_ ?_ ?_
  · exact Filter.Eventually.of_forall (fun _ => hsep)
  · exact Filter.Eventually.of_forall (fun _ => flat)
  · exact Filter.Eventually.of_forall (fun _ => kernel)

#print axioms actionRankLocalizeLimit
end Q484.HeightFull
