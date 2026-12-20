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

/-- Milne AVs, Remark 20.9, restricted to a nonempty principal open. -/
def ActionRankMilneExtension (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (C : AbelianVariety K) (P : Prop), (∀
    (a : 𝓞 K) (_ : a ≠ 0)
    (R : Type) [CommRing R] [Algebra (𝓞 K) R]
    [IsLocalization.Away a R] [Algebra R K]
    (_ : ∀ x : 𝓞 K, algebraMap R K (algebraMap (𝓞 K) R x) = (x : K))
    (Y : Over (Spec (.of R))) [GrpObj Y] [IsCommMonObj Y]
    [IsProper Y.hom] [Smooth Y.hom] [GeometricallyConnected Y.hom]
    (d : C.variety ≅ (Over.pullback (goodOpenSpec R K)).obj Y)
    [IsMonHom d.hom], P) → P

def ActionRankChartStages {K I J : Type} [Field K] [NumberField K] [Finite I] [Finite J]
    (G B₀ : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G]
    [GrpObj B₀] [IsCommMonObj B₀] (arrow : G ⟶ (∏ᶜ fun _ : I => B₀))
    (c : schemeTorus K J ⟶ G) {R₀ : Type} [CommRing R₀] (Z : Over (Spec (.of R₀)))
    {n : ℕ} (V : Fin n → Z.left.Opens) (t : R₀) : Prop :=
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
    (b : ∀ d, (∏ᶜ fun _ : I => Y d).left ⟶ Z.left)
    (base : ∀ d, R₀ →+* R d)
    (unit : ∀ d, IsUnit (base d t))
    (hover : ∀ d, b d ≫ Z.hom = (∏ᶜ fun _ : I => Y d).hom ≫ Spec.map (CommRingCat.ofHom (base d)))
    (lift : ∀ d j, (b d ⁻¹ᵁ V j).toScheme ⟶ (X d).left)
    (sections : ∀ d j, lift d j ≫ (π d).left = (b d ⁻¹ᵁ V j).ι)
    (incl : ∀ d, schemeTorus (R d) J ⟶ X d)
    (e₀ : ∀ d, G ≅ (Over.pullback (goodOpenSpec (R d) K)).obj (X d)) [∀ d, IsMonHom (e₀ d).hom]
    (d₀ : ∀ d, B₀ ≅ (Over.pullback (goodOpenSpec (R d) K)).obj (Y d)) [∀ d, IsMonHom (d₀ d).hom]
    (hproj : ∀ d j, (arrow ≫ Pi.π (fun _ : I => B₀) j) ≫ (d₀ d).hom = (e₀ d).hom ≫
      (Over.pullback (goodOpenSpec (R d) K)).map (π d ≫ Pi.π (fun _ : I => Y d) j))
    (htor : ∀ d, c ≫ (e₀ d).hom = torusLift (R d) K J ≫
      (Over.pullback (goodOpenSpec (R d) K)).map (incl d))
    (sep : ∀ᶠ d in l, IsSeparated (X d).hom)
    (flat : ∀ᶠ d in l, Flat (X d).hom)
    (kernel : ∀ᶠ d in l, letI := actionRankPi I (Y d); ∀ h : incl d ≫ π d = lineBase _ ≫ (1 : Over.mk (𝟙 _) ⟶ (∏ᶜ fun _ : I => Y d)),
       IsIso (pullback.lift (incl d) (lineBase _) h)), P) → P

/-- A finite family of chosen generic arrows with prescribed domains,
over a fixed initial integral model. Only their extension and the stability
of separation, flatness and the kernel comparison remain. -/
def ActionRankLimit (K : Type) [Field K] [NumberField K] : Prop :=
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
          (t : R₀), t ≠ 0 → ActionRankChartStages G B₀ arrow c (∏ᶜ fun _ : I => Y) V t

end Q484.HeightFull
