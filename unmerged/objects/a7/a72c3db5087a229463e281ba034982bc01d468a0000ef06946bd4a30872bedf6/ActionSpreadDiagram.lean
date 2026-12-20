import Q484.HeightFull.ActionSpreadUniform
import Q484.HeightFull.ActionSpreadSections
import Q484.HeightFull.LineKernel
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits NumberField IsLocalRing
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open Q484.Geometry Q484.Readout Q484.Division IntegralTorus
set_option maxHeartbeats 8000000
set_option maxRecDepth 7000
set_option backward.isDefEq.respectTransparency false

variable {R I J K Ω : Type} [CommRing R] [Field K] [NumberField K]
  [Field Ω] [Algebra K Ω] [Finite J]
  (G B : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]

theorem actionSpreadDiagram
    (P : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (toricMap : (J → Additive Ωˣ) →+ fieldRows G Ω)
    (p : fieldRows G Ω →+ (I → fieldRows B Ω))
    (c : schemeTorus K J ⟶ G) (a : I → (G ⟶ B))
    (hi : ∀ z, (toricMap z).toMul = unitPoint K Ω J z ≫ c)
    (hp : ∀ x s, (p x s).toMul = x.toMul ≫ a s)
    (s : 𝓞 K) (hs : s ≠ 0) [Algebra (𝓞 K) R] [IsLocalization.Away s R]

    [Algebra R K] (hu : ∀ x : 𝓞 K, algebraMap R K (algebraMap (𝓞 K) R x) = (x : K))
    {X Y Z : Over (Spec (.of R))} [GrpObj X] [IsCommMonObj X]
    [GrpObj Y] [IsCommMonObj Y] [GrpObj Z] [IsCommMonObj Z] [IsSeparated Y.hom] [IsSeparated X.hom]
    (π : X ⟶ Z) [IsMonHom π] (pr : I → (Z ⟶ Y)) [∀ s, IsMonHom (pr s)]

    [Finite I] (prodIso : Z ≅ ∏ᶜ fun _ : I => Y)
    (prEq : ∀ j, prodIso.hom ≫ Pi.π (fun _ : I => Y) j = pr j)
    (n : ℕ) (V : Fin n → Scheme) (emb : ∀ j, V j ⟶ Z.left)
    [∀ j, IsOpenImmersion (emb j)] (cover : ∀ y : Z.left, ∃ j, y ∈ Set.range (emb j))
    (lift : ∀ j, V j ⟶ X.left) (liftEq : ∀ j, lift j ≫ π.left = emb j)
    (incl : schemeTorus R J ⟶ X)
    (kernelIso : schemeTorus R J ≅ pullback π (1 : Over.mk (𝟙 _) ⟶ Z))
    (inclEq : kernelIso.hom ≫ pullback.fst _ _ = incl)
    [LocallyOfFiniteType X.hom]
    (finite : ∀ N : ℕ, N ≠ 0 → IsFinite (modelMultiply Y N).left)
    (etale : ∀ N : ℕ, N ≠ 0 →
      Etale (modelMultiply ((Over.pullback (invertMultiply R N)).obj Y) N).left)
    (e₀ : G ≅ (Over.pullback (goodOpenSpec R K)).obj X) [IsMonHom e₀.hom]
    (d₀ : B ≅ (Over.pullback (goodOpenSpec R K)).obj Y) [IsMonHom d₀.hom]
    (hproj : ∀ j, a j ≫ d₀.hom = e₀.hom ≫ (Over.pullback (goodOpenSpec R K)).map (π ≫ pr j))
    (htor : c ≫ e₀.hom = torusLift R K J ≫ (Over.pullback (goodOpenSpec R K)).map incl) :
    ∃ T : Finset ℕ, ∀ N, HasModelsOutside G B N P toricMap p T := by


  have sq : IsPullback incl (lineBase _) π 1 := by
    refine IsPullback.of_iso_pullback ⟨?_⟩ kernelIso inclEq (lineBase_unique _ _)
    rw [← inclEq,Category.assoc,pullback.condition,← Category.assoc,
      lineBase_unique (kernelIso.hom ≫ pullback.snd _ _) (lineBase _)]
  have fan : Nonempty (IsLimit (Fan.mk (f := fun _ : I => Y) Z pr)) := by
    rw [← funext prEq]
    exact ⟨goodLineFanIso prodIso⟩
  obtain ⟨hfan⟩ := fan
  have sections := Q484.HeightFull.actionSpreadSectionsOpen π V emb cover (fun j => ⟨lift j,liftEq j⟩)
  exact actionSpreadUniform G B P toricMap p c a hi hp s hs hu π pr hfan sections incl
    (lineBase _) sq finite etale e₀ d₀ hproj htor
#print axioms actionSpreadDiagram
end Q484.Height
