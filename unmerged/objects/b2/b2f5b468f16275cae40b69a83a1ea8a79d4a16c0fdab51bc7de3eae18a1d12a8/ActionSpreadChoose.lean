import Q484.HeightFull.ActionSpreadStage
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


open Filter
theorem actionSpreadChoose [Finite I]
    (P : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (toricMap : (J → Additive Ωˣ) →+ fieldRows G Ω)
    (p : fieldRows G Ω →+ (I → fieldRows B Ω))
    (c : schemeTorus K J ⟶ G) (a : I → (G ⟶ B))
    (hi : ∀ z, (toricMap z).toMul = unitPoint K Ω J z ≫ c)
    (hp : ∀ x s, (p x s).toMul = x.toMul ≫ a s)

    {D : Type} (l : Filter D) [NeBot l]
    (s : D → 𝓞 K) (hs : ∀ d, s d ≠ 0)
    (A : D → Type) [∀ d, CommRing (A d)] [∀ d, Algebra (𝓞 K) (A d)]
    [∀ d, IsLocalization.Away (s d) (A d)] [∀ d, Algebra (A d) K]
    (hu : ∀ d (x : 𝓞 K), algebraMap (A d) K (algebraMap (𝓞 K) (A d) x) = (x : K))
    (X Y Z : ∀ d, Over (Spec (.of (A d)))) [∀ d, GrpObj (X d)] [∀ d, IsCommMonObj (X d)]
    [∀ d, GrpObj (Y d)] [∀ d, IsCommMonObj (Y d)] [∀ d, GrpObj (Z d)] [∀ d, IsCommMonObj (Z d)]
    [∀ d, IsSeparated (Y d).hom] [∀ d, LocallyOfFiniteType (X d).hom]
    (π : ∀ d, X d ⟶ Z d) (pr : ∀ d, I → (Z d ⟶ Y d))
    (n : ℕ) (V : D → Fin n → Scheme) (emb : ∀ d j, V d j ⟶ (Z d).left)
    (lift : ∀ d j, V d j ⟶ (X d).left) (incl : ∀ d, schemeTorus (A d) J ⟶ X d)
    (e : ∀ d, G ≅ (Over.pullback (goodOpenSpec (A d) K)).obj (X d)) [∀ d, IsMonHom (e d).hom]
    (f : ∀ d, B ≅ (Over.pullback (goodOpenSpec (A d) K)).obj (Y d)) [∀ d, IsMonHom (f d).hom]
    (hproj : ∀ d j, a j ≫ (f d).hom = (e d).hom ≫
      (Over.pullback (goodOpenSpec (A d) K)).map (π d ≫ pr d j))
    (htor : ∀ d, c ≫ (e d).hom = torusLift (A d) K J ≫
      (Over.pullback (goodOpenSpec (A d) K)).map (incl d))
    (finite : ∀ d (N : ℕ), N ≠ 0 → IsFinite (modelMultiply (Y d) N).left)
    (etale : ∀ d (N : ℕ), N ≠ 0 →
      Etale (modelMultiply ((Over.pullback (invertMultiply (A d) N)).obj (Y d)) N).left)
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
    ∃ T : Finset ℕ, ∀ N, HasModelsOutside G B N P toricMap p T := by
  obtain ⟨d,hsep,hm,hpr,hprod,hop,hcov,hsec,hz,hk⟩ := (sep.and (hom.and
    ((eventually_all.mpr projections).and (product.and ((eventually_all.mpr opens).and
      (cover.and ((eventually_all.mpr sec).and (zero.and kernel)))))))).exists
  letI := hk hz
  exact actionSpreadStage G B P toricMap p c a hi hp (s d) (hs d) (hu d) (π d) (pr d)
    n (V d) (emb d) hcov (lift d) hsec (incl d) hz (finite d) (etale d) (e d) (f d) (hproj d) (htor d)
#print axioms actionSpreadChoose
end Q484.Height
