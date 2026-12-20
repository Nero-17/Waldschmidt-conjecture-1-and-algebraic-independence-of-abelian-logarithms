import Q484.HeightFull.ActionSpreadDiagram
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

theorem actionSpreadStage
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


    [Finite I] [IsIso (Pi.lift (f:=fun _ : I => Y) pr)]
    (n : ℕ) (V : Fin n → Scheme) (emb : ∀ j, V j ⟶ Z.left)
    [∀ j, IsOpenImmersion (emb j)] (cover : ∀ y : Z.left, ∃ j, y ∈ Set.range (emb j))
    (lift : ∀ j, V j ⟶ X.left) (liftEq : ∀ j, lift j ≫ π.left = emb j)
    (incl : schemeTorus R J ⟶ X)

    (kerEq : incl ≫ π = lineBase _ ≫ (1 : Over.mk (𝟙 _) ⟶ Z))
    [IsIso (pullback.lift incl (lineBase _) kerEq)]
    [LocallyOfFiniteType X.hom]
    (finite : ∀ N : ℕ, N ≠ 0 → IsFinite (modelMultiply Y N).left)
    (etale : ∀ N : ℕ, N ≠ 0 →
      Etale (modelMultiply ((Over.pullback (invertMultiply R N)).obj Y) N).left)
    (e₀ : G ≅ (Over.pullback (goodOpenSpec R K)).obj X) [IsMonHom e₀.hom]
    (d₀ : B ≅ (Over.pullback (goodOpenSpec R K)).obj Y) [IsMonHom d₀.hom]
    (hproj : ∀ j, a j ≫ d₀.hom = e₀.hom ≫ (Over.pullback (goodOpenSpec R K)).map (π ≫ pr j))
    (htor : c ≫ e₀.hom = torusLift R K J ≫ (Over.pullback (goodOpenSpec R K)).map incl) :
    ∃ T : Finset ℕ, ∀ N, HasModelsOutside G B N P toricMap p T := by



  let v := asIso (Pi.lift (f:=fun _ : I => Y) pr)
  let k := asIso (pullback.lift incl (lineBase _) kerEq)
  exact actionSpreadDiagram G B P toricMap p c a hi hp s hs hu π pr v
    (fun j => Pi.lift_π pr j) n V emb cover lift liftEq incl k
    (pullback.lift_fst _ _ kerEq) finite etale e₀ d₀ hproj htor
#print axioms actionSpreadStage
end Q484.Height
