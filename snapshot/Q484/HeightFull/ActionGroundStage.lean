import Q484.HeightFull.ActionGround
import Q484.HeightFull.ActionSpreadStage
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
theorem actionGroundStage {R : Type} [CommRing R]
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

    (P : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (c : schemeTorus K (PairIndex I) ⟶ G)
    (hk : c ≫ arrow = lineBase _ ≫ 1)
    (hc : ∀ j, c ≫ v ≫ Pi.π S j = torusProjection K (PairIndex I) j ≫ (models j).inc)
    (s : 𝓞 K) (hs : s ≠ 0) [Algebra (𝓞 K) R] [IsLocalization.Away s R]

    [Algebra R K] (hu : ∀ x : 𝓞 K, algebraMap R K (algebraMap (𝓞 K) R x) = (x : K))
    {X Y Z : Over (Spec (.of R))} [GrpObj X] [IsCommMonObj X]
    [GrpObj Y] [IsCommMonObj Y] [GrpObj Z] [IsCommMonObj Z] [IsSeparated Y.hom] [IsSeparated X.hom]
    (π : X ⟶ Z) [IsMonHom π] (pr : I → (Z ⟶ Y)) [∀ s, IsMonHom (pr s)]


    [IsIso (Pi.lift (f:=fun _ : I => Y) pr)]
    (n : ℕ) (V : Fin n → Scheme) (emb : ∀ j, V j ⟶ Z.left)
    [∀ j, IsOpenImmersion (emb j)] (cover : ∀ y : Z.left, ∃ j, y ∈ Set.range (emb j))
    (lift : ∀ j, V j ⟶ X.left) (liftEq : ∀ j, lift j ≫ π.left = emb j)
    (incl : schemeTorus R (PairIndex I) ⟶ X)

    (kerEq : incl ≫ π = lineBase _ ≫ (1 : Over.mk (𝟙 _) ⟶ Z))
    [IsIso (pullback.lift incl (lineBase _) kerEq)]
    [LocallyOfFiniteType X.hom]
    (finite : ∀ N : ℕ, N ≠ 0 → IsFinite (modelMultiply Y N).left)
    (etale : ∀ N : ℕ, N ≠ 0 →
      Etale (modelMultiply ((Over.pullback (invertMultiply R N)).obj Y) N).left)
    (e₀ : G ≅ (Over.pullback (goodOpenSpec R K)).obj X) [IsMonHom e₀.hom]
    (d₀ : B ≅ (Over.pullback (goodOpenSpec R K)).obj Y) [IsMonHom d₀.hom]
    (hproj : ∀ j, (arrow ≫ Pi.π (fun _ : I => B) j) ≫ d₀.hom = e₀.hom ≫ (Over.pullback (goodOpenSpec R K)).map (π ≫ pr j))
    (htor : c ≫ e₀.hom = torusLift R K (PairIndex I) ≫ (Over.pullback (goodOpenSpec R K)).map incl) :
    ∃ (i : (PairIndex I → Additive Lˣ) →+ fieldRows G L)
      (p : fieldRows G L →+ (I → fieldRows B L)),
      Function.Injective i ∧ Function.Surjective p ∧
      (∀ y, p y = 0 ↔ ∃ z, i z = y) ∧
      ∃ T' : Finset ℕ, (∀ᶠ N in atTop, HasModelsOutside G B N P i p T') ∧
        ∀ (σ : L ≃ₐ[K] L) (z : Lˣ), σ • i (fun _ => Additive.ofMul z) =
          i (fun _ => Additive.ofMul (Units.map σ.toMonoidHom z)) := by
  let π₀ := fun j => identify.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))
  let φ := (schemeFibreEquiv (L := L) f arrow v sq).trans
    (fibreChange identify (fun j => mapFieldPoints (L := L) (f j)))
  let axis := realizedInjection π₀ incMap hex φ
  let out : fieldRows G L →+ (I → fieldRows B L) := AddMonoidHom.pi fun j =>
    mapFieldPoints (arrow ≫ Pi.π (fun _ : I => B) j)
  obtain ⟨inj,surj,exactness,gal,_,c',kernel,hc',ht,hp,_⟩ :=
    actionGround f arrow v sq models identify incMap hi hex
  have eq : c' = c := by
    apply sq.hom_ext (kernel.w.trans hk.symm)
    apply Pi.hom_ext
    intro j
    rw [Category.assoc,Category.assoc,hc',hc]
  subst c'
  obtain ⟨T,good⟩ := actionSpreadStage G B P axis out c
    (fun j => arrow ≫ Pi.π (fun _ : I => B) j) ht hp s hs hu π pr n V emb cover lift liftEq
    incl kerEq finite etale e₀ d₀ hproj htor
  exact actionGroundModels axis out inj surj exactness gal P T (Eventually.of_forall good)

#print axioms actionGroundStage
end Q484.HeightFull
