import Q484.HeightFull.ActionRankProduct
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
theorem actionRankSigmaCover {J : Type} {Z : Scheme.{0}} {V : J → Scheme.{0}}
    (g : ∀ j, V j ⟶ Z) :
    Surjective (Sigma.desc g) ↔ ∀ y : Z, ∃ j, y ∈ Set.range (g j) := by
  constructor
  · intro h y
    obtain ⟨x,hx⟩ := h.surj y
    obtain ⟨⟨j,z⟩,rfl⟩ := (AlgebraicGeometry.sigmaMk V).surjective x
    rw [AlgebraicGeometry.sigmaMk_mk, ← Scheme.Hom.comp_apply, Sigma.ι_comp_desc] at hx
    exact ⟨j,z,hx⟩
  · intro h
    apply Surjective.sigmaDesc_of_union_range_eq_univ
    simpa only [Set.eq_univ_iff_forall, Set.mem_iUnion] using h

theorem actionRankOpenCover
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
    (X Y : ∀ d, Over (Spec (.of (R d)))) [∀ d, GrpObj (X d)] [∀ d, IsCommMonObj (X d)]
    [∀ d, GrpObj (Y d)] [∀ d, IsCommMonObj (Y d)]
    [∀ d, IsSeparated (Y d).hom] [∀ d, LocallyOfFiniteType (X d).hom]
    (π : ∀ d, X d ⟶ (∏ᶜ fun _ : I => Y d))
    (n : ℕ) (V : D → Fin n → Scheme)
    (lift : ∀ d j, V d j ⟶ (X d).left) (incl : ∀ d, schemeTorus (R d) (PairIndex I) ⟶ X d)
    (e₀ : ∀ d, G ≅ (Over.pullback (goodOpenSpec (R d) K)).obj (X d)) [∀ d, IsMonHom (e₀ d).hom]
    (d₀ : ∀ d, B ≅ (Over.pullback (goodOpenSpec (R d) K)).obj (Y d)) [∀ d, IsMonHom (d₀ d).hom]
    (hproj : ∀ d j, (arrow ≫ Pi.π (fun _ : I => B) j) ≫ (d₀ d).hom = (e₀ d).hom ≫
      (Over.pullback (goodOpenSpec (R d) K)).map (π d ≫ Pi.π (fun _ : I => Y d) j))
    (htor : ∀ d, c ≫ (e₀ d).hom = torusLift (R d) K (PairIndex I) ≫
      (Over.pullback (goodOpenSpec (R d) K)).map (incl d))
    (finite : ∀ d (N : ℕ), N ≠ 0 → IsFinite (modelMultiply (Y d) N).left)
    (etale : ∀ d (N : ℕ), N ≠ 0 →
      Etale (modelMultiply ((Over.pullback (invertMultiply (R d) N)).obj (Y d)) N).left)
    (sep : ∀ᶠ d in l, IsSeparated (X d).hom)
    (hom : ∀ᶠ d in l, letI := actionRankPi I (Y d); IsMonHom (π d))
    (opens : ∀ j, ∀ᶠ d in l, IsOpenImmersion (lift d j ≫ (π d).left))
    (cover : ∀ᶠ d in l, Surjective (Sigma.desc (fun j => lift d j ≫ (π d).left)))
    (zero : ∀ᶠ d in l, letI := actionRankPi I (Y d); incl d ≫ π d = lineBase _ ≫ (1 : Over.mk (𝟙 _) ⟶ (∏ᶜ fun _ : I => Y d)))
    (kernel : ∀ᶠ d in l, letI := actionRankPi I (Y d); ∀ h : incl d ≫ π d = lineBase _ ≫ (1 : Over.mk (𝟙 _) ⟶ (∏ᶜ fun _ : I => Y d)),
       IsIso (pullback.lift (incl d) (lineBase _) h)) :
    ActionRankOutside f arrow v sq identify (fun j => (models j).inc) := by
  exact actionRankProduct f arrow v sq models identify c hk hc l s hs R hu X Y π n V lift
    incl e₀ d₀ hproj htor finite etale sep hom opens
    (cover.mono fun d h => (actionRankSigmaCover (fun j => lift d j ≫ (π d).left)).mp h)
    zero kernel

#print axioms actionRankSigmaCover
#print axioms actionRankOpenCover
end Q484.HeightFull
