import Q484.HeightFull.ActionRankOutside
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
theorem actionGroundOutside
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
    (outside : ActionRankOutside f arrow v sq identify (fun j => (models j).inc)) :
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
  obtain ⟨inj,surj,exactness,gal,hout,_⟩ :=
    actionGround f arrow v sq models identify incMap hi hex
  obtain ⟨T,good⟩ := outside P incMap hex hi
  exact actionGroundModels axis out inj surj exactness gal P T (Eventually.of_forall (good out hout))

#print axioms actionGroundOutside
end Q484.HeightFull
