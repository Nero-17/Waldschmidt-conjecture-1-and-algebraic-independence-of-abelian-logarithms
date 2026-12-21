import Q484.HeightFull.ActionSpreadGeneric
import Q484.HeightFull.GeometricKernel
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
theorem actionGround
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

    :
    let π := fun j => identify.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))
    let φ := (schemeFibreEquiv (L := L) f arrow v sq).trans
      (fibreChange identify (fun j => mapFieldPoints (L := L) (f j)))
    let axis := realizedInjection π incMap hex φ
    let out : fieldRows G L →+ (I → fieldRows B L) := AddMonoidHom.pi fun j =>
      mapFieldPoints (arrow ≫ Pi.π (fun _ : I => B) j)
    Function.Injective axis ∧ Function.Surjective out ∧
    (∀ y, out y = 0 ↔ ∃ z, axis z = y) ∧
    (∀ (σ : L ≃ₐ[K] L) (z : Lˣ), σ • axis (fun _ => Additive.ofMul z) =
      axis (fun _ => Additive.ofMul (Units.map σ.toMonoidHom z))) ∧
    (∀ y j, identify (out y j) = realizedProjection π φ y j) ∧
    ∃ c : schemeTorus K (PairIndex I) ⟶ G, IsPullback c (lineBase _) arrow 1 ∧
      (∀ j, c ≫ v ≫ Pi.π S j = torusProjection K (PairIndex I) j ≫ (models j).inc) ∧
      (∀ z, (axis z).toMul = unitPoint K L _ z ≫ c) ∧
      (∀ x j, (out x j).toMul = x.toMul ≫ arrow ≫ Pi.π (fun _ : I => B) j) ∧
      ∃ (n : ℕ) (U : Fin n → (∏ᶜ (fun _ : I => B)).left.Opens),
        (∀ y, ∃ i, y ∈ U i) ∧
        ∀ i, ∃ s : (U i).toScheme ⟶ G.left, s ≫ arrow.left = (U i).ι := by
  intro π φ axis out
  obtain ⟨c,kernel,hc,ht,proj,n,U,cover,sections⟩ :=
    actionSpreadGeneric f arrow v sq models identify incMap hi hex
  have hout (y : fieldRows G L) (j : I) : identify (out y j) = realizedProjection π φ y j := rfl
  have hp := proj out hout
  have sec (y : (∏ᶜ fun _ : I => B).left) :
      ∃ V : (∏ᶜ fun _ : I => B).left.Opens, y ∈ V ∧
        ∃ s : V.toScheme ⟶ G.left, s ≫ arrow.left = V.ι := by
    obtain ⟨i,hy⟩ := cover y
    exact ⟨U i,hy,sections i⟩
  obtain ⟨inj,surj,exactness⟩ := geometric_kernel arrow (Pi.π (fun _ : I => B))
    (limit.isLimit (Discrete.functor (fun _ : I => B))) sec c (lineBase _) kernel axis out ht hp
  refine ⟨inj,surj,exactness,?_,hout,c,kernel,hc,ht,hp,n,U,cover,sections⟩
  intro σ z
  apply Additive.toMul.injective
  change galoisArrow σ ≫ (axis (fun _ => Additive.ofMul z)).toMul = _
  change ∀ z, (axis z).toMul = unitPoint K L _ z ≫ c at ht
  rw [ht,ht,← Category.assoc,unitPoint_galois]
  rfl

theorem actionGroundModels
    (axis : (PairIndex I → Additive Lˣ) →+ fieldRows G L)
    (out : fieldRows G L →+ (I → fieldRows B L))
    (inj : Function.Injective axis) (surj : Function.Surjective out)
    (hex : ∀ y, out y = 0 ↔ ∃ z, axis z = y)
    (gal : ∀ (σ : L ≃ₐ[K] L) (z : Lˣ), σ • axis (fun _ => Additive.ofMul z) =
      axis (fun _ => Additive.ofMul (Units.map σ.toMonoidHom z)))
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K))))) (T : Finset ℕ)
    (good : ∀ᶠ N in atTop, HasModelsOutside G B N R axis out T) :
    ∃ (i : (PairIndex I → Additive Lˣ) →+ fieldRows G L)
      (p : fieldRows G L →+ (I → fieldRows B L)),
      Function.Injective i ∧ Function.Surjective p ∧
      (∀ y, p y = 0 ↔ ∃ z, i z = y) ∧
      ∃ T' : Finset ℕ, (∀ᶠ N in atTop, HasModelsOutside G B N R i p T') ∧
        ∀ (σ : L ≃ₐ[K] L) (z : Lˣ), σ • i (fun _ => Additive.ofMul z) =
          i (fun _ => Additive.ofMul (Units.map σ.toMonoidHom z)) :=
  ⟨axis,out,inj,surj,hex,T,good,gal⟩

#print axioms actionGround
#print axioms actionGroundModels
end Q484.HeightFull
