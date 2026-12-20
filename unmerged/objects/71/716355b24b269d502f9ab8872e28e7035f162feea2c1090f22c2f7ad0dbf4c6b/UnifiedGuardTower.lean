import Q484.SingleCrystal.WindowChosenArithmetic
import Q484.SignedDirection.UnifiedGuardRows
open CategoryTheory.Limits
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Height Q484.Division
open Q484.Crystal Q484.Upper Q484.Stopping WeierstrassCurve.Affine Q484.Readout Q484.Geometry

attribute [local instance] weierstrassKernelAction weierstrassKernelUnits
open Filter Q484.Mixed Q484.Projection.ProjectiveChart
attribute [local instance] WindowTorus.group WindowTorus.comm

variable {K L : Type}
  [Field K] [NumberField K] [Field L] [Algebra K L] [IsGalois K L] 
  [DecidableEq L] [Algebra L ℂ] [IsAlgClosed L]
  [CharZero L] [DecidableEq K] (Wint : WeierstrassCurve.Affine ℤ) [Module.Finite ℤ (Wint.baseChange ℚ).Point] (W₀ : WeierstrassCurve.Affine K) {Wm : WeierstrassCurve.Affine K} [Wm.IsElliptic]

open scoped TensorProduct
local notation "Idx81" => Fin (Module.finrank ℚ (ℚ ⊗[ℤ] WeierstrassCurve.Affine.Point (WeierstrassCurve.baseChange Wint ℚ)))
variable
  [Algebra K ℂ] [IsScalarTower K L ℂ]
  (reference : CurvePresentation W₀ L) (moving : CurvePresentation Wm L)

  (G : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G]
  [LocallyOfFiniteType G.hom]

local notation "d₀" => reference.betti
local notation "d₁" => moving.betti
local notation "B" => moving.A.variety
local notation "B₀" => reference.A.variety
local notation "b₀" => reference.b
local notation "b₁" => moving.b

local notation "El" => Point (WeierstrassCurve.baseChange Wm L)
local notation "BaseCoord" => moving.betti.basis
local notation "ExtPts" => schemePoints G (Over.mk (fieldSpecMap K L))




open Q484.SingleCrystal Q484.Smooth Q484.Tensor Q484.Compression Q484.MovingCompare Q484.General Q484.Scales
set_option maxHeartbeats 1800000
local instance guardTowerPositive : Fact (0 < (1 : ℚ)) := ⟨one_pos⟩
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
local instance guardTower81PrimeFact (l : Nat.Primes) : Fact l.val.Prime := ⟨l.property⟩
open Q484.Criterion NumberField
open scoped TensorProduct
open Q484.Signed Module
local notation "Pts" => BernardiRationalPoints
open Q484.HeightFull
attribute [local instance] ActionMilneModel.hinc colFintype
open scoped Classical

open Q484.Height.MarkedProjection Q484.Height.ComplexFactor Q484.Arch Q484.Local Q484.HeightFull Q484.AddChange
open scoped NumberField Classical Matrix
attribute [local instance] modeLabelsFintype
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency true
open Q484.FourierCut
universe uD uΓ uR uSha
theorem unifiedGuardTower
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))

    {S : PairIndex Idx81 → Over (Spec (.of K))}
    (f : ∀ j, S j ⟶ B)
    (u : G ⟶ (∏ᶜ fun _ : Idx81 => B)) (vScheme : G ⟶ (∏ᶜ S))
    (sq : IsPullback u vScheme (fibreBaseArrow Idx81 B) (fibreTupleArrow f))
    [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]
    [∀ j, IsMonHom (f j)] [∀ k, IsMonHom (u ≫ Pi.π (fun _ : Idx81 => B) k)]
    [∀ j, IsMonHom (vScheme ≫ Pi.π S j)]
    (emb : moving.A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion emb]
    (hemb : emb ≫ projection (Fin 3) K = moving.A.variety.hom)
    (pole : PairIndex Idx81 → schemePoints B (Over.mk (fieldSpecMap K ℂ)))
    (model : ∀ j, ActionMilneModel (f j) emb (pole j))
    (N : ℕ → ℕ) [∀ t, NeZero (N t)] :
    ∃ M : ℕ → IntermediateField K L, (∀ t, FiniteDimensional K (M t)) ∧
      (∀ t, Normal K (M t)) ∧
      (∀ t, Module.finrank K (M t) ≤ N t ^ (Fintype.card (Col Idx81 (PairIndex Idx81)) ^ 2 +
        Fintype.card (Col Idx81 (PairIndex Idx81)) + 1 + 7 + 7)) ∧
      ∃ Q : ∀ t, fieldRows G (M t),
        (∀ t, N t • Q t = restrictPoints G (fieldPointArrow K (M t)) R) ∧
        (∀ t, Function.Surjective (torsionProjection (N t) (towerPoints K (M t) L G))) ∧
        (∀ t, Function.Surjective (torsionProjection (N t) (towerPoints K (M t) L B₀))) ∧
        (∀ t, Function.Surjective (torsionProjection (N t) (towerPoints K (M t) L B))) ∧
        (∀ t, (M t).fixingSubgroup = divStabilizer K L (N t) (towerPoints K (M t) L G (Q t)) ⊓
          divStabilizer K L (N t) (0 : fieldRows B₀ L) ⊓ divStabilizer K L (N t) (0 : fieldRows B L)) := by
  letI : ∀ j, Mono (show Q484.Mixed.schemeTorus K Unit ⟶ S j from (model j).inc) := fun j => (windowMilneKernel (model j)).1
  letI : ∀ j, IsMonHom (show Q484.Mixed.schemeTorus K Unit ⟶ S j from (model j).inc) := fun j => (model j).hinc
  have mul := curve_torus_multiplication K (WindowTorus.waveComult K)
  let incMap := fun j => curveTorusInjection L mul (model j).inc
  have onto := fun j => moving.b.surjective.comp
    (curve_local_onto (L := L) (f j) (windowMilneSections (model j)))
  have inj := fun j => curve_torus_injective (L := L) mul (model j).inc
  have hex := fun j => curve_torus_exact mul (model j).inc (f j)
    (windowMilneKernel (model j)).2.1 (windowMilneKernel (model j)).2.2 b₁
  let π := fun j => moving.b.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))
  let φ := (schemeFibreEquiv (L := L) f u vScheme sq).trans
    (fibreChange b₁ (fun j => mapFieldPoints (L := L) (f j)))
  have hi : Function.Injective (realizedInjection π incMap hex φ) :=
    φ.symm.injective.comp (fibreInjection_injective π incMap hex inj)
  have hπ : Function.Surjective (realizedProjection π φ) :=
    (fibreProjection_surjective π onto).comp φ.surjective
  have he : ∀ y, realizedProjection π φ y = 0 ↔ ∃ z, realizedInjection π incMap hex φ z = y := by
    intro y
    change fibreProjection π (φ y) = 0 ↔ ∃ z, φ.symm (fibreInjection π incMap hex z) = y
    rw [fibre_exact π incMap hex]
    apply exists_congr
    intro z
    constructor
    · intro h
      rw [h, φ.symm_apply_apply]
    · intro h
      exact (φ.apply_symm_apply _).symm.trans (congrArg φ h)
  obtain ⟨M,hM,hnorm,hD,Q,hQ,ontoG,ontoB,ontoC,hker⟩ :=
    curve_field_pool_bounded Wm W₀ d₀ d₁ G B B₀ N R (realizedInjection π incMap hex φ)
      (realizedProjection π φ) hi hπ he moving.div b₀ b₁
  exact ⟨M,hM,hnorm,hD,Q,hQ,ontoG,ontoB,ontoC,hker⟩
#print axioms unifiedGuardTower
end Q484.JointCrystal
