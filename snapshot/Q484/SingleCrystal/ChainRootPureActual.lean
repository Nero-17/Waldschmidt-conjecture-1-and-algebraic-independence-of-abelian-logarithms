import Q484.SingleCrystal.ChainRootPure
import Q484.SingleCrystal.ChainRootPureTower
import Q484.SingleCrystal.WindowBettiBoth
import Q484.SingleCrystal.WindowBettiExtension
open CategoryTheory.Limits Q484.HeightFull
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Height
open Q484.Crystal Q484.Upper Q484.Stopping WeierstrassCurve.Affine Q484.Readout Q484.Geometry

attribute [local instance] weierstrassKernelAction
open Filter

variable {I K L : Type} [LinearOrder I] [Fintype I]
  [Field K]  [Field L] [Algebra K L] 
  [DecidableEq L] [Algebra L ℂ] [IsAlgClosed L]
  (W W₀ : WeierstrassCurve.Affine K)
  (d₀ : CurveBetti W₀ L) (d₁ : CurveBetti W L)
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  (G B B₀ : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B] [GrpObj B₀] [IsCommMonObj B₀]

local notation "El" => Point (W.baseChange L)
local notation "BaseCoord" => d₁.basis
local notation "ExtPts" => schemePoints G (Over.mk (fieldSpecMap K L))

set_option maxHeartbeats 2300000
open Q484.Mixed Q484.Height.ComplexFactor
set_option backward.isDefEq.respectTransparency false
theorem chainRootPureActual
    (M : ℕ → Type) [∀ t, Field (M t)] [∀ t, Algebra K (M t)] [∀ t, Algebra (M t) L]
    [∀ t, IsScalarTower K (M t) L] (N : ℕ → ℕ) [∀ t, NeZero (N t)]
    (b₀ : schemePoints B₀ (Over.mk (fieldSpecMap K L)) ≃+ Point (W₀.baseChange L))
    (b₁ : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ Point (W.baseChange L))
    {H : PairIndex I → Over (Spec (.of K))}
    (f : ∀ j, H j ⟶ B)
    (u : G ⟶ (∏ᶜ fun _ : I => B)) (v : G ⟶ (∏ᶜ H))
    (sq : IsPullback u v (fibreBaseArrow I B) (fibreTupleArrow f))
    [∀ j, GrpObj (H j)] [∀ j, IsCommMonObj (H j)] [∀ j, IsMonHom (f j)]
    [∀ k, IsMonHom (u ≫ Pi.π (fun _ : I => B) k)] [∀ j, IsMonHom (v ≫ Pi.π H j)]
    (β₀ : ∀ t, killedBy (N t) (schemePoints B₀ (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod (N t) × ZMod (N t))
    (β : ∀ t, killedBy (N t) (schemePoints B (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod (N t) × ZMod (N t))
    (b : ∀ t, killedBy (N t) (schemePoints G (Over.mk (fieldSpecMap K (M t)))) ≃+ TorsionCoords I (N t))
    [GrpObj (schemeTorus K Unit)] [IsCommMonObj (schemeTorus K Unit)]
    (mul : ∀ (R : Type) [CommRing R] [Algebra K R] (x y : Rˣ),
      schemeTorusPoints K R Unit (fun _ => x * y) =
        schemeTorusPoints K R Unit (fun _ => x) * schemeTorusPoints K R Unit (fun _ => y))
    (inc : ∀ j, schemeTorus K Unit ⟶ H j) [∀ j, IsMonHom (inc j)] [∀ j, Mono (inc j)]
    (zero : ∀ j, inc j ≫ f j = 1)
    (ex : ∀ j U (a : U ⟶ H j), a ≫ f j = 1 → ∃ b, b ≫ inc j = a)
    (matchB : let π := fun j => b₁.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))
              let φ := (schemeFibreEquiv (L := L) f u v sq).trans
                (fibreChange b₁ (fun j => mapFieldPoints (L := L) (f j)))
              BettiMatch W W₀ d₀ d₁ G B B₀ M N b₀ b₁
                (realizedInjection π (fun j => curveTorusInjection L mul (inc j))
                  (fun j => curve_torus_exact mul (inc j) (f j) (zero j) (ex j) b₁) φ) (realizedProjection π φ) β₀ β b)
    (t : ℕ) [Algebra (M t) ℂ] [IsScalarTower (M t) L ℂ]
    (root : ZMod (N t) ≃+ killedBy (N t) (Additive (M t)ˣ))
    (hroot : algebraMap (M t) ℂ ((root 1).val.toMul : M t) = Complex.exp (2 * Real.pi * Complex.I / N t))
    (κ : ∀ j, (mapFieldPoints (L:=M t) (f j)).ker ≃+ Additive (M t)ˣ)
    (hk : ∀ j a, ((κ j).symm a).val = curveTorusInjection (M t) mul (inc j) a) :
    ∀ x, (b t x).1 = 0 → ∀ j, mapFieldPoints (v ≫ Pi.π H j) x.val =
      ((κ j).symm (root ((b t x).2 j)).val).val := by
  intro x hx j
  apply chainRootPureTower (L:=L) mul (inc j) (v ≫ Pi.π H j) (f j) (κ j) (hk j)
  exact chainRootPure (fun j => b₁.toAddMonoidHom.comp (mapFieldPoints (L:=L) (f j)))
    (fun j => curveTorusInjection L mul (inc j))
    (fun j => curve_torus_exact mul (inc j) (f j) (zero j) (ex j) b₁)
    ((schemeFibreEquiv (L:=L) f u v sq).trans
      (fibreChange b₁ (fun j => mapFieldPoints (L:=L) (f j))))
    (fun k => curve_torus_injective mul (inc k))
    (towerPoints K (M t) L G) (d₁.basis (N t) (NeZero.ne _)) (b t)
    (matchB.2.2.1 t) (matchB.2.2.2 t) root hroot x hx j
#print axioms chainRootPureActual
end Q484.JointCrystal
