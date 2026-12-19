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
theorem chainRootBetti
    (M : ℕ → Type) [∀ t, Field (M t)] [∀ t, Algebra K (M t)] [∀ t, Algebra (M t) L]
    [∀ t, IsScalarTower K (M t) L] (N : ℕ → ℕ) [∀ t, NeZero (N t)]
    (b₀ : schemePoints B₀ (Over.mk (fieldSpecMap K L)) ≃+ Point (W₀.baseChange L))
    (b₁ : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ Point (W.baseChange L))
    (i : (PairIndex I → Additive Lˣ) →+ ExtPts)
    {H : PairIndex I → Over (Spec (.of K))}
    (f : ∀ j, H j ⟶ B)
    (u : G ⟶ (∏ᶜ fun _ : I => B)) (v : G ⟶ (∏ᶜ H))
    (sq : IsPullback u v (fibreBaseArrow I B) (fibreTupleArrow f))
    [∀ j, GrpObj (H j)] [∀ j, IsCommMonObj (H j)] [∀ j, IsMonHom (f j)]
    [∀ k, IsMonHom (u ≫ Pi.π (fun _ : I => B) k)] [∀ j, IsMonHom (v ≫ Pi.π H j)]
    (β₀ : ∀ t, killedBy (N t) (schemePoints B₀ (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod (N t) × ZMod (N t))
    (β : ∀ t, killedBy (N t) (schemePoints B (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod (N t) × ZMod (N t))
    (b : ∀ t, killedBy (N t) (schemePoints G (Over.mk (fieldSpecMap K (M t)))) ≃+ TorsionCoords I (N t))
    (matchB : let π := fun j => b₁.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))
              let φ := (schemeFibreEquiv (L := L) f u v sq).trans
                (fibreChange b₁ (fun j => mapFieldPoints (L := L) (f j)))
              BettiMatch W W₀ d₀ d₁ G B B₀ M N b₀ b₁ i (realizedProjection π φ) β₀ β b)
    (hb₀ : letI := weierstrassAction W₀ L
           ∀ (g : L ≃ₐ[K] L) y, b₀ (g • y) = g • b₀ y)
    (hb₁ : letI := weierstrassAction W L
           ∀ (g : L ≃ₐ[K] L) y, b₁ (g • y) = g • b₁ y)
    [Normal K L] (t : ℕ) [Normal K (M t)] [IsGalois (M t) L] [DecidableEq (M t)]
    :
    ∃ (φ₀ : schemePoints B₀ (Over.mk (fieldSpecMap K (M t))) →+ Point (W₀.baseChange (M t)))
      (φ₁ : schemePoints B (Over.mk (fieldSpecMap K (M t))) →+ Point (W.baseChange (M t))),
      Function.Injective φ₀ ∧ Function.Injective φ₁ ∧
      (∀ y, Point.map (W' := W₀) (IsScalarTower.toAlgHom K (M t) L) (φ₀ y) = b₀ (towerPoints K (M t) L B₀ y)) ∧
      (∀ y, Point.map (W' := W) (IsScalarTower.toAlgHom K (M t) L) (φ₁ y) = b₁ (towerPoints K (M t) L B y)) ∧
      (∀ g : (M t) ≃ₐ[K] (M t), ∀ y, φ₀ (g • y) = Point.map (W' := W₀) g.toAlgHom (φ₀ y)) ∧
      (∀ g : (M t) ≃ₐ[K] (M t), ∀ y, φ₁ (g • y) = Point.map (W' := W) g.toAlgHom (φ₁ y)) ∧
      (∀ y, β₀ t y = d₀.basis (N t) (NeZero.ne _) (torsionProjection (N t)
        (b₀.toAddMonoidHom.comp (towerPoints K (M t) L B₀)) y)) ∧
      (∀ y, β t y = d₁.basis (N t) (NeZero.ne _) (torsionProjection (N t)
        (b₁.toAddMonoidHom.comp (towerPoints K (M t) L B)) y)) ∧
      (∀ (z : killedBy (N t) (schemePoints G (Over.mk (fieldSpecMap K (M t))))) (j : I),
        mapFieldPoints (u ≫ Pi.π (fun _ : I => B) j) z.val = ((β t).symm ((b t z).1 j)).val) := by
  obtain ⟨φ₀,inj₀,h₀,he₀⟩ := windowBettiPoint (M:=M t) W₀ B₀ b₀ hb₀
  obtain ⟨φ₁,inj₁,h₁,he₁⟩ := windowBettiPoint (M:=M t) W B b₁ hb₁
  refine ⟨φ₀,φ₁,inj₀,inj₁,h₀,h₁,he₀,he₁,matchB.1 t,matchB.2.1 t,?_⟩
  exact windowBettiProjection W W₀ d₀ d₁ G B B₀ M N b₀ b₁ i _ β₀ β b matchB t
    (fun j => mapFieldPoints (u ≫ Pi.π (fun _ : I => B) j))
    (windowBettiBase W G B (M t) f u v sq b₁)

#print axioms chainRootBetti
end Q484.JointCrystal
