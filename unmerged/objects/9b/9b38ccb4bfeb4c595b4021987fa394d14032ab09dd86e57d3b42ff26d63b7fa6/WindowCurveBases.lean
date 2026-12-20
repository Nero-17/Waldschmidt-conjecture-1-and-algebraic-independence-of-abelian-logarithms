import Q484.SingleCrystal.WindowBettiImage
import Q484.JointCrystal.CurveGaloisPool
import Q484.JointCrystal.CurveTowerPool
import Q484.JointCrystal.CurveStableData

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

local instance WindowBasesPrimeFact (l : Nat.Primes) : Fact l.val.Prime := ⟨l.property⟩

def WindowCurveBases (I : Type) [LinearOrder I] [Fintype I]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (k : ℕ) (e : ℤ) (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (M : ℕ → Type) [∀ t, Field (M t)] [∀ t, Algebra K (M t)]
    (N : ℕ → ℕ) [∀ t, NeZero (N t)]
    (Q : ∀ t, schemePoints G (Over.mk (fieldSpecMap K (M t))))
    (hQ : ∀ t, N t • Q t = restrictPoints G (fieldPointArrow K (M t)) R)
    (pool : ℕ → Finset ℕ) [∀ t, ∀ p : ↥(pool t), Fact p.val.Prime]
    (hd : ∀ t, ∀ p : ↥(pool t), p.val ∣ N t)
    (valid : (∀ t, killedBy (N t) (schemePoints B₀ (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod (N t) × ZMod (N t)) →
      (∀ t, killedBy (N t) (schemePoints B (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod (N t) × ZMod (N t)) →
      (∀ t, killedBy (N t) (schemePoints G (Over.mk (fieldSpecMap K (M t)))) ≃+ TorsionCoords I (N t)) → Prop) : Prop :=
  CurveBases G B B₀ I k e R M N Q hQ pool hd valid ∧
  ∀ (β₀ : ∀ t, killedBy (N t) (schemePoints B₀ (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod (N t) × ZMod (N t))
    (β : ∀ t, killedBy (N t) (schemePoints B (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod (N t) × ZMod (N t))
    (b : ∀ t, killedBy (N t) (schemePoints G (Over.mk (fieldSpecMap K (M t)))) ≃+ TorsionCoords I (N t)),
    valid β₀ β b → ∀ᶠ t in atTop, Nonempty (ActualColumnImage I k e (pool t) (hd t)
      (wordRepresentation k (columnProduct (columnLinear (N t) _ (Q t) (hQ t)
        (fun g : M t ≃ₐ[K] M t => smul_extendPoints g R) (b t)) (doublePure (N t) (β₀ t) (β t)))))

end Q484.JointCrystal
