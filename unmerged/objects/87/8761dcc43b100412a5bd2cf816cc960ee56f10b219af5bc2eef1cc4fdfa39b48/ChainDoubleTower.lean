import Q484.SingleCrystal.WindowBettiReplace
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

open CategoryTheory.Limits Q484.HeightFull
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency true
theorem chainDoubleTower
    (M : ℕ → Type) [∀ t, Field (M t)] [∀ t, Algebra K (M t)] [∀ t, Algebra (M t) L]
    [∀ t, IsScalarTower K (M t) L] (N : ℕ → ℕ) [∀ t, NeZero (N t)]
    (b₀ : schemePoints B₀ (Over.mk (fieldSpecMap K L)) ≃+ Point (W₀.baseChange L))
    (b₁ : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ Point (W.baseChange L))
    (i : (PairIndex I → Additive Lˣ) →+ ExtPts) (π : ExtPts →+ (I → El))
    (β₀ : ∀ t, killedBy (N t) (schemePoints B₀ (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod (N t) × ZMod (N t))
    (β : ∀ t, killedBy (N t) (schemePoints B (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod (N t) × ZMod (N t))
    (b : ∀ t, killedBy (N t) (schemePoints G (Over.mk (fieldSpecMap K (M t)))) ≃+ TorsionCoords I (N t))
    (matchB : BettiMatch W W₀ d₀ d₁ G B B₀ M N b₀ b₁ i π β₀ β b)
    (zero : ∀ w, π (i w) = 0)

    (R Q : ∀ t, schemePoints G (Over.mk (fieldSpecMap K (M t))))
    (hQ : ∀ t, N t • Q t = R t)
    (good : ∀ t, ∀ x : schemePoints G (Over.mk (fieldSpecMap K (M t))), N t • x = R t →
      (killedBy (N t) (schemePoints G (Over.mk (fieldSpecMap K (M t)))) ≃+ TorsionCoords I (N t)) → Prop)
    (ev : ∀ᶠ t in atTop, ∃ (x : schemePoints G (Over.mk (fieldSpecMap K (M t)))) (c : killedBy (N t) (schemePoints G (Over.mk (fieldSpecMap K (M t)))) ≃+ TorsionCoords I (N t)) (h : N t • x = R t),
        (∀ z, (c z).1 = (b t z).1) ∧ (∀ z, (b t z).1 = 0 → c z = b t z) ∧ good t x h c) :
    ∃ (Q' : ∀ t, schemePoints G (Over.mk (fieldSpecMap K (M t))))
      (hQ' : ∀ t, N t • Q' t = R t)
      (c' : ∀ t, killedBy (N t) (schemePoints G (Over.mk (fieldSpecMap K (M t)))) ≃+ TorsionCoords I (N t)),
      BettiMatch W W₀ d₀ d₁ G B B₀ M N b₀ b₁ i π β₀ β c' ∧
      ∀ᶠ t in atTop, good t (Q' t) (hQ' t) (c' t) := by
  classical
  let ok := fun t => ∃ (x : schemePoints G (Over.mk (fieldSpecMap K (M t)))) (c : killedBy (N t) (schemePoints G (Over.mk (fieldSpecMap K (M t)))) ≃+ TorsionCoords I (N t)) (h : N t • x = R t),
        (∀ z, (c z).1 = (b t z).1) ∧ (∀ z, (b t z).1 = 0 → c z = b t z) ∧ good t x h c
  have sel (t : ℕ) : ∃ (x : schemePoints G (Over.mk (fieldSpecMap K (M t)))) (c : killedBy (N t) (schemePoints G (Over.mk (fieldSpecMap K (M t)))) ≃+ TorsionCoords I (N t)) (h : N t • x = R t),
        (∀ z, (c z).1 = (b t z).1) ∧ (∀ z, (b t z).1 = 0 → c z = b t z) ∧ (ok t → good t x h c) := by
    by_cases ht : ok t
    · obtain ⟨x,c,h,r,s,g⟩ := ht
      exact ⟨x,c,h,r,s,fun _ => g⟩
    · exact ⟨Q t,b t,hQ t,fun _ => rfl,fun _ _ => rfl,fun a => (ht a).elim⟩
  choose x c h data using sel
  refine ⟨x,h,c,windowBettiReplace W W₀ d₀ d₁ G B B₀ M N b₀ b₁ i π β₀ β b matchB zero c
    (fun t => (data t).1) (fun t => (data t).2.1),?_⟩
  filter_upwards [ev] with t ht
  exact (data t).2.2 ht

#print axioms chainDoubleTower
end Q484.JointCrystal
