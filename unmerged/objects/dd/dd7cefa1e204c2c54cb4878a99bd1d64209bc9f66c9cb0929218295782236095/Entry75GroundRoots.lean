import Q484.JointCrystal.Entry75ChosenRoots
open CategoryTheory.Limits
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Height Q484.Division
open Q484.Crystal Q484.Upper Q484.Stopping WeierstrassCurve.Affine Q484.Readout Q484.Geometry

attribute [local instance] weierstrassKernelAction weierstrassKernelUnits
open Filter Q484.Mixed Q484.Projection.ProjectiveChart

variable {I K L : Type} [LinearOrder I] [Fintype I]
  [Field K] [NumberField K] [Field L] [Algebra K L] [IsGalois K L] 
  [DecidableEq L] [Algebra L ℂ] [IsAlgClosed L]
  [CharZero L] [DecidableEq K] (W W₀ : WeierstrassCurve.Affine K) [W.IsElliptic]
  [Algebra K ℂ] [IsScalarTower K L ℂ]
  (reference : CurvePresentation W₀ L) (moving : CurvePresentation W L)
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  (G : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G]
  [LocallyOfFiniteType G.hom]

local notation "d₀" => reference.betti
local notation "d₁" => moving.betti
local notation "B" => moving.A.variety
local notation "B₀" => reference.A.variety
local notation "b₀" => reference.b
local notation "b₁" => moving.b

local notation "El" => Point (W.baseChange L)
local notation "BaseCoord" => moving.betti.basis
local notation "ExtPts" => schemePoints G (Over.mk (fieldSpecMap K L))




open Q484.SingleCrystal Q484.Smooth Q484.Tensor Q484.Compression Q484.MovingCompare Q484.General Q484.Scales
set_option maxHeartbeats 2400000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Q484.Criterion NumberField
open scoped TensorProduct
open Q484.Height.MarkedProjection Q484.Height.ComplexFactor Q484.Arch Q484.Local Q484.HeightFull Q484.AddChange
open scoped NumberField Classical Matrix
attribute [local instance] modeLabelsFintype
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency true
local instance entry75GroundRootsPrimeFact (l : Nat.Primes) : Fact l.val.Prime := ⟨l.property⟩

attribute [local instance] WindowTorus.group WindowTorus.comm ActionMilneModel.hinc

theorem entry75LayerMono {J E H : Type} [LinearOrder J] [AddCommGroup E] [AddCommGroup H]
    {N : ℕ} [NeZero N] {β : killedBy N H ≃+ ZMod N × ZMod N}
    {old : killedBy N E ≃+ TorsionCoords J N} {P Q : E}
    {a b : ∀ x : E, N • x = P → (killedBy N E ≃+ TorsionCoords J N) → Prop}
    (h : ChainRootLayer N β old P Q a) (ab : ∀ x h c, a x h c → b x h c) :
    ChainRootLayer N β old P Q b := by
  induction h with
  | of_seed seed div _ ih => exact .of_seed seed div (ih ab)
  | mk D V φ π mark lift liftProj ker sur root hβ hroot row col z t γ q w c hp hq ha hw hn base nextStep =>
    exact .mk D V φ π mark lift liftProj ker sur root hβ hroot row col z t γ q w c hp hq ha hw hn base
      (fun x e hx proj rows cols cent init => ab x hx e (nextStep x e hx proj rows cols cent init))

def entry75GroundData
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    {S : PairIndex I → Over (Spec (.of K))}
    (f : ∀ j, S j ⟶ B)
    (u : G ⟶ (∏ᶜ fun _ : I => B)) (vScheme : G ⟶ (∏ᶜ S))
    (sq : IsPullback u vScheme (fibreBaseArrow I B) (fibreTupleArrow f))
    [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]
    [∀ j, IsMonHom (f j)] [∀ k, IsMonHom (u ≫ Pi.π (fun _ : I => B) k)]
    [∀ j, IsMonHom (vScheme ≫ Pi.π S j)]
    (emb : moving.A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion emb]
    (hemb : emb ≫ projection (Fin 3) K = moving.A.variety.hom)
    (pole : PairIndex I → schemePoints B (Over.mk (fieldSpecMap K ℂ)))
    (model : ∀ j, ActionMilneModel (f j) emb (pole j))

    (place : Ideal (𝓞 K)) [place.IsMaximal]
    {Aπ : Type*} [AddCommGroup Aπ] (Dchart : WindowTowerChart Aπ I)
    (βbase : I → Fin 2 → ℂ) (γ₀ : PairIndex I → ℂ)
    (g₂ : I ⊕ (Bool × Fin 2) → K) (Y : ∀ i, (Labels (upperMarks (I := I))) i → K) (imag : K)
    (p : ℕ) (Csample : ℝ) (poleCount recvCount awayCount : ℕ) : Prop :=
    letI : ∀ j, Mono (show Q484.Mixed.schemeTorus K Unit ⟶ S j from (model j).inc) := fun j => (windowMilneKernel (model j)).1
    letI : ∀ j, IsMonHom (show Q484.Mixed.schemeTorus K Unit ⟶ S j from (model j).inc) := fun j => (model j).hinc
    ∀ (M : ℕ → IntermediateField K L) (N : ℕ → ℕ) [∀ r, NeZero (N r)],
    ∀ (β₀ : ∀ t, killedBy (N t) (schemePoints B₀ (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod (N t) × ZMod (N t))
                   (β : ∀ t, killedBy (N t) (schemePoints B (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod (N t) × ZMod (N t))
                   (c : ∀ t, killedBy (N t) (schemePoints G (Over.mk (fieldSpecMap K (M t)))) ≃+ TorsionCoords I (N t)),
                (let π := fun j => moving.b.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))
                 let φ := (schemeFibreEquiv (L := L) f u vScheme sq).trans
                   (fibreChange b₁ (fun j => mapFieldPoints (L := L) (f j)))
                 BettiMatch W W₀ d₀ d₁ G B B₀ (fun t => ↥(M t)) N b₀ b₁
                   (realizedInjection π (fun j => curveTorusInjection L (curve_torus_multiplication K (WindowTorus.waveComult K)) (show Q484.Mixed.schemeTorus K Unit ⟶ S j from (model j).inc)) (fun j => curve_torus_exact (curve_torus_multiplication K (WindowTorus.waveComult K)) (show Q484.Mixed.schemeTorus K Unit ⟶ S j from (model j).inc) (f j) (windowMilneKernel (model j)).2.1 (windowMilneKernel (model j)).2.2 b₁) φ) (realizedProjection π φ)) β₀ β c →
    ∀ (r : ℕ) [NumberField (M r)] [FiniteDimensional K (M r)] [Normal K (M r)]
      (scale : ℝ), ¬p ∣ N r →
      ∀ Q : schemePoints G (Over.mk (fieldSpecMap K (M r))),
        (M r).fixingSubgroup ≤ divStabilizer K L (N r) (towerPoints K (M r) L G Q) →
        N r • Q = restrictPoints G (fieldPointArrow K (M r)) R →
    ChainRootLayer (N r) (β r) (c r)
                    (restrictPoints G (fieldPointArrow K (M r)) R) Q
                    (fun x hdiv basis => ∀ q' : ℕ, 
                    Fintype.card (CurveBoxBlock I)*poleCount*q' ≤ N r ^ 2 →
                    Fintype.card (CurveBoxBlock I)*recvCount*q' ≤ N r ^ 2 →

                    ∃ Wref Wmov : WeierstrassCurve.Affine K,
                    ChainNodeReal (Fintype.equivFin (Col I (PairIndex I))) Dchart.chart Dchart.Ω₀ Dchart.Ω₁ βbase γ₀ Dchart.periods g₂ Y imag
                      (restrictPoints G (fieldPointArrow K (M r)) R) x hdiv basis (β₀ r) (β r) Wref Wmov
                      (IsScalarTower.toAlgHom ℚ (M r) ℂ) q' awayCount scale Csample (receivingPlaces (M r) place))

theorem entry75GroundRoots
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    {S : PairIndex I → Over (Spec (.of K))}
    (f : ∀ j, S j ⟶ B)
    (u : G ⟶ (∏ᶜ fun _ : I => B)) (vScheme : G ⟶ (∏ᶜ S))
    (sq : IsPullback u vScheme (fibreBaseArrow I B) (fibreTupleArrow f))
    [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]
    [∀ j, IsMonHom (f j)] [∀ k, IsMonHom (u ≫ Pi.π (fun _ : I => B) k)]
    [∀ j, IsMonHom (vScheme ≫ Pi.π S j)]
    (emb : moving.A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion emb]
    (hemb : emb ≫ projection (Fin 3) K = moving.A.variety.hom)
    (pole : PairIndex I → schemePoints B (Over.mk (fieldSpecMap K ℂ)))
    (model : ∀ j, ActionMilneModel (f j) emb (pole j))

    (place : Ideal (𝓞 K)) [place.IsMaximal]
    {Aπ : Type*} [AddCommGroup Aπ] (Dchart : WindowTowerChart Aπ I)
    (βbase : I → Fin 2 → ℂ) (γ₀ : PairIndex I → ℂ)
    (g₂ : I ⊕ (Bool × Fin 2) → K) (Y : ∀ i, (Labels (upperMarks (I := I))) i → K) (imag : K)
    (p : ℕ) (Csample ε : ℝ) (poleCount recvCount awayCount : ℕ)
    (ground : entry75GroundData W W₀ reference moving G R f u vScheme sq emb hemb pole model place Dchart βbase γ₀ g₂ Y imag p Csample poleCount recvCount awayCount)
    (m N : ℕ → ℕ) [∀ r, NeZero (N r)] (cop : ∀ᶠ r in atTop, ¬p ∣ N r) :
    entry75ChartGeometry W W₀ reference moving G R f u vScheme sq emb hemb pole model place Dchart βbase γ₀ g₂ Y imag Csample ε poleCount recvCount awayCount m N := by
  unfold entry75ChartGeometry
  dsimp only
  intro M hM hn
  letI : ∀ t, FiniteDimensional K (M t) := hM
  letI : ∀ t, Normal K (M t) := hn
  letI : ∀ t, NumberField (M t) := fun t => towerNumberField K (M t)
  dsimp only
  intro Q hQ fixing β₀ β c matchB
  filter_upwards [cop] with r hr
  have fix := (fixing r).le.trans (inf_le_left.trans inf_le_left)
  apply entry75LayerMono (ground M N β₀ β c matchB r (smoothR (m r)) hr (Q r) fix (hQ r))
  intro x hx basis node q' _ h₁ h₂ _ _
  exact node q' h₁ h₂

#print axioms entry75GroundRoots
end Q484.JointCrystal
