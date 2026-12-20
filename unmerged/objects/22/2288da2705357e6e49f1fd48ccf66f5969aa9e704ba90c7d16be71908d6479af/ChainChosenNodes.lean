import Q484.SingleCrystal.ChosenWindowNodes
import Q484.SingleCrystal.ChainNodeRead
import Q484.SingleCrystal.ChainWindowIndex
import Q484.SingleCrystal.ChainWindowScale
import Q484.SingleCrystal.CurveFieldRoot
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
set_option backward.isDefEq.respectTransparency false
theorem chainChosenNodes
    (E : Matrix (Fin 2) (Fin 2) ℤ)
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))

    {S : PairIndex I → Over (Spec (.of K))}
    (f : ∀ j, S j ⟶ B)
    (u : G ⟶ (∏ᶜ fun _ : I => B)) (v : G ⟶ (∏ᶜ S))
    (sq : IsPullback u v (fibreBaseArrow I B) (fibreTupleArrow f))
    [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]
    [∀ j, IsMonHom (f j)] [∀ k, IsMonHom (u ≫ Pi.π (fun _ : I => B) k)]
    [∀ j, IsMonHom (v ≫ Pi.π S j)]
    [GrpObj (schemeTorus K Unit)] [IsCommMonObj (schemeTorus K Unit)]
    (comult :
      schemeTorusPoints K (torusRing K Bool) Unit
          (fun _ => curveUniversalUnits K true * curveUniversalUnits K false) =
      schemeTorusPoints K (torusRing K Bool) Unit (fun _ => curveUniversalUnits K true) *
      schemeTorusPoints K (torusRing K Bool) Unit (fun _ => curveUniversalUnits K false))
    (i : ∀ j, schemeTorus K Unit ⟶ S j) [∀ j, Mono (i j)] [∀ j, IsMonHom (i j)]
    (zero : ∀ j, i j ≫ f j = 1)
    (ex : ∀ j U (a : U ⟶ S j), a ≫ f j = 1 → ∃ b, b ≫ i j = a)
    (E₀ : I ⊕ (Bool × Fin 2) → EllipticChart (Labels (upperMarks (I := I))))
    (Ω₀ Ω₁ : Matrix (Fin 2) (Fin 2) ℂ) (βbase : I → Fin 2 → ℂ) (γ₀ : PairIndex I → ℂ)
    (h₀' : Ω₀.det = modeTau) (hΩ : Ω₁.det = modeTau)
    (lambdaData etaData : I ⊕ (Bool × Fin 2) → ℤ × ℤ →+ ℂ)
    (periods : I ⊕ (Bool × Fin 2) → FW.Periods)
    (fw : ∀ i, FW.OneVariable (periods i) (hpPoleMarks (E₀ i) i)) (hadd : ∀ i, FW.Addition (periods i) (E₀ i) i (hpPoleMarks (E₀ i) i))
    (sigma : ∀ i, SigmaPeriods (E₀ i).S (lambdaData i) (etaData i))
    (blocks : ∀ i : I ⊕ (Bool × Fin 2), manyNodeSplitOmega Ω₀ Ω₁ i = twistPeriods (lambdaData i) (etaData i))
    (period_eq : ∀ i k, lambdaData i k = FW.period (periods i) k)
    (zeros : ∀ i z, (E₀ i).S z = 0 → ∃ k, z = FW.period (periods i) k)
    {Aπ : I ⊕ (Bool × Fin 2) → Type*} [∀ i, AddCommGroup (Aπ i)] (π : ∀ i, ℂ →+ Aπ i)
    (period : ∀ i k, π i (FW.period (periods i) k) = 0)
    (free : ∀ i, LinearIndependent ℤ (fun j => π i ((E₀ i).q i j)))
    (add : ∀ i j z, (E₀ i).S z ≠ 0 → ((E₀ i).X z - (E₀ i).X ((E₀ i).q i j)) *
      ((E₀ i).S z * (E₀ i).S ((E₀ i).q i j))^2 =
      -((E₀ i).S (z + (E₀ i).q i j) * (E₀ i).S (z - (E₀ i).q i j)))
    (g₂ : I ⊕ (Bool × Fin 2) → K) (Y : ∀ i, (Labels (upperMarks (I := I))) i → K) (imag : K)
    (ball : ∀ (F : Type) [Field F] [NumberField F], complexBallApproximation F)
    (ℓ : ℕ) [Fact ℓ.Prime] [(Ideal.span {(ℓ : ℤ)}).IsMaximal]
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(ℓ : ℤ)})]
    (Csample ε : ℝ) (hsample : 0 ≤ Csample) (hε : 0 < ε) (pole recvCount awayCount : ℕ)
    (k b : ℕ) (word : FrameWord I (PairIndex I) k)
    (initial : Set ((Fin k → Col I (PairIndex I)) → ℤ))
    (j q : ℕ → ℕ) (pool : ℕ → Finset ℕ) [∀ r, ∀ t : ↥(pool r), Fact t.val.Prime]
    (hk : 2 ≤ k) (hb : 0 < b) (hd : 0 < Fintype.card (Col I (PairIndex I))) :
  let U := Ω₀.adjugate
  let V := manyNodeSplitB Ω₀ Ω₁
  let mark := manyNodeFrameMark βbase γ₀
  let d := (Fintype.card (Col I (PairIndex I)))^k
  let w := tensorPower k (rawFrame U V mark)
  let F := fun r => stageSystem w initial d (level b d) (cutoff b) r (j r)
  let N := fun r => (Q484.Main.sampledIndex (F r) (pool r) (q r))^k
  ∀ [inst : ∀ r, NeZero (N r)] (hdv : ∀ r, ∀ t : ↥(pool r), t.val ∣ N r),
  (∀ᶠ r in atTop, DenseSelectedAt word w initial k ℓ b d r (j r) (q r) (pool r)) →
  let m := fun r => Q484.Main.sampledIndex (F r) (pool r) (q r)
  (∀ (M : ℕ → IntermediateField K L)
                  (hM : ∀ t, FiniteDimensional K (M t)) (hn : ∀ t, Normal K (M t)),
              letI : ∀ t, FiniteDimensional K (M t) := hM
              letI : ∀ t, Normal K (M t) := hn
              letI : ∀ t, NumberField (M t) := fun t => towerNumberField K (M t)
              letI : ∀ t, IsScalarTower ℚ K (M t) := fun t => by infer_instance
              letI : ∀ t, IsGalois K (M t) := fun t => towerGalois K (M t)
              letI : ∀ t, Fintype (M t ≃ₐ[K] M t) := fun t => Fintype.ofFinite _
              ∀ (Q : ∀ t, schemePoints G (Over.mk (fieldSpecMap K (M t))))
                  (hQ : ∀ t, N t • Q t = restrictPoints G (fieldPointArrow K (M t)) R),
                  (∀ t, (M t).fixingSubgroup = divStabilizer K L (N t) (towerPoints K (M t) L G (Q t)) ⊓
                    divStabilizer K L (N t) (0 : fieldRows B₀ L) ⊓ divStabilizer K L (N t) (0 : fieldRows B L)) →
    let fieldPower := Fintype.card (Col I (PairIndex I)) ^ 2 + Fintype.card (Col I (PairIndex I)) + 1 + 7 + 7
    (∀ j, Module.finrank K (M j) ≤ N j ^ fieldPower) ∧
    (∀ [∀ t, NumberField (M t)] [∀ t, IsGalois K (M t)] [∀ t, FiniteDimensional K (M t)]
        [∀ t, IsScalarTower ℚ K (M t)] (muIndex : ℕ → ℕ) (d' : ℕ), Tendsto muIndex atTop atTop → (∀ t, N t ≤ muIndex t ^ d') →
        ∃ C : ℝ, ∀ᶠ t in atTop, 0 < muIndex t ∧ C ≤ (muIndex t : ℝ) ∧
          (Module.finrank ℚ (M t) : ℝ) + Q484.Division.rootDiscr (M t) ≤
            C * ((muIndex t ^ d' : ℕ) : ℝ) ^ (fieldPower + 1) ∧
          Real.logb 2 (Module.finrank ℚ (M t) : ℝ) +
          Real.logb 2 |(NumberField.discr (M t) : ℝ)| / (Module.finrank ℚ (M t) : ℝ) ≤
          ((2 * (d' * (fieldPower + 1) + 1) : ℕ) : ℝ) * Real.logb 2 (muIndex t : ℝ)) ∧
                (∀ (β₀ : ∀ t, killedBy (N t) (schemePoints B₀ (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod (N t) × ZMod (N t))
                   (β : ∀ t, killedBy (N t) (schemePoints B (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod (N t) × ZMod (N t))
                   (c : ∀ t, killedBy (N t) (schemePoints G (Over.mk (fieldSpecMap K (M t)))) ≃+ TorsionCoords I (N t)),
                (let π := fun j => moving.b.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))
                 let φ := (schemeFibreEquiv (L := L) f u v sq).trans
                   (fibreChange b₁ (fun j => mapFieldPoints (L := L) (f j)))
                 BettiMatch W W₀ d₀ d₁ G B B₀ (fun t => ↥(M t)) N b₀ b₁
                   (realizedInjection π (fun j => curveTorusInjection L (curve_torus_multiplication K comult) (i j)) (fun j => curve_torus_exact (curve_torus_multiplication K comult) (i j) (f j) (zero j) (ex j) b₁) φ) (realizedProjection π φ)) β₀ β c →
                ∃ (Q' : ∀ t, schemePoints G (Over.mk (fieldSpecMap K (M t))))
                  (hQ' : ∀ t, N t • Q' t = restrictPoints G (fieldPointArrow K (M t)) R)
                  (c' : ∀ t, killedBy (N t) (schemePoints G (Over.mk (fieldSpecMap K (M t)))) ≃+ TorsionCoords I (N t)),
                (let π := fun j => moving.b.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))
                 let φ := (schemeFibreEquiv (L := L) f u v sq).trans
                   (fibreChange b₁ (fun j => mapFieldPoints (L := L) (f j)))
                 BettiMatch W W₀ d₀ d₁ G B B₀ (fun t => ↥(M t)) N b₀ b₁
                   (realizedInjection π (fun j => curveTorusInjection L (curve_torus_multiplication K comult) (i j)) (fun j => curve_torus_exact (curve_torus_multiplication K comult) (i j) (f j) (zero j) (ex j) b₁) φ) (realizedProjection π φ)) β₀ β c' ∧
                ∀ᶠ r in atTop, ∀ q' : ℕ, 0 < q' →
                    Fintype.card (CurveBoxBlock I)*pole*q' ≤ N r ^ 2 →
                    Fintype.card (CurveBoxBlock I)*recvCount*q' ≤ N r ^ 2 →
                    2*q'*Fintype.card I ≤ ⌊((N r):ℝ)^ε⌋₊ → 2*q' ≤ ⌊((N r):ℝ)^ε⌋₊ →
                    ∃ Wref Wmov : WeierstrassCurve.Affine K,
                    ChainNodeReal (Fintype.equivFin (Col I (PairIndex I))) E₀ Ω₀ Ω₁ βbase γ₀ periods g₂ Y imag
                      (restrictPoints G (fieldPointArrow K (M r)) R) (Q' r) (hQ' r) (c' r) (β₀ r) (β r) Wref Wmov
                      (IsScalarTower.toAlgHom ℚ (M r) ℂ) q' awayCount (smoothR (m r)) Csample (receivingPlaces (M r) place))) →
  chosenWindowNodes W W₀ reference moving G E R f u v sq comult i zero ex U V mark k b word initial j q pool hdv := by
  intro U V mark d w F N inst hdv hs m geometry
  obtain ⟨scale,_⟩ := chainWindowScale hb hs
  obtain ⟨C,z,dMin,exponent,cc,hmin,hde,he',hz,hz',_,_,all⟩ :=
    chainNodeRead (Fintype.equivFin (Col I (PairIndex I))) E₀ Ω₀ Ω₁ βbase γ₀ h₀' hΩ lambdaData etaData periods fw hadd sigma blocks period_eq zeros π period free add g₂ Y imag k b hk hb hd scale Csample hsample hε pole recvCount awayCount
  refine ⟨manyNodeFrameCross (fun i j => (E₀ i).ζ ((E₀ i).q i j)) (fun i j => (E₀ i).q i j),C,z,dMin,exponent,cc,hmin,hde,he',hz,hz',?_⟩
  intro W' M hM hn
  letI : ∀ t, FiniteDimensional K (M t) := hM
  letI : ∀ t, Normal K (M t) := hn
  letI : ∀ t, NumberField (M t) := fun t => towerNumberField K (M t)
  letI : ∀ t, IsScalarTower ℚ K (M t) := fun t => by infer_instance
  letI : ∀ t, IsGalois K (M t) := fun t => towerGalois K (M t)
  letI : ∀ t, Fintype (M t ≃ₐ[K] M t) := fun t => Fintype.ofFinite _
  dsimp only
  intro Q hQ fixing β₀ β c hbetti
  obtain ⟨hdegree,cost,select⟩ := geometry M hM hn Q hQ fixing
  obtain ⟨Q',hQ',c',hbetti',points⟩ := select β₀ β c hbetti
  refine ⟨Q',hQ',c',hbetti',?_⟩
  intro C' h
  filter_upwards [all ball M hM hn hdegree cost ℓ place,hs,points] with r sampled selected real
  obtain ⟨q',hq',_,hpole,hrecv,hmark,hpure,step⟩ := sampled
  obtain ⟨Wref,Wmov,geo⟩ := real q' hq' hpole hrecv hmark hpure
  intro _ haux z' _ _
  obtain ⟨ζ,hζ,eζ⟩ := curveFieldRoot (M r) (N r) (towerPoints K (M r) L G (Q r))
    (by rw [fixing r]; exact le_trans inf_le_left inf_le_left) (IsScalarTower.toAlgHom ℚ (M r) ℂ) (fun _ => rfl)
  exact step _ (Q' r) (hQ' r) (fun g : M r ≃ₐ[K] M r => smul_extendPoints g R) (c' r) (β₀ r) (β r) Wref Wmov
    (IsScalarTower.toAlgHom ℚ (M r) ℂ) geo _ ζ hζ eζ _ (chainWindowIndex selected.sampling haux (hdv r) (C' r) (h r) z')
#print axioms chainChosenNodes
end Q484.JointCrystal
