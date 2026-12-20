import Q484.SingleCrystal.CurveChosenOrders
import Q484.SingleCrystal.ChainChosenTower
import Q484.JointCrystal.ManyNodeSplitUnit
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
  [CharZero L] [DecidableEq K] (Wint : WeierstrassCurve.Affine ℤ) [Module.Finite ℤ (Wint.baseChange ℚ).Point] (W₀ : WeierstrassCurve.Affine K) [(Wint.baseChange K).IsElliptic]

open scoped TensorProduct
local notation "Idx81" => Fin (Module.finrank ℚ (ℚ ⊗[ℤ] WeierstrassCurve.Affine.Point (WeierstrassCurve.baseChange Wint ℚ)))
variable
  [Algebra K ℂ] [IsScalarTower K L ℂ]
  (reference : CurvePresentation W₀ L) (moving : CurvePresentation (Wint.baseChange K) L)

  (G : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G]
  [LocallyOfFiniteType G.hom]

local notation "d₀" => reference.betti
local notation "d₁" => moving.betti
local notation "B" => moving.A.variety
local notation "B₀" => reference.A.variety
local notation "b₀" => reference.b
local notation "b₁" => moving.b

local notation "El" => Point (WeierstrassCurve.baseChange (Wint.baseChange K) L)
local notation "BaseCoord" => moving.betti.basis
local notation "ExtPts" => schemePoints G (Over.mk (fieldSpecMap K L))




open Q484.SingleCrystal Q484.Smooth Q484.Tensor Q484.Compression Q484.MovingCompare Q484.General Q484.Scales
set_option maxHeartbeats 1800000
local instance towerPositive : Fact (0 < (1 : ℚ)) := ⟨one_pos⟩
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
local instance curveTowerOrdersPrimeFact (l : Nat.Primes) : Fact l.val.Prime := ⟨l.property⟩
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
private theorem towerIntegerProjectionRows (I A : Type) [DecidableEq I] [AddCommGroup A] :
    ∃ maps : AddSubgroup ((I → A) →+ A), (∀ i, detectorProjection i ∈ maps) ∧
      ∀ f ∈ maps, ∀ i : I, ∃ n : ℤ, ∀ z : A, f (Pi.single i z) = n • z := by
  let maps : AddSubgroup ((I → A) →+ A) :=
    { carrier := { f | ∀ i : I, ∃ n : ℤ, ∀ z : A, f (Pi.single i z) = n • z }
      zero_mem' := fun _ => ⟨0, fun z => by simp⟩
      add_mem' := by
        intro f g hf hg i
        obtain ⟨n, hn⟩ := hf i
        obtain ⟨m, hm⟩ := hg i
        exact ⟨n + m, fun z => by rw [AddMonoidHom.add_apply, hn, hm, add_smul]⟩
      neg_mem' := by
        intro f hf i
        obtain ⟨n, hn⟩ := hf i
        exact ⟨-n, fun z => by rw [AddMonoidHom.neg_apply, hn, neg_smul]⟩ }
  refine ⟨maps, ?_, fun _ hf => hf⟩
  intro i j
  refine ⟨if i = j then 1 else 0, fun z => ?_⟩
  change (Pi.single j z : I → A) i = _
  by_cases he : i = j <;> simp [Pi.single_apply, he]

def towerGeometry
    (E : Matrix (Fin 2) (Fin 2) ℤ)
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

    (place : Ideal (𝓞 K)) [place.IsMaximal]
    (E₀ : Idx81 ⊕ (Bool × Fin 2) → EllipticChart (Labels (upperMarks (I := Idx81))))
    (Ω₀ Ω₁ : Matrix (Fin 2) (Fin 2) ℂ) (βbase : Idx81 → Fin 2 → ℂ) (γ₀ : PairIndex Idx81 → ℂ)
    (periods : Idx81 ⊕ (Bool × Fin 2) → FW.Periods)
    (g₂ : Idx81 ⊕ (Bool × Fin 2) → K) (Y : ∀ i, (Labels (upperMarks (I := Idx81))) i → K) (imag : K)
    (Csample ε : ℝ) (poleCount recvCount awayCount : ℕ)
    (m N : ℕ → ℕ) [∀ r, NeZero (N r)] : Prop :=
    letI : ∀ j, Mono (show Q484.Mixed.schemeTorus K Unit ⟶ S j from (model j).inc) := fun j => (windowMilneKernel (model j)).1
    letI : ∀ j, IsMonHom (show Q484.Mixed.schemeTorus K Unit ⟶ S j from (model j).inc) := fun j => (model j).hinc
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
                (∀ (β₀ : ∀ t, killedBy (N t) (schemePoints B₀ (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod (N t) × ZMod (N t))
                   (β : ∀ t, killedBy (N t) (schemePoints B (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod (N t) × ZMod (N t))
                   (c : ∀ t, killedBy (N t) (schemePoints G (Over.mk (fieldSpecMap K (M t)))) ≃+ TorsionCoords Idx81 (N t)),
                (let π := fun j => moving.b.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))
                 let φ := (schemeFibreEquiv (L := L) f u vScheme sq).trans
                   (fibreChange b₁ (fun j => mapFieldPoints (L := L) (f j)))
                 BettiMatch (Wint.baseChange K) W₀ d₀ d₁ G B B₀ (fun t => ↥(M t)) N b₀ b₁
                   (realizedInjection π (fun j => curveTorusInjection L (curve_torus_multiplication K (WindowTorus.comult K)) (show Q484.Mixed.schemeTorus K Unit ⟶ S j from (model j).inc)) (fun j => curve_torus_exact (curve_torus_multiplication K (WindowTorus.comult K)) (show Q484.Mixed.schemeTorus K Unit ⟶ S j from (model j).inc) (f j) (windowMilneKernel (model j)).2.1 (windowMilneKernel (model j)).2.2 b₁) φ) (realizedProjection π φ)) β₀ β c →
                ∃ (Q' : ∀ t, schemePoints G (Over.mk (fieldSpecMap K (M t))))
                  (hQ' : ∀ t, N t • Q' t = restrictPoints G (fieldPointArrow K (M t)) R)
                  (c' : ∀ t, killedBy (N t) (schemePoints G (Over.mk (fieldSpecMap K (M t)))) ≃+ TorsionCoords Idx81 (N t)),
                (let π := fun j => moving.b.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))
                 let φ := (schemeFibreEquiv (L := L) f u vScheme sq).trans
                   (fibreChange b₁ (fun j => mapFieldPoints (L := L) (f j)))
                 BettiMatch (Wint.baseChange K) W₀ d₀ d₁ G B B₀ (fun t => ↥(M t)) N b₀ b₁
                   (realizedInjection π (fun j => curveTorusInjection L (curve_torus_multiplication K (WindowTorus.comult K)) (show Q484.Mixed.schemeTorus K Unit ⟶ S j from (model j).inc)) (fun j => curve_torus_exact (curve_torus_multiplication K (WindowTorus.comult K)) (show Q484.Mixed.schemeTorus K Unit ⟶ S j from (model j).inc) (f j) (windowMilneKernel (model j)).2.1 (windowMilneKernel (model j)).2.2 b₁) φ) (realizedProjection π φ)) β₀ β c' ∧
                ∀ᶠ r in atTop, ∀ q' : ℕ, 0 < q' →
                    Fintype.card (CurveBoxBlock Idx81)*poleCount*q' ≤ N r ^ 2 →
                    Fintype.card (CurveBoxBlock Idx81)*recvCount*q' ≤ N r ^ 2 →
                    2*q'*Fintype.card Idx81 ≤ ⌊((N r):ℝ)^ε⌋₊ → 2*q' ≤ ⌊((N r):ℝ)^ε⌋₊ →
                    ∃ Wref Wmov : WeierstrassCurve.Affine K,
                    ChainNodeReal (Fintype.equivFin (Col Idx81 (PairIndex Idx81))) E₀ Ω₀ Ω₁ βbase γ₀ periods g₂ Y imag
                      (restrictPoints G (fieldPointArrow K (M r)) R) (Q' r) (hQ' r) (c' r) (β₀ r) (β r) Wref Wmov
                      (IsScalarTower.toAlgHom ℚ (M r) ℂ) q' awayCount (smoothR (m r)) Csample (receivingPlaces (M r) place)))

universe uD uΓ uR uSha
theorem curveTowerOrders (n : ℤ) (hn : n ≠ 0)
    (E : Matrix (Fin 2) (Fin 2) ℤ)
    (skew : ∀ i j, E i j = -E j i) (unit : IsUnit E.det)
    (P : Idx81 → (Wint.baseChange K).Point)
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))

    {S : PairIndex Idx81 → Over (Spec (.of K))}
    (f : ∀ j, S j ⟶ B)
    (u : G ⟶ (∏ᶜ fun _ : Idx81 => B)) (vScheme : G ⟶ (∏ᶜ S))
    (sq : IsPullback u vScheme (fibreBaseArrow Idx81 B) (fibreTupleArrow f))
    [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]
    [∀ j, IsMonHom (f j)] [∀ k, IsMonHom (u ≫ Pi.π (fun _ : Idx81 => B) k)]
    [∀ j, IsMonHom (vScheme ≫ Pi.π S j)]
    (hb₀ : letI := weierstrassAction W₀ L
           ∀ (g : L ≃ₐ[K] L) y, b₀ (g • y) = g • b₀ y)
    (hb₁ : letI := weierstrassAction (Wint.baseChange K) L
           ∀ (g : L ≃ₐ[K] L) y, b₁ (g • y) = g • b₁ y)
    (emb : moving.A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion emb]
    (hemb : emb ≫ projection (Fin 3) K = moving.A.variety.hom)
    (pole : PairIndex Idx81 → schemePoints B (Over.mk (fieldSpecMap K ℂ)))
    (model : ∀ j, ActionMilneModel (f j) emb (pole j))
    (hgA : milneGoodModel moving.A) (hgB : milneGoodModel reference.A)
    (hetA : milneNormalization L moving.A) (hetB : milneNormalization L reference.A)
    (proj : ((fun k => b₁ (mapFieldPoints (u ≫ Pi.π (fun _ : Idx81 => B) k)
      (restrictPoints G (fieldPointArrow K L) R)))) =
      fun j => weierstrassBasePoint (Wint.baseChange K) L (P j))
    (weilA : WindowWeil (Wint.baseChange K) L) (weilB : WindowWeil W₀ L)
    (comparison : ∀ l : Nat.Primes, ∀ (x y : killedBy l.val El),
      x.val = (periodTower (Wint.baseChange K) L moving.betti.exp moving.betti.Λ moving.betti.hexp moving.betti.hinj moving.betti.exactness moving.betti.ha).val l 0 0 →
      y.val = (periodTower (Wint.baseChange K) L moving.betti.exp moving.betti.Λ moving.betti.hexp moving.betti.hinj moving.betti.exactness moving.betti.ha).val l 0 1 →
      algebraMap L ℂ (((weilA.e l.val l.property.ne_zero x y).val.toMul) : L) =
        Complex.exp (2 * Real.pi * Complex.I * ((-E 0 1 : ℤ) : ℂ) / l.val))
    (D : ∀ l : Nat.Primes, ∀ j : PairIndex Idx81, WindowRigidSection l.val (weierstrassBasePoint (Wint.baseChange K) L (P j.val.2))
      ⟨moving.tower P l 0 j.val.2, moving.start P l j.val.2⟩
      (weierstrassKernel_base (Wint.baseChange K) L l.val (P j.val.2)) (curveTorusInjection L (curve_torus_multiplication K (WindowTorus.comult K)) (show Q484.Mixed.schemeTorus K Unit ⟶ S j from (model j).inc)) (moving.b.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))) (weilA.e l.val l.property.ne_zero))

    (image : (moving.betti.tate.range.FiniteIndex ∧
      ∃ A : ∀ p : Nat.Primes, Mat2 ℚ_[p.val],
        (∀ (p : Nat.Primes) (t : ℚ_[p.val]), A p ≠ t • (1 : Mat2 ℚ_[p.val])) ∧
        ∀ p g, A p * (algebraMap ℤ_[p.val] ℚ_[p.val]).mapMatrix (reference.betti.tate g p).val =
          (algebraMap ℤ_[p.val] ℚ_[p.val]).mapMatrix (reference.betti.tate g p).val * A p) ∨
      (moving.betti.sameDetTate d₀ (moving.betti.weilDetOfPerfect d₀ (weilA.pairings weilB moving.betti reference.betti))).range.FiniteIndex)
    (mult : ℕ) (hmult : 0 < mult)
    (hP : P = fun i => Q484.Signed.toK Wint K (mult • Q484.Signed.windowBernardiLift (Wint.baseChange ℚ) (windowIntegralEquiv Wint) i))
    (bertrand : ∃ H : AddSubgroup (Idx81 → El),
      (∃ m : ℕ, 0 < m ∧ m • (fun i => weierstrassBasePoint (Wint.baseChange K) L (P i)) ∈ H) ∧
      (H ≠ ⊤ → ∃ c : Idx81 → ℤ, c ≠ 0 ∧ ∀ x ∈ H, ∑ i, c i • x i = 0) ∧
      (letI : TopologicalSpace El := ⊥
                ∃ V : Set (adelicTate Idx81 El), IsOpen V ∧
                  ((adelicKummerMap (Wint.baseChange K) L P (moving.tower P) (moving.start P) (moving.step P)).range : Set (adelicTate Idx81 El)) =
                    V ∩ {x | ∀ l n, x.val l n ∈ H}))
    [IsAlgClosure K L]
    (ball : ∀ (F : Type) [Field F] [NumberField F], Q484.Local.complexBallApproximation F)

    {T₀ : Type} [NontriviallyNormedField T₀] [CharZero T₀] [IsUltrametricDist T₀] [CompleteSpace T₀]
    (prime : ℕ) [Fact prime.Prime] [NormedAlgebra ℚ_[prime] T₀] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})]
    (mp : MarkIndex Idx81 (PairIndex Idx81) → T₀) (Bcr : Matrix (Fin 2) (Fin 2) T₀)
    (E₀ : Idx81 ⊕ (Bool × Fin 2) → EllipticChart (Labels (upperMarks (I := Idx81))))
    (Ω₀ Ω₁ : Matrix (Fin 2) (Fin 2) ℂ) (βbase : Idx81 → Fin 2 → ℂ) (γ₀ : PairIndex Idx81 → ℂ)
    (h₀' : Ω₀.det = modeTau) (hΩ : Ω₁.det = modeTau)
    (lambdaData etaData : Idx81 ⊕ (Bool × Fin 2) → ℤ × ℤ →+ ℂ)
    (periods : Idx81 ⊕ (Bool × Fin 2) → FW.Periods)
    (fw : ∀ i, FW.OneVariable (periods i) (hpPoleMarks (E₀ i) i)) (hadd : ∀ i, FW.Addition (periods i) (E₀ i) i (hpPoleMarks (E₀ i) i))
    (sigmaPeriods : ∀ i, SigmaPeriods (E₀ i).S (lambdaData i) (etaData i))
    (blocks : ∀ i : Idx81 ⊕ (Bool × Fin 2), manyNodeSplitOmega Ω₀ Ω₁ i = twistPeriods (lambdaData i) (etaData i))
    (period_eq : ∀ i k, lambdaData i k = FW.period (periods i) k)
    (zeros : ∀ i z, (E₀ i).S z = 0 → ∃ k, z = FW.period (periods i) k)
    {Aπ : Idx81 ⊕ (Bool × Fin 2) → Type*} [∀ i, AddCommGroup (Aπ i)] (π : ∀ i, ℂ →+ Aπ i)
    (period : ∀ i k, π i (FW.period (periods i) k) = 0)
    (free : ∀ i, LinearIndependent ℤ (fun j => π i ((E₀ i).q i j)))
    (add : ∀ i j z, (E₀ i).S z ≠ 0 → ((E₀ i).X z - (E₀ i).X ((E₀ i).q i j)) *
      ((E₀ i).S z * (E₀ i).S ((E₀ i).q i j))^2 =
      -((E₀ i).S (z + (E₀ i).q i j) * (E₀ i).S (z - (E₀ i).q i j)))
    (g₂ : Idx81 ⊕ (Bool × Fin 2) → K) (Y : ∀ i, (Labels (upperMarks (I := Idx81))) i → K) (imag : K)
    (Csample ε : ℝ) (hsample : 0 ≤ Csample) (hε : 0 < ε) (poleCount recvCount awayCount : ℕ)
    {F₀ : Type} [Field F₀] [CharZero F₀] [Algebra F₀ T₀] [Algebra.IsAlgebraic ℚ F₀] [IsScalarTower ℚ F₀ T₀]
    {N : Type} [AddCommGroup N] [Module T₀ N]
    {s : Basis (Fin 2) T₀ N} {v : N →ₗ[T₀] N}
    (A : Matrix (Fin 2) (Fin 2) F₀) (a : ℤ)
    (det : Bcr.det = 1)
    (inter : A.map (algebraMap F₀ T₀) * Bcr = Bcr * (LinearMap.toMatrix s s v).transpose)
    (ht : A.trace = (a : F₀)) (hd : A.det = (prime : F₀))
    (t : Idx81 → T₀)
    [AddGroup.FG (Wint.map (Int.castRingHom ℚ)).Point] (hW : Wint.Δ ≠ 0)
    (addition : rankAdditionSource) (localLog : rankLongSource)
    (lattice : ∀ g₂ g₃ : ℂ, g₂^3 - 27*g₃^2 ≠ 0 → ∃ L : PeriodPair, L.g₂ = g₂ ∧ L.g₃ = g₃)
    (sigma : rankSigmaSource)
    (logUnit : T₀ˣ →* Multiplicative T₀) (hg : NormalizedLog prime (RingHom.id T₀) logUnit)
    (hdiv : (standardWindowBernardi Wint ⟨prime,Fact.out⟩ hW addition localLog lattice sigma T₀ logUnit hg).bound ∣ mult)
    {Γ : Type} (planes : Q484.Spectral.PlanarInput Γ)


    (hmp : mp = scaledMarks (n : T₀)
      (fun i j => if j = 0 then (standardWindowBernardi Wint ⟨prime,Fact.out⟩ hW addition localLog lattice sigma T₀ logUnit hg).Q (mult • (actualWindowBasis (Wint.baseChange ℚ) (Equiv.refl _)) i) else t i) (fun j : PairIndex Idx81 =>
        let x := mult • windowBernardiLift (Wint.baseChange ℚ) (windowIntegralEquiv Wint) j.val.1
        let y := mult • windowBernardiLift (Wint.baseChange ℚ) (windowIntegralEquiv Wint) j.val.2
        let den := fun z : Pts Wint => (Nat.sqrt (bernardiX z).den : T₀)
        bernardiUpperLog logUnit
          (den (x+y)*(standardWindowBernardi Wint ⟨prime,Fact.out⟩ hW addition localLog lattice sigma T₀ logUnit hg).sigma x*(standardWindowBernardi Wint ⟨prime,Fact.out⟩ hW addition localLog lattice sigma T₀ logUnit hg).sigma y/(den x*den y*(standardWindowBernardi Wint ⟨prime,Fact.out⟩ hW addition localLog lattice sigma T₀ logUnit hg).sigma (x+y))) + t j.val.1 * (standardWindowBernardi Wint ⟨prime,Fact.out⟩ hW addition localLog lattice sigma T₀ logUnit hg).Q (windowBernardiIncl (Wint.baseChange ℚ) (windowIntegralEquiv Wint) y)))
    (data :
      let U := Ω₀.adjugate
      let V := manyNodeSplitB Ω₀ Ω₁
      let mark := manyNodeFrameMark βbase γ₀
      ∀ (p : MvPolynomial (MarkIndex Idx81 (PairIndex Idx81) ⊕ (Fin 2 × Fin 2)) ℚ)
        (anchor : MarkIndex Idx81 (PairIndex Idx81) ⊕ Fin 5 → ℕ), anchorValue p anchor ≠ 0 →
        let k := 2 * degreeBound p
        let d := (Fintype.card (Col Idx81 (PairIndex Idx81)))^k
        let w := tensorPower k (rawFrame U V mark)
        let word : FrameWord Idx81 (PairIndex Idx81) k := fun _ => .scalar
        let initial := symmetryForms (Col Idx81 (PairIndex Idx81)) k
        let b := 100*d*k
        2 ≤ k → 0 < b →
        let l := prime
          ∀ (j q : ℕ → ℕ) (pool : ℕ → Finset ℕ),
            Tendsto (fun r => Q484.Main.stageSize d (level b d r) (j r)) atTop atTop →
            Tendsto (fun r => Q484.Scales.degree b r (j r)) atTop atTop →
            (∀ᶠ r in atTop, DenseSelectedAt word w initial k l b d r (j r) (q r) (pool r)) →
            (∀ᶠ r in atTop, pool r = Q484.Main.primeWindowSet (window b r (j r))) →
            Tendsto (fun r => window b r (j r)) atTop atTop →
            (∀ᶠ r in atTop, ∀ l ∈ pool r, window b r (j r) ≤ l) →
            let F := fun r => stageSystem w initial d (level b d) (cutoff b) r (j r)
            let m := fun r => Q484.Main.sampledIndex (F r) (pool r) (q r)
            let N := fun r => (m r)^k
            PaperScale m (fun r => degree b r (j r)) →
            (∀ᶠ r in atTop, degree b r (j r) ≤ (∏ t ∈ pool r, t) ∧
              Q484.Main.stageSize d (level b d r) (j r) ≤ m r ∧
              m r ≤ 2 * Q484.Main.stageSize d (level b d r) (j r) ∧ ¬ l ∣ m r) →
            ∀ [∀ r, ∀ t : ↥(pool r), Fact t.val.Prime] [∀ r, NeZero (N r)],
            ∀ (hdv : ∀ r, ∀ t : ↥(pool r), t.val ∣ N r),
            towerGeometry Wint W₀ reference moving G E R f u vScheme sq emb hemb pole model place E₀ Ω₀ Ω₁ βbase γ₀ periods g₂ Y imag Csample ε poleCount recvCount awayCount m N ∧
            ∃ (D : ℕ) (cost : ℝ) (α β C D₀ : ℝ) (ef ep en nv cap : ℕ),
              0 < β ∧ 0 ≤ C ∧ β+C+3 < D₀ ∧ 0 < D ∧ 0 < α ∧ α < 1/(b:ℝ) ∧ ∀ᶠ r in atTop,
              prevBits b r (j r) ≤ (m r)^3 →
              ∀ v ∈ equationSpace ℂ (F r), ‖w - v‖ ≤ ((2:ℝ)^((m r / 2)^5))⁻¹ →
              ∀ h : ∀ i, anchor i < (m r)^D,
              ∃ (c : Node Idx81 (PairIndex Idx81) ((m r)^D) → Cross Idx81 (PairIndex Idx81) ℂ) (c₀ z : Cross Idx81 (PairIndex Idx81) T₀),
                WindowDyadicRows prime place k ef ep en nv cap β C D₀ cost
                  (upperQ α (m r) (degree b r (j r)))
              p mp Bcr U (F r) (m r) (fun i => ⟨anchor i,h i⟩) c c₀ z)
    (dual : Type uD) [AddCommGroup dual] [Module (PowerSeries ℤ_[prime]) dual]
    (col : Fin 2 → dual →ₗ[PowerSeries ℤ_[prime]] PowerSeries ℤ_[prime])
    {Γ₁ : Type uΓ} {coeffs : Type uR} {target : Type*} [Group Γ₁] [TopologicalSpace Γ₁] [AddCommGroup coeffs]
    [DistribMulAction Γ₁ coeffs] [TopologicalSpace coeffs] [IsTopologicalAddGroup coeffs]
    [AddCommGroup target] (away : AddSubgroup (Γ₁ → coeffs)) (locInf : (Γ₁ → coeffs) → target)
    (hloc : ∀ a b, a ∈ signedCocycles Γ₁ coeffs → b ∈ signedCocycles Γ₁ coeffs →
      locInf (a + b) = locInf a + locInf b)
    (tate : dual →+ target →+ AddCircle (1 : ℚ))
    (hz : ∀ m, locInf (signedCoboundary Γ₁ coeffs m) = 0)
    (σ : ∀ i, ↥(selmerSignedGroup away locInf tate (col i) hloc) ≃+
      ↥(selmerSignedGroup away locInf tate (col i) hloc))
    [∀ i, Module (PowerSeries ℤ_[prime]) (KummerChar (selmerSignedGroup away locInf tate (col i) hloc))]
    (ξ : Fin 2 → PowerSeries ℤ_[prime]) (Sha : Type uSha) [Nonempty Sha]
    (hp : 2 < prime) (ha : (prime : ℤ) ∣ a)
    [Module (PowerSeries ℤ_[prime]) (KummerChar (selmerStrictGroup away locInf hloc))]
    (perfect : Function.Surjective tate) (hr : 0 < (Module.finrank ℤ (Wint.baseChange ℚ).Point)) 
    [IsAlgClosed T₀]
    (run : signedRowOrdersFrob (Wint.baseChange ℚ) prime a dual col away locInf hloc tate hz σ ξ Sha hp ha perfect hr) :
    let chosen := standardWindowBernardi Wint ⟨prime,Fact.out⟩ hW addition localLog lattice sigma T₀ logUnit hg
    signedRowAt (Wint.baseChange ℚ) prime a dual col away locInf hloc tate hz σ ξ Sha hp ha perfect hr (F₀:=F₀) s v
      (algebraMap ℚ_[prime] T₀) chosen.Q chosen.T chosen.hs := by

  have hu : Ω₀.adjugate.det ≠ 0 := by simpa [Matrix.det_adjugate,h₀'] using tau_ne
  have hv := manyNodeSplitB_det Ω₀ Ω₁ h₀' hΩ
  refine curveChosenOrders (s:=s) (v:=v) Wint W₀ reference moving G n hn E skew unit P R f u vScheme sq hb₀ hb₁
    emb hemb pole model hgA hgB hetA hetB proj weilA weilB comparison D image mult hmult hP bertrand ball
    prime place mp Bcr Ω₀.adjugate (manyNodeSplitB Ω₀ Ω₁) (manyNodeFrameMark βbase γ₀)
    A a det inter ht hd t hW addition localLog lattice sigma logUnit hg hdiv planes hmp hu hv ?_
    dual col away locInf hloc tate hz σ ξ Sha hp ha perfect hr run
  letI : ∀ j, Mono (show Q484.Mixed.schemeTorus K Unit ⟶ S j from (model j).inc) := fun j => (windowMilneKernel (model j)).1
  letI : ∀ j, IsMonHom (show Q484.Mixed.schemeTorus K Unit ⟶ S j from (model j).inc) := fun j => (model j).hinc
  haveI : (Ideal.span {(prime : ℤ)}).IsMaximal := intPrime_isMaximal (Fact.out : prime.Prime)
  have hind : LinearIndependent ℤ P := by
    rw [hP]
    exact Q484.Signed.windowBernardiToKIndependent (Wint.baseChange ℚ) (windowIntegralEquiv Wint) K mult hmult
  obtain ⟨H, multiple, detector, relative⟩ := bertrand
  have hH := curveKummerRowFull (W := Wint.baseChange K) P hind H multiple detector
  obtain ⟨maps, rowProj, nonCM⟩ := towerIntegerProjectionRows Idx81 El
  dsimp only
  intro p anchor ha' hk hb j q pool ht' hdeg sel he hw lower scale bounds instP instN hdv
  refine ⟨?_, (data p anchor ha' hk hb j q pool ht' hdeg sel he hw lower scale bounds hdv).2⟩
  exact chainChosenTower (Wint.baseChange K) W₀ reference moving G E skew unit P R f u vScheme sq hb₀ hb₁
    (WindowTorus.comult K) (fun j => (show Q484.Mixed.schemeTorus K Unit ⟶ S j from (model j).inc))
    (fun j => (windowMilneKernel (model j)).2.1) (fun j => (windowMilneKernel (model j)).2.2)
    emb hemb (fun j => windowMilneSections (model j)) hgA hgB hetA hetB proj
    (fun l => weilA.e l.val l.property.ne_zero) (fun l => weilA.alt l.val l.property.ne_zero)
    comparison weilA.kernel (fun l j => (D l j).geometry (moving.div l.val l.property.pos))
    (weilA.pairings weilB moving.betti reference.betti) image H hind multiple maps rowProj nonCM
    (fun h => (h hH).elim) relative E₀ Ω₀ Ω₁ βbase γ₀ h₀' hΩ lambdaData etaData periods fw hadd
    sigmaPeriods blocks period_eq zeros π period free add g₂ Y imag ball prime place Csample ε hsample hε
    poleCount recvCount awayCount (2 * degreeBound p) _ (fun _ => .scalar) (symmetryForms (Col Idx81 (PairIndex Idx81)) (2 * degreeBound p)) j q pool hk hb (by exact Fintype.card_pos) hdv sel hw lower (data p anchor ha' hk hb j q pool ht' hdeg sel he hw lower scale bounds hdv).1

#print axioms curveTowerOrders
end Q484.JointCrystal
