import Q484.SignedDirection.InjectActualOrbit
import Q484.SignedDirection.InjectActualJoint
namespace Q484.Signed
open Module Matrix PowerSeries Q484.Height Q484.HeightGrid
open scoped Matrix Classical TensorProduct
variable (Wq : WeierstrassCurve.Affine ℚ) [Module.Finite ℤ Wq.Point]
local notation "MW" => (ℚ ⊗[ℤ] Wq.Point)
local notation "tors" => (Nat.card (Submodule.torsion ℤ Wq.Point))
local notation "rkMW" => (finrank ℤ Wq.Point)
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

theorem simultaneousDirections82_injective_lines {L : Type} {p : ℕ} [Fact p.Prime] [Field L] [CharZero L]
    (q : Wq.Point →+ ℚ_[p]) {height : Wq.Point → ℚ_[p]} (incl : ℚ_[p] →ₐ[ℚ] L)
    {localHeight : Wq.Point → ℚ_[p]} (hhgt : BernardiNormalized localHeight height)
    (base : Basis (Fin (finrank ℤ Wq.Point)) ℤ (Wq.Point ⧸ Submodule.torsion ℤ Wq.Point))
    (points : Fin (finrank ℤ Wq.Point) → Wq.Point)
    (lifted : ∀ i, (Submodule.torsion ℤ Wq.Point).mkQ (points i) = base i)
    (inj : SimultaneousDirections82 Wq q incl hhgt base points lifted)
    {W : Type} [AddCommGroup W] [Module L W]

    (ω η : W) (e : W ≃ₗ[L] (Fin 2 → L)) (heω : e ω = ![1,0]) (heη : e η = ![0,1])
    (d : L) (hd : d ≠ 0)
    (pair : W →ₗ[L] W →ₗ[L] L) (pω : pair ω ω = 0) (pη : pair η η = 0)
    (pωη : pair ω η = d) (pηω : pair η ω = -d)
    : ∃ R : Submodule ℚ MW → W,
      (∀ U : Submodule ℚ MW, regulatorPairing (mordellLog q incl) (mordellHeight hhgt incl)
        ω η pair (Module.finBasis ℚ U) (R U) 1) ∧
      (∀ U : Submodule ℚ MW, U ≠ ⊥ → R U ≠ 0) ∧
      (∀ {κ : Type} [Fintype κ] [DecidableEq κ] {U : Submodule ℚ MW}
        (c : Basis κ ℚ U), U ≠ ⊥ → ∀ x : W, ∀ m : L, m ≠ 0 →
        regulatorPairing (mordellLog q incl) (mordellHeight hhgt incl) ω η pair c x m →
        ∃ t : L, t ≠ 0 ∧ x = t • R U) ∧
      Function.Injective (fun U : {U : Submodule ℚ MW // U ≠ ⊥} =>
        Submodule.span L ({R U.val} : Set W)) := by
  obtain ⟨R, hR, hn, hc, hi⟩ := inj ω η e heω heη d hd pair pω pη pωη pηω
  refine ⟨R, hR, hn, hc, ?_⟩
  intro U V heq
  apply Subtype.ext
  apply (hi U.val V.val U.property V.property).mp
  change Submodule.span L ({R U.val} : Set W) = Submodule.span L ({R V.val} : Set W) at heq
  have hm : R U.val ∈ Submodule.span L ({R V.val} : Set W) := by
    rw [← heq]
    exact Submodule.subset_span (Set.mem_singleton _)
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hm
  refine ⟨a, ?_, ha.symm⟩
  intro hz
  apply hn U.val U.property
  rw [← ha, hz, zero_smul]

#print axioms simultaneousDirections82_injective_lines
end Q484.Signed

open IsDedekindDomain
open Q484.HeightGrid.Direct Q484.Signed Q484.Main Q484.Readout Q484.Crystal
open Q484.HeightGrid
open NumberField IsLocalRing
open CategoryTheory.Limits
open Filter Q484.Criterion
open scoped Classical
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option Elab.async false
set_option maxHeartbeats 13500000
set_option backward.isDefEq.respectTransparency true

variable {L I : Type} [Field L] [NumberField L] [Fintype I] [LinearOrder I]

open Real WeierstrassCurve.Affine
open Q484.Crystal Q484.Height
open Q484.Height.MarkedProjection
open Q484.Height.ComplexFactor
variable [Nonempty I] 
local instance sectionLines22FinalLabFinite : ∀ i, Fintype (Labels (upperMarks (I:=I)) i) := modeLabelsFintype
local notation "Ku" => (upperMarks (I:=I))
local notation "Idx" => (I ⊕ (Bool × Fin 2))
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
open Q484.Division IsDedekindDomain
open Q484.HeightDisk Q484.Height.MarkedUnit
open Q484.HeightGrid
variable [Algebra L ℂ]
open Q484.Scales Filter
open Q484.Height.IntegralTorus
open Q484.Height.MarkedProjectionData
open Q484.CompareFull Q484.MovingCompare Q484.Readout Q484.Upper
open Q484.Main Q484.Curve
variable [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
open Q484.Tensor Q484.Quant Q484.OnePlaceFull Q484.Smooth Q484.Arch Q484.Criterion
open Q484.Mixed Q484.TraceNext Q484.TraceFull Q484.Spectral Q484.General Q484.Corners Q484.Compression
open Q484.ChartPhysical Q484.FourierCut Q484.OneEquation Q484.TraceComplex Q484.ExtensionsFull
open scoped NumberField
open Q484.HeightFull.MarkedArchClassical
open CategoryTheory.Limits Q484.HeightComplex
open Q484.Signed Q484.Stopping Q484.QuantTheta Q484.Perimeter IsLocalRing
open scoped CategoryTheory.Obj
set_option quotPrecheck false
local notation "labelPair" => (fun (i : I) (j : upperMarks i) => (⟨(i,j.val),j.property⟩ : PairIndex I))
noncomputable local instance (priority := high) sectionLines22FinalDecidable {B : Type} [Field B] [Algebra L B]
    (F : IntermediateField L B) : DecidableEq F := fun a b => Classical.propDecidable (a = b)
attribute [-instance] IntermediateField.instSMulSubtypeMem in
open Q484.HeightGrid.Direct IntermediateField
set_option synthInstance.maxHeartbeats 350000
open Q484.CompareFull.Split Q484.Signed.Direct Q484.PositiveSection Q484.JointCrystal
local instance sectionLines22FinPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
set_option maxRecDepth 8000
set_option synthInstance.maxSize 8192
attribute [local instance] Q484.JointCrystal.WindowTorus.group
variable (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes) (hW : W.Δ ≠ 0)
local notation "g₂W" => (algebraMap ℚ L ((W.c₄ : ℚ)/12))
local notation "g₃W" => (algebraMap ℚ L ((W.c₆ : ℚ)/216))
local notation "SW" => (markedShort g₂W g₃W)

open Q484.Height.MarkedUnit Q484.Height.IntegralTorus Q484.Height.MarkedProjectionData Q484.HeightComplex
open Q484.Curve Q484.Division
open scoped NumberField

open scoped TensorProduct
open Q484.Scales Q484.Mixed Topology
open Q484.JointCrystal
attribute [local instance] ActionJinModel.group ActionJinModel.comm
set_option synthInstance.maxHeartbeats 350000

open Q484.MovingCompare
local notation "Wp" => WeierstrassCurve.map W (Int.castRingHom ℚ_[p.val])
open MvPolynomial
local notation "Kbar" => AlgebraicClosure ℚ

open Module
include hW in
theorem rank64SourceDirectionLines22
    [AddGroup.FG (W.map (Int.castRingHom ℚ)).Point]
    (regular : rankProjectiveRegularAddition)
    (lattice : entry75LatticeExistence)
    [Fintype (Col (Fin (finrank ℚ (ℚ ⊗[ℤ] (W.map (Int.castRingHom ℚ)).Point))) (PairIndex (Fin (finrank ℚ (ℚ ⊗[ℤ] (W.map (Int.castRingHom ℚ)).Point)))))] [DecidableEq (Col (Fin (finrank ℚ (ℚ ⊗[ℤ] (W.map (Int.castRingHom ℚ)).Point))) (PairIndex (Fin (finrank ℚ (ℚ ⊗[ℤ] (W.map (Int.castRingHom ℚ)).Point)))))]
    (base : Basis (Fin (finrank ℤ (W.map (Int.castRingHom ℚ)).Point)) ℤ ((W.map (Int.castRingHom ℚ)).Point ⧸ Submodule.torsion ℤ (W.map (Int.castRingHom ℚ)).Point))
    (points : Fin (finrank ℤ (W.map (Int.castRingHom ℚ)).Point) → (W.map (Int.castRingHom ℚ)).Point)
    (lifted : ∀ i, (Submodule.torsion ℤ (W.map (Int.castRingHom ℚ)).Point).mkQ (points i) = base i)
    (Cp : Type) [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp]
    [IsAlgClosed Cp] [IsUltrametricDist Cp] [NormedAlgebra ℚ_[p.val] Cp]
    (principal : PicIdealPrincipalExtension)
    (scalar : RankMilneScalarSource picMilneTranslatedRegular)
    (unique : RankMilneLatticeUnique) (unif : entry75ShortUniformization)
    (fw : ∀ (M : Type) [Field M] [NumberField M], complexBallApproximation M)
    (multiply : ActionRankMilneMultiplication)
    (tests : Set Q484.Spectral.ImageTarget)
    (ord : tests ⊆ Q484.OneEquation.ordinaryTargets)
    (boundary : Q484.Spectral.unitTerminalFlux tests)
    (plane : ∃ T : Q484.Spectral.ImageTarget, T.ordinary ∧ ∃ p : ℝ × ℝ → T.Y,
      ∀ x y, T.dist (p x) (p y) = Q484.Spectral.cartesianLength x y)
    (sources : ∀ (L : IntermediateField ℚ Kbar) [NumberField L] [Algebra L ℂ]
      [IsGalois L Kbar],
      let g₂ := algebraMap ℚ L ((W.c₄ : ℚ)/12)
      let g₃ := algebraMap ℚ L ((W.c₆ : ℚ)/216)
      (∀ C : AbelianVariety L, PicIdealMilne65 C) ∧ 
      ActionComplement L ∧ ActionIsogenyInverse L ∧
      (∀ (B : AbelianVariety L) (R : B.points), ActionCDLower B R Kbar) ∧
      ActionRankMilneExtension L ∧ ActionRankLimit L ∧
      PicBostData g₂ g₃) :
    letI top : ∀ q, TopologicalSpace (bernardiFibre W q) := rankProjectiveTopology W
    let P := fun i => points (finCongr (mordell_finrank (W.map (Int.castRingHom ℚ)).Point) i)
    ∃ (R : PowerSeries ℚ) (d : SigmaFormalChart (bernardiCurve W) R)
      (q : (W.map (Int.castRingHom ℚ)).Point →+ ℚ_[p.val])
      (l : ℚ_[p.val]ˣ →* Multiplicative ℚ_[p.val])
      (h : (W.map (Int.castRingHom ℚ)).Point → ℚ_[p.val]),
      (∀ᶠ A in comap (bernardiActualPoint W p.val) (𝓝 0),
        q A = bernardiActualLog W p.val d (bernardiActualPoint W p.val A)) ∧
      NormalizedLog p.val (RingHom.id ℚ_[p.val]) l ∧
      let R₀ := PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R
      let norm := BernardiNormalized (bernardiHeight (bernardiLogValue l) bernardiX
        (fun B => bernardiSum R₀ (q B)))
      (∃ m : ℕ, 0 < m ∧ ∀ n : ℕ, 0 < n → m ∣ n → ∀ A,
        q A = bernardiActualLog W p.val d (bernardiActualPoint W p.val (n • A)) / (n : ℚ_[p.val])) ∧
      (∀ q' : (W.map (Int.castRingHom ℚ)).Point →+ ℚ_[p.val],
        (∀ᶠ A in comap (bernardiActualPoint W p.val) (𝓝 0),
          q' A = bernardiActualLog W p.val d (bernardiActualPoint W p.val A)) → q' = q) ∧
      ∃ hh : norm h, (∀ h', norm h' → h' = h) ∧
      ∀ {L : Type} [Field L] [CharZero L] (incl : ℚ_[p.val] →ₐ[ℚ] L),
        ∀ {D : Type} [AddCommGroup D] [Module L D]

    (omegaVec etaVec : D) (e : D ≃ₗ[L] (Fin 2 → L)) (heomegaVec : e omegaVec = ![1,0]) (heetaVec : e etaVec = ![0,1])
    (d : L) (hd : d ≠ 0)
    (pair : D →ₗ[L] D →ₗ[L] L) (pomegaVec : pair omegaVec omegaVec = 0) (petaVec : pair etaVec etaVec = 0)
    (pomegaVecetaVec : pair omegaVec etaVec = d) (petaVecomegaVec : pair etaVec omegaVec = -d)
   , ∃ R : Submodule ℚ (ℚ ⊗[ℤ] (W.map (Int.castRingHom ℚ)).Point) → D,
      (∀ U : Submodule ℚ (ℚ ⊗[ℤ] (W.map (Int.castRingHom ℚ)).Point), regulatorPairing (mordellLog q incl) (mordellHeight hh incl)
        omegaVec etaVec pair (Module.finBasis ℚ U) (R U) 1) ∧
      (∀ U : Submodule ℚ (ℚ ⊗[ℤ] (W.map (Int.castRingHom ℚ)).Point), U ≠ ⊥ → R U ≠ 0) ∧
      (∀ {κ : Type} [Fintype κ] [DecidableEq κ] {U : Submodule ℚ (ℚ ⊗[ℤ] (W.map (Int.castRingHom ℚ)).Point)}
        (c : Basis κ ℚ U), U ≠ ⊥ → ∀ x : D, ∀ m : L, m ≠ 0 →
        regulatorPairing (mordellLog q incl) (mordellHeight hh incl) omegaVec etaVec pair c x m →
        ∃ t : L, t ≠ 0 ∧ x = t • R U) ∧
      Function.Injective (fun U : {U : Submodule ℚ (ℚ ⊗[ℤ] (W.map (Int.castRingHom ℚ)).Point) // U ≠ ⊥} =>
        Submodule.span L ({R U.val} : Set D)) := by
  letI top : ∀ w, TopologicalSpace (bernardiFibre W w) := rankProjectiveTopology W
  intro P
  obtain ⟨R,d,q,l,h,eq,hl,mult,uniqueLog,hh,uniq,directions⟩ :=
    rankStopWaveSectionSimultaneous82 W p hW regular lattice base points lifted Cp
      principal scalar unique unif fw multiply tests ord boundary plane (by
        intro _ F _ _ _ _ _ _ _ _
        exact sources F)
  refine ⟨R,d,q,l,h,eq,hl,mult,uniqueLog,hh,uniq,?_⟩
  intro L _ _ incl
  exact simultaneousDirections82_injective_lines (W.map (Int.castRingHom ℚ)) q incl hh base points lifted (directions incl).1

#print axioms rank64SourceDirectionLines22
end Q484.HeightFull


