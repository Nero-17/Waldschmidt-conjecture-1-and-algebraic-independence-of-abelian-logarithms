import Q484.SignedDirection.SpecialInitialChange35
namespace Q484.Signed
open Q484.Mixed Module Matrix PowerSeries Q484.Height Q484.HeightGrid
open scoped Matrix Classical TensorProduct
variable (Wq : WeierstrassCurve.Affine ℚ) [Module.Finite ℤ Wq.Point]
local notation "MW" => (ℚ ⊗[ℤ] Wq.Point)
local notation "tors" => (Nat.card (Submodule.torsion ℤ Wq.Point))
local notation "rkMW" => (finrank ℤ Wq.Point)
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

def SpecialInitialChangeTarget35
    {L : Type} {p : ℕ} [Fact p.Prime] [Field L] [CharZero L]
    (base : Basis (Fin (finrank ℤ Wq.Point)) ℤ (Wq.Point ⧸ Submodule.torsion ℤ Wq.Point))
    (points : Fin (finrank ℤ Wq.Point) → Wq.Point)
    (lifted : ∀ i, (Submodule.torsion ℤ Wq.Point).mkQ (points i) = base i)
    (incl : ℚ_[p] →ₐ[ℚ] L) (q : Wq.Point →+ ℚ_[p]) {height : Wq.Point → ℚ_[p]}
    {localHeight : Wq.Point → ℚ_[p]} (hhgt : BernardiNormalized localHeight height)
    (l : ℚ_[p]ˣ →* Multiplicative ℚ_[p]) : Prop :=
  ∀ {W Sha : Type} (hp₂ : 2 < p) (ap : ℤ) (hap : (p : ℤ) ∣ ap)
    [AddCommGroup W] [Module L W] [Nonempty Sha] [IsAlgClosed L]
    (U₀ : Submodule ℚ MW) (hne₀ : U₀ ≠ ⊥)
    (d : L) (hd : d ≠ 0)
    (φ : ℤ_[p] →+* L) (hφ : Function.Injective φ) (series : ℕ → W) (Z : Fin 2 → PowerSeries L) (F : Module.End L W)
    (coord : W ≃ₗ[L] (Fin 2 → L))
    {I : Type} (bad : Finset I) (tam : I → ℕ) (hc : ∀ i ∈ bad, 0 < tam i)
    (fin : Finite Sha)
    (low : ∀ k < Fintype.card (Fin (finrank ℚ MW)), series k = 0)
    (g : PowerSeries ℤ_[p])
    (K : Type) [Field K] [CharZero K] [Algebra K L]
    {M D : Type} [AddCommGroup M] [AddCommGroup D]
    [Module (PowerSeries ℤ_[p]) M] [Module (PowerSeries ℤ_[p]) D]
    {T H : Type} [AddCommGroup T] [AddCommGroup H] [Module (PowerSeries ℤ_[p]) H]
    (globalMap : M →ₗ[PowerSeries ℤ_[p]] H)
    [IsLocalizedModule (Submonoid.powers (p : PowerSeries ℤ_[p])) globalMap]
    (positive : H) (loc : M →ₗ[PowerSeries ℤ_[p]] D) (ι : D →+ T)
    (rationalLoc : H →+ T) (commutes : ∀ x, ι (loc x) = rationalLoc (globalMap x))
    (regulator : T →+ (Fin 2 → PowerSeries L))
    (col : Fin 2 → D →ₗ[PowerSeries ℤ_[p]] PowerSeries ℤ_[p])
    (rationalCol : Fin 2 → T →+ PowerSeries L)
    (compat : ∀ i x, rationalCol i (ι x) = PowerSeries.map φ (col i x))
    (B : Matrix (Fin 2) (Fin 2) (PowerSeries L))
    (hB : (B.map constantCoeff).det ≠ 0)
    {N : Type} [AddCommGroup N] [Module (PowerSeries ℤ_[p]) N]
    (lenG : HasElementaryCharacteristic N g)
    (reciprocity : ∀ j, acRootSeries (fun i => (signed_root_choice K L hp₂ hap i)⁻¹) (regulator (rationalLoc positive)) j =
      acRootSeries (fun i => (signed_root_choice K L hp₂ hap i)⁻¹) Z j)
    (decomp : ∀ j, acRootSeries (fun i => (signed_root_choice K L hp₂ hap i)⁻¹) Z j =
      rationalCol 0 (rationalLoc positive) * B 0 j + rationalCol 1 (rationalLoc positive) * B 1 j),
    ∃ (κ : M) (r : ℕ), globalMap κ = (p ^ r : ℕ) • positive ∧
      ι (loc κ) = (p ^ r : ℕ) • rationalLoc positive ∧
    ∀ (h : PowerSeries ℤ_[p])
    (lenH : HasElementaryCharacteristic (M ⧸ (PowerSeries ℤ_[p]) ∙ κ) h)
    (definitionPR : ∀ i,
      algebraMap (PowerSeries L) (FractionRing (PowerSeries L)) (directionVectorSeries coord series i) =
      algebraMap (PowerSeries L) (FractionRing (PowerSeries L))
        (regulator (ι (loc κ)) i * PowerSeries.map φ g) /
      algebraMap (PowerSeries L) (FractionRing (PowerSeries L)) (PowerSeries.map φ h)),
    acRootSeries (fun i => (signed_root_choice K L hp₂ hap i)⁻¹) (regulator (ι (loc κ))) =
      (fun i => PowerSeries.map φ (col i (loc κ))) ᵥ* B ∧
    regulator (rationalLoc positive) = Z ∧ ∃ A : Fin 2 → PowerSeries L,
      (∀ i, A i * PowerSeries.map φ h = regulator (ι (loc κ)) i * PowerSeries.map φ g) ∧
      (∀ V' : Fin 2 → PowerSeries L,
       (∀ i, V' i * PowerSeries.map φ h = regulator (ι (loc κ)) i * PowerSeries.map φ g) → V' = A) ∧
    ∀ (ω : W)
    (hω : coord ω = ![1,0]) (hF : coord (F ω) = ![0,1])
    (hrel : F (F ω) = ((ap : L)/(p : L)) • F ω - (1/(p : L)) • ω)
    (η : W) (e : W ≃ₗ[L] (Fin 2 → L)) (heω : e ω = ![1,0]) (heη : e η = ![0,1])
    (pair : W →ₗ[L] W →ₗ[L] L) (pω : pair ω ω = 0) (pη : pair η η = 0)
    (pωη : pair ω η = d) (pηω : pair η ω = -d)
    , let reg := (regulatorPairing_exists (mordellLog q incl) (mordellHeight hhgt incl)
        ω η pair d hd pω pη pωη pηω ((mordell_basis Wq.Point base points lifted).choose.map (Submodule.topEquiv).symm)
        ((Submodule.span ℤ (Set.range points)).toAddSubgroup.index : L)).choose
    ∀
    (ac : ∀ (n₀ : ℕ) (C₀ : Matrix (Fin (finrank ℚ MW)) (Fin n₀) L) , (Function.Injective C₀.mulVec)
    → (∀ x, (fun i => (mordellLog q incl) ((mordell_basis Wq.Point base points lifted).choose i)) ⬝ᵥ x = 0 ↔ ∃ y, C₀ *ᵥ y = x)
      → Finite Sha →
      (C₀ᵀ * ((-2/d) • (Matrix.of fun i j => (mordellHeight hhgt incl) ((mordell_basis Wq.Point base points lifted).choose i) ((mordell_basis Wq.Point base points lifted).choose j))) * C₀).det ≠ 0 →
      ∃ u : ℤ_[p]ˣ, ∀ i : Fin 2,
        specialSignedCoord33 coord p ap (series (Fintype.card (Fin (finrank ℚ MW)))) i =
        (φ (u : ℤ_[p]) * bsdScalar Sha (∏ j ∈ bad, tam j) tors (incl (l (mordellGenerator p)).toAdd)
          (Fintype.card (Fin (finrank ℚ MW)))) *
          (signedMatrix (p : L) (ap : L) *ᵥ coord reg) i),
    ∃ n : ℕ, (∀ k < n, signedRowCoeff k Z = 0) ∧ signedRowCoeff n Z ≠ 0 ∧
      let w := correctDeRham coord p ap (signedRowCoeff n Z)
      coord (((1-F)^2 : Module.End L W) w) = signedRowCoeff n Z ∧
      (∃ t : L, t ≠ 0 ∧ w = t • reg) ∧
      (∀ R : Submodule ℚ MW → W,
        (∀ U : Submodule ℚ MW, regulatorPairing (mordellLog q incl) (mordellHeight hhgt incl)
          ω η pair (Module.finBasis ℚ U) (R U) 1) →
        ∀ U : Submodule ℚ MW, U ≠ ⊥ → ((∃ t : L, t ≠ 0 ∧ R U = t • w) ↔ U = ⊤)) ∧
      (∀ {ι : Type} [Fintype ι] [DecidableEq ι] {U : Submodule ℚ MW} (b : Basis ι ℚ U),
        U ≠ ⊥ → ∀ (x : W) (m : L), m ≠ 0 →
        regulatorPairing (mordellLog q incl) (mordellHeight hhgt incl) ω η pair b x m →
        ((∃ t : L, t ≠ 0 ∧ x = t • w) ↔ U = ⊤)) ∧
      ∃ R : Submodule ℚ MW → W,
        (∀ U : Submodule ℚ MW, regulatorPairing (mordellLog q incl) (mordellHeight hhgt incl)
          ω η pair (Module.finBasis ℚ U) (R U) 1) ∧
        w ≠ 0 ∧
        (∀ U V : Submodule ℚ MW, U ≠ ⊥ → V ≠ ⊥ → U ≠ V → LinearIndependent L ![R U,R V]) ∧
        (∀ U : Submodule ℚ MW, U ≠ ⊥ → U ≠ ⊤ → LinearIndependent L ![R U,w]) ∧
        ∃! U : Submodule ℚ MW, U ≠ ⊥ ∧ ∃ t : L, t ≠ 0 ∧ R U = t • w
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
open Q484.Spectral
open Q484.Unnumbered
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
local instance specialBasisChange35LabFiniteOrigin : ∀ i, Fintype (Labels (upperMarks (I:=I)) i) := modeLabelsFintype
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
noncomputable local instance (priority := high) specialBasisChange35LocalFinalDecidableOrigin {B : Type} [Field B] [Algebra L B]
    (F : IntermediateField L B) : DecidableEq F := fun a b => Classical.propDecidable (a = b)
attribute [-instance] IntermediateField.instSMulSubtypeMem in
open Q484.HeightGrid.Direct IntermediateField
set_option synthInstance.maxHeartbeats 350000
open Q484.CompareFull.Split Q484.Signed.Direct Q484.PositiveSection Q484.JointCrystal
local instance specialBasisChange35LocalFinPrimeOrigin (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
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
theorem specialBasisChange35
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
    (extension : n7GeometrySource)
    (boundary : n6PricedBoundary n6CompleteTargets)
    (flat : ∃ T ∈ n6CompleteTargets, ∃ f : ℝ × ℝ → T.Y, ∀ x y, T.dist (f x) (f y) = Q484.Spectral.cartesianLength x y)
    (inputs : ∀ (L : IntermediateField ℚ Kbar) [NumberField L] [Algebra L ℂ]
      [IsGalois L Kbar],
      let g₂ := algebraMap ℚ L ((W.c₄ : ℚ)/12)
      let g₃ := algebraMap ℚ L ((W.c₆ : ℚ)/216)
      (∀ C : AbelianVariety L, PicIdealMilne65 C) ∧ 
      N6MilneComplement L ∧ ActionIsogenyInverse L ∧
      (∀ (B : AbelianVariety L) (R : B.points), ActionCDLower B R Kbar) ∧
      ActionRankMilneExtension L ∧
      N6RawSameOrigin g₂ g₃) :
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
      (∀ {L : Type} [Field L] [CharZero L] (incl : ℚ_[p.val] →ₐ[ℚ] L),
        SimultaneousDirections82 (W.map (Int.castRingHom ℚ)) q incl hh base points lifted ∧
        SpecialShared82 (W.map (Int.castRingHom ℚ)) base points lifted incl q hh l ∧
        SpecialInitialChangeTarget35 (W.map (Int.castRingHom ℚ)) base points lifted incl q hh l) ∧
      (Nonempty (Fin (finrank ℚ (ℚ ⊗[ℤ] (W.map (Int.castRingHom ℚ)).Point))) →
      let G := (W.map (Int.castRingHom ℚ)).Point
      ∃ (B : LinearMap.BilinForm ℚ_[p.val] (ℚ_[p.val] ⊗[ℤ] G))
        (linear : (ℚ_[p.val] ⊗[ℤ] G) →ₗ[ℚ_[p.val]] ℚ_[p.val]),
      (∀ x y : G, B (1 ⊗ₜ[ℤ] x) (1 ⊗ₜ[ℤ] y) = heightPolar h x y) ∧
      (∀ x : G, linear (1 ⊗ₜ[ℤ] x) = q x) ∧
      ∀ {T F : Type} [Field T] [CharZero T] [Field F] [CharZero F]
        [Algebra F T] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F T] [Algebra ℚ_[p.val] T],
        AlgebraicIndependent F (Sum.elim (fun i => algebraMap ℚ_[p.val] T (q (P i)))
          (fun z : PairIndex (Fin (finrank ℚ (ℚ ⊗[ℤ] (W.map (Int.castRingHom ℚ)).Point))) => algebraMap ℚ_[p.val] T
            (heightPolar h (P z.val.1) (P z.val.2)))) ∧
        RankSpanStatement (F:=F) (T:=T) P q B linear ∧
        ∃ basis : Module.Basis (Fin (finrank ℚ (ℚ ⊗[ℤ] (W.map (Int.castRingHom ℚ)).Point))) ℚ_[p.val] (ℚ_[p.val] ⊗[ℤ] G),
          (∀ i, basis i = (1 : ℚ_[p.val]) ⊗ₜ[ℤ] P i) ∧
          let M := LinearMap.BilinForm.toMatrix basis B
          let v := fun i => linear (basis i)
          let r := fun i : Bool => if i then -dotProduct v (M.adjugate.mulVec v) else M.det
          (∀ s : Bool → ℚ_[p.val], (∀ c : ℚ_[p.val], s false - c * s true =
            (M + c • Matrix.vecMulVec v v).det) ↔ s = r) ∧
          AlgebraicIndependent F (fun i => algebraMap ℚ_[p.val] T (r i)) ∧
          Transcendental F (algebraMap ℚ_[p.val] T (r false / r true)) ∧
          ∀ c : ℚ_[p.val], ¬ (B + c • linear.smulRight linear).Nondegenerate ↔
            c = r false / r true) := by
  letI top : ∀ q, TopologicalSpace (bernardiFibre W q) := rankProjectiveTopology W
  intro P
  have src := specialBasisJoint30 W p hW regular lattice base points lifted Cp principal scalar unique unif
    fw multiply extension boundary flat inputs
  obtain ⟨R,d,q,l,h,eq,hl,mult,uniqueLog,hh,uniq,dirs,pencil⟩ := src
  refine ⟨R,d,q,l,h,eq,hl,mult,uniqueLog,hh,uniq,?_,pencil⟩
  intro L' fieldL charL incl
  have both := @dirs L' fieldL charL incl
  refine ⟨both.1, both.2.1, ?_⟩
  unfold SpecialInitialChangeTarget35
  exact specialInitialChange35 (W.map (Int.castRingHom ℚ)) base points lifted incl q hh l both.1 both.2.2
#print axioms specialBasisChange35
end Q484.HeightFull


