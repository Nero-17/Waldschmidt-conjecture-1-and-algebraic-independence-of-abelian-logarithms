import Q484.HeightFull.Rank63Joint
import Q484.HeightFull.N7N6BaseWithHall
import Q484.HeightFull.N6OriginData
import Q484.HeightFull.N6OriginSpreadWaveSectionExact
import Q484.HeightFull.RankStopWaveSectionDirection
import Q484.HeightFull.N6SpreadWaveSectionExact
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
local instance n7BasisJointDirectionFinalLabFiniteN6Origin : ∀ i, Fintype (Labels (upperMarks (I:=I)) i) := modeLabelsFintype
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
noncomputable local instance (priority := high) n7BasisJointDirectionFinalDecidableN6Origin {B : Type} [Field B] [Algebra L B]
    (F : IntermediateField L B) : DecidableEq F := fun a b => Classical.propDecidable (a = b)
attribute [-instance] IntermediateField.instSMulSubtypeMem in
open Q484.HeightGrid.Direct IntermediateField
set_option synthInstance.maxHeartbeats 350000
open Q484.CompareFull.Split Q484.Signed.Direct Q484.PositiveSection Q484.JointCrystal
local instance n7BasisJointDirectionFinPrimeN6Origin (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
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
theorem n7BasisJointDirection
    [AddGroup.FG (W.map (Int.castRingHom ℚ)).Point]
    (addition : rankAdditionSource) (localLog : rankLongSource)
    (lattice : entry75LatticeExistence)
    [Fintype (Col (Fin (finrank ℚ (ℚ ⊗[ℤ] (W.map (Int.castRingHom ℚ)).Point))) (PairIndex (Fin (finrank ℚ (ℚ ⊗[ℤ] (W.map (Int.castRingHom ℚ)).Point)))))] [DecidableEq (Col (Fin (finrank ℚ (ℚ ⊗[ℤ] (W.map (Int.castRingHom ℚ)).Point))) (PairIndex (Fin (finrank ℚ (ℚ ⊗[ℤ] (W.map (Int.castRingHom ℚ)).Point)))))]
    (base : Basis (Fin (finrank ℤ (W.map (Int.castRingHom ℚ)).Point)) ℤ ((W.map (Int.castRingHom ℚ)).Point ⧸ Submodule.torsion ℤ (W.map (Int.castRingHom ℚ)).Point))
    (points : Fin (finrank ℤ (W.map (Int.castRingHom ℚ)).Point) → (W.map (Int.castRingHom ℚ)).Point)
    (lifted : ∀ i, (Submodule.torsion ℤ (W.map (Int.castRingHom ℚ)).Point).mkQ (points i) = base i)
    (Cp : Type) [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp]
    [IsAlgClosed Cp] [IsUltrametricDist Cp] [NormedAlgebra ℚ_[p.val] Cp]
    (uniform : RankMilneRealUniformization) (unif : entry75ShortUniformization)
    (fw : ∀ (M : Type) [Field M] [NumberField M], complexBallApproximation M)
    (multiply : ActionRankMilneMultiplication)
    (targets : Set ImageTarget) (targetsData : ∀ target ∈ targets, ProbeTargetData target)
    (ext : ∀ target ∈ targets, target.kirszbraun) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    (sources : ∀ [Nonempty (Fin (finrank ℚ (ℚ ⊗[ℤ] (W.map (Int.castRingHom ℚ)).Point)))], ∀ (L : IntermediateField ℚ Kbar) [NumberField L] [Algebra L ℂ]
      [IsGalois L Kbar] (τK : Kbar →ₐ[L] ℂ) (embK : Kbar →+* Cp)
      (hI : ∃ y : L, y^2 = -1)
      (_ : ∀ x : Kbar, x ^ twistOrder p.val = 1 → ∃ y : L, algebraMap L Kbar y = x)
      (_ : markedPlace (embK.comp (algebraMap L Kbar)) ≠ ⊥),
      let g₂ := algebraMap ℚ L ((W.c₄ : ℚ)/12)
      let g₃ := algebraMap ℚ L ((W.c₆ : ℚ)/216)
      RankStopPicSource L g₂ g₃ ∧ ActionSubReferences L Kbar ∧
      ActionComplement L ∧ ActionIsogenyInverse L ∧
      (∀ (B : AbelianVariety L) (R : B.points), ActionCDLower B R Kbar) ∧
      ActionRankSpread L ∧
      N6OriginData g₂ g₃ ∧
      N7RankStopWaveReady W p hW (fun i => points (finCongr (mordell_finrank (W.map (Int.castRingHom ℚ)).Point) i)) Cp τK embK) :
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
      (Nonempty (Fin (finrank ℚ (ℚ ⊗[ℤ] (W.map (Int.castRingHom ℚ)).Point))) →
        ∃ k : ℕ, 0 < k ∧ ∀ m : ℕ, 0 < m → k ∣ m →
        rank63ExactBatch (fun j : PairIndex (Fin (finrank ℚ (ℚ ⊗[ℤ] (W.map (Int.castRingHom ℚ)).Point))) => j.val.1) (fun j => j.val.2)
          (rank63Frame W p.val R₀ l q P m) ∧
        rank63Batch (fun j : PairIndex (Fin (finrank ℚ (ℚ ⊗[ℤ] (W.map (Int.castRingHom ℚ)).Point))) => j.val.1) (fun j => j.val.2)
          (rank63Frame W p.val R₀ l q P m)) ∧
      ∀ {L : Type} [Field L] [CharZero L] (incl : ℚ_[p.val] →ₐ[ℚ] L),
        DirectionInjectiveActual (W.map (Int.castRingHom ℚ)) q incl hh base points lifted ∧
        DirectionLocalFull (W.map (Int.castRingHom ℚ)) base points lifted incl q hh := by
  letI top : ∀ w, TopologicalSpace (bernardiFibre W w) := rankProjectiveTopology W
  intro P
  have free : LinearIndependent ℤ P := by
    apply LinearIndependent.of_comp (Submodule.torsion ℤ (W.map (Int.castRingHom ℚ)).Point).mkQ
    have hp : (Submodule.torsion ℤ (W.map (Int.castRingHom ℚ)).Point).mkQ ∘ P = base ∘ finCongr (mordell_finrank (W.map (Int.castRingHom ℚ)).Point) :=
      funext fun i => lifted _
    rw [hp]
    exact base.linearIndependent.comp _ (finCongr (mordell_finrank (W.map (Int.castRingHom ℚ)).Point)).injective
  cases isEmpty_or_nonempty (Fin (finrank ℚ (ℚ ⊗[ℤ] (W.map (Int.castRingHom ℚ)).Point))) with
  | inl hempty =>
    obtain ⟨_,_,_,R,d,q,l,h,eq,hl,hh,uniq,_,_⟩ :=
      rank_external_joint W p hW addition localLog lattice (rankStopSigmaOfArch chainActionArchSigma) P free
    obtain ⟨mult,uniqueLog⟩ := rankStopWaveLogUnique W p hW addition d q eq
    refine ⟨R,d,q,l,h,eq,hl,mult,uniqueLog,hh,uniq,fun hne => hne.elim (fun i => (hempty.false i).elim),?_⟩
    intro L _ _ incl
    exact ⟨directionInjectiveActual _ q incl hh base points lifted algebraicIndependent_empty_type,
      directionLocalFull _ base points lifted incl q hh algebraicIndependent_empty_type⟩
  | inr hne =>
    obtain ⟨_,_,_,R,d,q,l,h,eq,hl,hh,uniq,_,batch⟩ :=
      n7N6BaseWithHall W p hW addition localLog lattice P free Cp
        uniform unif fw multiply targets targetsData ext flux seed (@sources hne)
    obtain ⟨mult,uniqueLog⟩ := rankStopWaveLogUnique W p hW addition d q eq
    refine ⟨R,d,q,l,h,eq,hl,mult,uniqueLog,hh,uniq,?_,
      rankStopWaveDirectionOfExact W p hW addition base points lifted R d q l h eq hl hh batch⟩
    intro _
    obtain ⟨k,hk,all⟩ := batch
    refine ⟨k,hk,?_⟩
    intro m hm hd
    have exactBatch := all m hm hd
    refine ⟨exactBatch,?_⟩
    obtain ⟨Ω,B,gammaFrame,hΩ,data⟩ := exactBatch
    refine ⟨Ω,B,gammaFrame,?_,data⟩
    rw [twist_det Ω hΩ,twistTau]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
#print axioms n7BasisJointDirection
end Q484.HeightFull






