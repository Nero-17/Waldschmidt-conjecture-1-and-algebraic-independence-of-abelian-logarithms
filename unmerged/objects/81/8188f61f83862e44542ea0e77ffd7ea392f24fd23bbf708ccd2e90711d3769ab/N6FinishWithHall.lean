import Q484.HeightFull.N6ActualWithHall
import Q484.SingleCrystal.ChainRainerCompact
import Q484.SingleCrystal.ChainSelectDlmf
import Q484.HeightFull.N6SpreadWaveFinishTorApply
import Q484.HeightFull.N6SpreadActualUniform
import Q484.HeightFull.N6SpreadToriReduced
import Q484.HeightFull.RankStopWaveFinishGeometry
import Q484.SingleCrystal.WindowTorusLaw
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
open Q484.Upper Q484.FourierCut Q484.HeightComplex Q484.HeightGrid.Direct Q484.Signed Q484.JointCrystal Q484.Signed.Direct Matrix MvPolynomial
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

open Q484.HeightDisk Q484.Signed Q484.Stopping Q484.HeightGrid.Direct MvPolynomial
open Q484.HeightFull.MarkedArchClassical
variable [Algebra L ℂ]
variable [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
local instance hallTorUniformPrimeN6 (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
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
theorem n6FinishWithHall
    (q : (W.map (Int.castRingHom ℚ)).Point →+ ℚ_[p.val])
    (P : I → (W.map (Int.castRingHom ℚ)).Point)
    (U₀ : Set (bernardiFibre W p)) (V : Set ℚ_[p.val]) (R : PowerSeries ℚ)
    (l : ℚ_[p.val]ˣ →* Multiplicative ℚ_[p.val])
    {A : AbelianVariety L} (e : A.variety.left ⟶ space (Fin 3) L)
    [IsClosedImmersion e] [(SW).IsElliptic]
    (Cp : Type) [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp]
    [IsAlgClosed Cp] [IsUltrametricDist Cp] [NormedAlgebra ℚ_[p.val] Cp]
    (place : Ideal (𝓞 L)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p.val : ℤ)})]

      (pic : ∀ x : A.points, x ≠ 0 →
        ∃ (T : Over (Spec (.of L))) (_ : GrpObj T) (_ : IsCommMonObj T)
          (πT : T ⟶ A.variety) (_ : IsMonHom πT), Nonempty (ActionPicBundle πT e x))

    (hI : ∃ y : L, y^2 = -1)
      {K : Type} [Field K] [Algebra L K] [IsGalois L K] [IsAlgClosed K] [CharZero K] (τK : K →ₐ[L] ℂ)
      (D : IntermediateField L K) [FiniteDimensional L D]
    (uniform : RankMilneRealUniformization)
    (descent : ActionSubReferences L K)
    (complement : ActionComplement L) (inverse : ActionIsogenyInverse L)
    (lower : ∀ (B : AbelianVariety L) (R : B.points), ActionCDLower B R K)

    (actual : n6UniformWithHall (A:=A) (I:=I) e g₂W g₃W p.val Cp (Fintype.card (Col I (PairIndex I))))
    (supply : ∀ φ₀ : A.points →+ (markedShort g₂W g₃W).Point,
      Function.Injective φ₀ → ∀ sur : Function.Surjective (fun x : A.points => φ₀ x),
      (∀ z x y h, φ₀ z = .some x y h →
        ∃ hy : (markedSelfEquiv A.variety z).toMul.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U L 2,
          pivotRatios e 2 (markedSelfEquiv A.variety z) hy = ![x,y,1]) →
      ∀ E : VectorExtension A, E.universal → E.degree = 1 →
      VectorAffineModel (A:=A) e ![0,0,0,((markedShort g₂W g₃W)).a₄,((markedShort g₂W g₃W)).a₆] →
      ∀ (t : ∀ k, standardObject A e k ⟶ E.total) (c : Fin E.degree → L) (k : Fin E.degree),
        (∀ i, t i ≫ E.projection = standardMap A e i) → c k ≠ 0 →
        VectorArchReadout e E t c k →
        ∀ data : ∀ σ : L →+* ℂ, letI := σ.toAlgebra; MarkedArchClassical E e t (c k) g₂W, (
            (∀ σ : L →+* ℂ, letI := σ.toAlgebra
              0 < ((data σ).periods.a / (data σ).periods.b).im ∧
              (data σ).X = FW.wp (data σ).periods ∧
              ∀ z, (data σ).S z ≠ 0 → HasDerivAt (data σ).ζ (-(data σ).X z) z) ∧
            ∀ {F B I : Type} [Field F] [NumberField F] [Algebra L F]
              [AddCommGroup B] [LinearOrder I] [Fintype I] [Fintype (PairIndex I)] [DecidableEq (PairIndex I)]
              [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
              {N : ℕ} [NeZero N] (root : ZMod N ≃+ killedBy N (Additive Fˣ))
              (β : killedBy N B ≃+ ZMod N × ZMod N) (row col : PairIndex I → I),
            ∃ r : (F →ₐ[ℚ] ℂ) → (ZMod N ≃+ ZMod N), ∀ ρ : F →ₐ[ℚ] ℂ,
            let σ := ρ.toRingHom.comp (algebraMap L F)
            letI := σ.toAlgebra
            let U := (twistPeriods (data σ).Λ (data σ).quasi).adjugate
            ∃ hτ : U.det ≠ 0,
            let Ω := canonicalFrame U hτ
            (∀ v : ℤ × ℤ, Ω (v.1,v.2) = ((data σ).Λ v,(data σ).quasi v)) ∧
            U.det = twistTau ∧
            (∀ {d : ℕ} (e₁ : Fin d ≃ SingleCol I (PairIndex I))
              (perm₀ : Equiv.Perm (Multiplicative (Fin d → ZMod N)))
              (β' : killedBy N B ≃+ ZMod N × ZMod N) (t : Multiplicative (Fin d → ZMod N)),
              let w := ((perm₀ t).toAdd ∘ e₁.symm) ∘ collapseCol
              let w' := chosenBasisChange β β' (r ρ) w
              (∀ i, chosenGeneratorBase β' w' i = chosenGeneratorBase β w i) ∧
              ((∀ i, chosenGeneratorBase β' w' i ≠ 0) ↔ (∀ i, chosenGeneratorBase β w i ≠ 0)) ∧
              (∀ j, ρ ((root ((columnSplit I N w).1.2.2 j)).val.toMul : F) =
                Complex.exp ((((columnSplit I N w').1.2.2 j).val : ℂ) *
                  (2 * Real.pi * Complex.I / (N:ℂ))))) ∧
              ∀ (x : MarkParam I (PairIndex I) → ℂ) (n : ℂ) (hn : n ≠ 0),
              let M := singleMatrix (markedIncrementMatrix row col x n hn Ω U hτ)
              IsUnit M ∧ twistTau • M =
                singleMatrix (samplePeriodMatrix I (PairIndex I) U) *
                  (singleTransport row col F).map (MvPolynomial.eval₂Hom ρ.toRingHom x)) →
        letI := markedArchElliptic g₂W g₃W;
        ∀ data : MarkedArchClassical E e t (c k) g₂W,
      ∀ injΛ : Function.Injective (fun x => data.Λ x),
      ∀ period : PeriodPair, (∀ z, data.S z = 0 ↔ z ∈ period.lattice) →
      0 < (data.periods.a / data.periods.b).im →
      data.X = FW.wp data.periods →
      (∀ z, data.S z ≠ 0 → HasDerivAt data.ζ (-data.X z) z) →
      (∀ z w, E.project _ (data.expV (z,w)) = data.projC z) →
    ∀ u : A.pointsOver ℂ ≃+ (((markedShort g₂W g₃W).baseChange L).baseChange ℂ).Point,
    (∀ y : A.pointsOver ℂ,
      ∃ P : ellipticTriple (((markedShort g₂W g₃W).baseChange L).baseChange ℂ),
      tripleToAffine (((markedShort g₂W g₃W).baseChange L).baseChange ℂ) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i hi j) →
    let proj := (markedTransport (markedComplexCurve (F:=L) g₂W g₃W)).toAddMonoidHom.comp
      (u.toAddMonoidHom.comp data.projC)
    (∀ z, data.S z ≠ 0 → ∃ h, proj z = .some (data.X z) (data.Y z/2) h) →
    (∀ z, data.S z = 0 ↔ proj z = 0) →
    (∀ z, proj z = 0 ↔ ∃ a, data.Λ a = z) → Function.Surjective proj →
    ∀ (lg : (markedShort g₂W g₃W).Point → ℂ) (extn : SigmaExtension (markedShort g₂W g₃W).Point L),
      (∀ a, proj (lg a) = markedMapPoint (algebraMap L ℂ) g₂W g₃W a) →
      (∀ a b c, algebraMap L ℂ ((extn.μ a b c).toMul : L) =
        sigmaMultiply data.S (lg a) (lg b) (lg c)) →
    ∃ threshold : ℕ, 0 < threshold ∧ RankStopWaveFinishTorEndN6 W p hW q P U₀ V R l E e t (c k) data φ₀ sur injΛ u proj lg Cp τK D threshold) :
    ∃ (E : VectorExtension A) (t : ∀ k, standardObject A e k ⟶ E.total) (c : L)
      (data : MarkedArchClassical E e t c g₂W),
      (∀ z, data.S z ≠ 0 → HasDerivAt data.ζ (-data.X z) z) ∧
      data.X = FW.wp data.periods ∧ 0 < (data.periods.a / data.periods.b).im ∧
      RankStopWaveFinishGeometry W p hW q P U₀ V R l data := by
  letI := markedArchElliptic g₂W g₃W
  unfold n6UniformWithHall at actual
  obtain ⟨φ₀,inj,sur,compat,E,he,deg,model,t,c,k,hs,hc,read,⟨family,evidence⟩,rest⟩ := actual
  obtain ⟨data,injΛ,period,lat,hor,hX,hζ,projV,u,rep,rest⟩ := rest
  let proj := (markedTransport (markedComplexCurve (F:=L) g₂W g₃W)).toAddMonoidHom.comp
      (u.toAddMonoidHom.comp data.projC)
  obtain ⟨aff,zeros,ex,sj,lg,extn,law,realize,run⟩ := rest
  obtain ⟨threshold,ht,endpoint⟩ := supply φ₀ inj sur compat E he deg model t c k hs hc read family evidence
    data injΛ period lat hor hX hζ projV u rep aff zeros ex sj lg extn law realize
  refine ⟨E,t,c k,data,hζ,hX,hor,?_⟩
  refine rankStopWaveFinishTorApplyN6 W p hW q P U₀ V R l E e t (c k) data φ₀ sur injΛ u proj lg Cp τK D threshold ht ?_ endpoint
  intro points ind rat nx ny r hr
  exact run points ind rat place r hr pic nx ny Q484.JointCrystal.chainSelectDlmf (FW.chainRainerCompact _) hI τK D uniform descent complement inverse lower

#print axioms n6FinishWithHall
end Q484.HeightFull



