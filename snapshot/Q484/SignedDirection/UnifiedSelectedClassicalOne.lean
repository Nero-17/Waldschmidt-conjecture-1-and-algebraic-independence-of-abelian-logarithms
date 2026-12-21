import Q484.SignedDirection.UnifiedSelectedFixedBigBound
import Q484.SignedDirection.UnifiedContinuousFixedOne
import Q484.HeightFull.ActionJinFM
import Q484.HeightFull.RankStopWaveFinishTorPic
import Q484.HeightFull.RankStopSigmaOfArch
import Q484.SingleCrystal.ChainActionArchSigma
open scoped TensorProduct
open Q484.Division Q484.AddGraph Q484.AddSection Q484.HeightGrid Finset
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option synthInstance.maxSize 8192
open Q484.Readout
namespace Q484.JointCrystal
open Q484.Height Q484.Height.MarkedProjection WeierstrassCurve.Affine Q484.HeightGrid Q484.Height.SigmaPeriods
open Q484.Mixed Q484.Height.ComplexFactor Q484.FourierCut Q484.Crystal Q484.Upper
open scoped Classical
noncomputable section
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
attribute [local instance] modeLabelsFintype
open Q484.HeightFull Q484.Geometry Q484.AddSection Q484.AddGraph ManyNodeVectorModel

open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra

open NumberField IsDedekindDomain Q484.Height.MarkedUnit Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart
open scoped NumberField
set_option quotPrecheck false
open Q484.Signed Q484.Criterion Q484.Arch Q484.SingleCrystal
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
variable (Wint : WeierstrassCurve.Affine ℤ) [Module.Finite ℤ (Wint.baseChange ℚ).Point]
local notation "Idx81" => Fin (Module.finrank ℚ (ℚ ⊗[ℤ] (Wint.baseChange ℚ).Point))
attribute [local instance] colFintype
attribute [local instance] WindowTorus.group WindowTorus.comm ActionMilneModel.hinc
open Q484.HeightComplex Q484.Main Q484.Curve AlgebraicGeometry.AffineSpace
attribute [local instance] ActionJinModel.group ActionJinModel.comm
open PowerSeries
theorem entry75BernardiSelectedClassicalOne
    (L : Type) [NontriviallyNormedField L] [CharZero L]
    [Algebra K L] [IsUltrametricDist L] [CompleteSpace L]
    [IsAlgClosed L]
    (M : Bool → WeierstrassCurve K) [∀ i, (M i).IsElliptic]
    (integral : ∀ i, ‖algebraMap K L (M i).a₁‖ ≤ 1 ∧ ‖algebraMap K L (M i).a₂‖ ≤ 1 ∧
      ‖algebraMap K L (M i).a₃‖ ≤ 1 ∧ ‖algebraMap K L (M i).a₄‖ ≤ 1 ∧ ‖algebraMap K L (M i).a₆‖ ≤ 1)
    (g₂ g₃ : Bool → K) (eq₂ : ∀ i, g₂ i = (M i).c₄/12) (eq₃ : ∀ i, g₃ i = (M i).c₆/216)
    {D : Type} [Field D] [Algebra K D] [IsGalois K D] [IsAlgClosed D] [CharZero D] [DecidableEq D]
    [Algebra D ℂ] [IsScalarTower K D ℂ]
    [∀ i, (markedShort (g₂ i) (g₃ i)).IsElliptic]
    [∀ i, (((markedShort (g₂ i) (g₃ i)).baseChange K).baseChange ℂ).IsElliptic]
    (models : ∀ i : Bool, ∃ jin : ActionJinModel (markedShort (g₂ i) (g₃ i)).a₄ (markedShort (g₂ i) (g₃ i)).a₆,
      ActionJinFM jin ∧ ActionSilverman (g₂ i) (g₃ i) jin ∧ ActionSquareRigidity jin.X)
    (lattice : entry75LatticeExistence) (uniform : entry75ShortUniformization)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (heq : place = markedPlace (algebraMap K L))
    (imag : K) (hi : algebraMap K ℂ imag = Complex.I)
    (hm : M true = Wint.baseChange K)
    [AddGroup.FG (Wint.map (Int.castRingHom ℚ)).Point] (hW : Wint.Δ ≠ 0)
    (addition : rankAdditionSource) (localLog : rankLongSource)

    (logUnit : Lˣ →* Multiplicative L) (hg : NormalizedLog p (RingHom.id L) logUnit)
    (pic : RankStopPicSource K (g₂ true) (g₃ true)) :
    ∃ jin : ∀ i : Bool, ActionJinModel (markedShort (g₂ i) (g₃ i)).a₄ (markedShort (g₂ i) (g₃ i)).a₆,
    let sigma := rankStopSigmaOfArch chainActionArchSigma
    let chosen := standardWindowBernardi Wint ⟨p,Fact.out⟩ hW addition localLog lattice sigma L logUnit hg
    ∃ (P₀ : PowerSeries ℚ) (_ : SigmaFormalChart (bernardiCurve Wint) P₀),
    let V := PowerSeries.map (algebraMap ℚ L) P₀ + PowerSeries.C ((Wint.b₂ : L)/12)
    chosen.sigma = (fun A => bernardiSum V (chosen.q A)) ∧
    ∃ (S₀ : Entry75JinSelection (g₂ false) (g₃ false) D (jin false))
      (S₁ : Entry75JinSelection (g₂ true) (g₃ true) D (jin true)),
    ∃ mult : ℕ, 0 < mult ∧ chosen.bound ∣ mult ∧
    ∃ t : Idx81 → L, (∀ i : Idx81,
        let A := mult • windowBernardiLift (Wint.baseChange ℚ) (windowIntegralEquiv Wint) i
        let q := chosen.q A
        A ≠ 0 ∧ (Nat.sqrt (bernardiX A).den : L) ≠ 0 ∧ chosen.sigma A ≠ 0 ∧
        (windowActualParameter Wint A : L) ≠ 0 ∧
        Summable (fun n => PowerSeries.coeff n (bernardiSeries V) * q^n) ∧
        Summable (fun n => PowerSeries.coeff n (derivative (bernardiSeries V)) * q^n) ∧
        t i = (∑' n : ℕ, PowerSeries.coeff n (derivative (bernardiSeries V)) * q^n) /
          chosen.sigma A - 1 / (windowActualParameter Wint A : L)) ∧
    ∃ (Z : Over (Spec (.of K))) (_ : GrpObj Z) (_ : IsCommMonObj Z) (_ : LocallyOfFiniteType Z.hom)
    (P : schemePoints Z (Over.mk (𝟙 (Spec (.of K)))))
    (H : PairIndex Idx81 → Over (Spec (.of K)))
    (f : ∀ j, H j ⟶ S₁.M.A.variety)
    (r : Z ⟶ (∏ᶜ fun _ : Idx81 => S₁.M.A.variety)) (v : Z ⟶ (∏ᶜ H))
    (sq : IsPullback r v (fibreBaseArrow Idx81 S₁.M.A.variety) (fibreTupleArrow f))
    (_ : ∀ j, GrpObj (H j)) (_ : ∀ j, IsCommMonObj (H j)) (_ : ∀ j, IsMonHom (f j))
    (_ : ∀ k, IsMonHom (r ≫ Pi.π (fun _ : Idx81 => S₁.M.A.variety) k)) (_ : ∀ j, IsMonHom (v ≫ Pi.π H j))
    (model : ∀ j : PairIndex Idx81, ActionMilneModel (f j) S₁.M.e
      (restrictPoints S₁.M.A.variety (fieldPointArrow K ℂ)
        ((1 : ℤ) • markedGroundMap (r ≫ Pi.π (fun _ : Idx81 => S₁.M.A.variety) j.val.2) P))),
    ∃ chart : WindowTowerChart (S₀.M.A.pointsOver ℂ × S₁.M.A.pointsOver ℂ) Idx81,
    ∃ (βbase : Idx81 → Fin 2 → ℂ) (γ₀ : PairIndex Idx81 → ℂ),
    windowDirectionContinuousFixedOne Wint g₂ g₃ (jin:=jin) S₀ S₁ Z 1 mult
      (windowActualEquiv Wint M g₂ g₃ eq₂ eq₃ hm) P f r v sq
      (fun j => restrictPoints S₁.M.A.variety (fieldPointArrow K ℂ)
        ((1 : ℤ) • markedGroundMap (r ≫ Pi.π (fun _ : Idx81 => S₁.M.A.variety) j.val.2) P))
      model (T₀:=L) p place chart βbase γ₀ hW addition localLog lattice sigma logUnit hg t := by
  choose jin property using models
  refine ⟨jin,?_⟩
  intro sigma chosen
  obtain ⟨P₀,d,hs,S₀,S₁,mult,hpos,hb,t,ht,Z,grp,comm,fin,P,H,f,r,v,sq,gH,cH,mf,mr,mv,
    model,chart,βbase,γ₀,run⟩ :=
    entry75BernardiSelectedFixedBigBound Wint L M integral g₂ g₃ eq₂ eq₃ (D:=D) (jin:=jin)
      (fun i => actionJinFM _ (property i).1) (fun i => (property i).2.1) (fun i => (property i).2.2)
      lattice uniform p place heq imag hi hm hW addition localLog lattice sigma logUnit hg
      (fun S₁ => pic (A:=S₁.M.A) S₁.M.e S₁.M.he S₁.range_eq S₁.uK S₁.rep)
  refine ⟨P₀,d,hs,S₀,S₁,mult,hpos,hb,t,ht,Z,grp,comm,fin,P,H,f,r,v,sq,gH,cH,mf,mr,mv,
    model,chart,βbase,γ₀,?_⟩
  apply windowDirectionContinuousFixedOne_of_prev Wint g₂ g₃ (jin:=jin) S₀ S₁ Z 1 mult
    (windowActualEquiv Wint M g₂ g₃ eq₂ eq₃ hm) P f r v sq _ model (T₀:=L)
    p place chart βbase γ₀ hW addition localLog lattice sigma logUnit hg t
  exact windowDirectionFrobFixedBigBoundOne_of_prev Wint g₂ g₃ (jin:=jin) S₀ S₁ Z 1 mult
    (windowActualEquiv Wint M g₂ g₃ eq₂ eq₃ hm) P f r v sq _ model (T₀:=L)
    p place chart βbase γ₀ hW addition localLog lattice sigma logUnit hg run t
#print axioms entry75BernardiSelectedClassicalOne
end
end Q484.JointCrystal
