import Q484.SignedDirection.UnifiedSharedScaled
import Q484.SignedDirection.UnifiedApplyFixedBigBound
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
theorem entry75BernardiDirectionFixedBigBound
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
    {jin : ∀ i, ActionJinModel (markedShort (g₂ i) (g₃ i)).a₄ (markedShort (g₂ i) (g₃ i)).a₆}
    (fm : ∀ i, ActionJinClassification (jin i))
    (silverman : ∀ i, ActionSilverman (g₂ i) (g₃ i) (jin i))
    (rigid : ∀ i, ActionSquareRigidity (jin i).X)
    (lattice : entry75LatticeExistence) (uniform : entry75ShortUniformization)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (heq : place = markedPlace (algebraMap K L))
    (imag : K) (hi : algebraMap K ℂ imag = Complex.I)
    (hm : M true = Wint.baseChange K)
    [AddGroup.FG (Wint.map (Int.castRingHom ℚ)).Point] (hW : Wint.Δ ≠ 0)
    (addition : rankAdditionSource) (localLog : rankLongSource)
    (periods : ∀ g₂ g₃ : ℂ, g₂^3 - 27*g₃^2 ≠ 0 → ∃ L : PeriodPair, L.g₂ = g₂ ∧ L.g₃ = g₃)
    (sigma : rankSigmaSource)
    (logUnit : Lˣ →* Multiplicative L) (hg : NormalizedLog p (RingHom.id L) logUnit)
    (k : ℕ) (hk : 0 < k)
    (pic : ∀ S₁ : Entry75JinSelection (g₂ true) (g₃ true) D (jin true),
      ∀ x : S₁.M.A.points, x ≠ 0 → ∃ (T : Over (Spec (.of K))) (_ : GrpObj T)
        (_ : IsCommMonObj T) (π : T ⟶ S₁.M.A.variety) (_ : IsMonHom π),
        Nonempty (ActionPicBundle π S₁.M.e x)) :
    let chosen := standardWindowBernardi Wint ⟨p,Fact.out⟩ hW addition localLog periods sigma L logUnit hg
    ∃ (S₀ : Entry75JinSelection (g₂ false) (g₃ false) D (jin false))
      (S₁ : Entry75JinSelection (g₂ true) (g₃ true) D (jin true)),
    ∃ mult : ℕ, 0 < mult ∧ chosen.bound ∣ mult ∧ k ∣ mult ∧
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
    windowDirectionConclusionFixedBigBound Wint g₂ g₃ (jin:=jin) S₀ S₁ Z 1 mult
      (windowActualEquiv Wint M g₂ g₃ eq₂ eq₃ hm) P f r v sq
      (fun j => restrictPoints S₁.M.A.variety (fieldPointArrow K ℂ)
        ((1 : ℤ) • markedGroundMap (r ≫ Pi.π (fun _ : Idx81 => S₁.M.A.variety) j.val.2) P))
      model (T₀:=L) p place chart βbase γ₀ hW addition localLog periods sigma logUnit hg := by
  intro chosen
  obtain ⟨S₀,S₁,mult,hpos,hb,hd,Z,grp,comm,fin,P,H,f,r,v,sq,gH,cH,mf,mr,mv,
    model,pole,hpole,hc,proj,zchart,g,ys,z,t,γ₀,cost,hcost,ground⟩ :=
    entry75BernardiSharedScaled L M integral g₂ g₃ eq₂ eq₃ (D:=D) (jin:=jin) fm
      silverman rigid lattice uniform p place heq imag hi Wint hm (Equiv.refl Idx81) chosen k hk pic
  refine ⟨S₀,S₁,mult,hpos,hb,hd,Z,grp,comm,fin,P,H,f,r,v,sq,gH,cH,mf,mr,mv,
    model,zchart,twistLiftColumns z t,γ₀,?_⟩
  exact windowDirectionApplyFixedBigBound Wint g₂ g₃ (jin:=jin) S₀ S₁ Z 1 mult
    (windowActualEquiv Wint M g₂ g₃ eq₂ eq₃ hm) P f r v sq _ model (T₀:=L)
    p place zchart (twistLiftColumns z t) γ₀ hW addition localLog periods sigma logUnit hg
    proj g ys imag cost hcost pole _ _ hb ground one_ne_zero hpos
#print axioms entry75BernardiDirectionFixedBigBound
end
end Q484.JointCrystal
