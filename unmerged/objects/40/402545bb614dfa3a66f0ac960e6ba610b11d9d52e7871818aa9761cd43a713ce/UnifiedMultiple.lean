import Q484.JointCrystal.Entry75JinFixedMultiple
import Q484.SingleCrystal.ChainRainerCompact
import Q484.SignedDirection.UnifiedJinPoints
import Q484.SignedDirection.UnifiedShortPoints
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
variable {I K : Type} [LinearOrder I] [Fintype I] [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  [Field K] [NumberField K] [Algebra K ℂ] 
local notation "Lab" => Labels (upperMarks (I := I))
local notation "Idx" => I ⊕ (Bool × Fin 2)
local notation "Blk" => CurveBoxBlock I
local notation "WindowLabels" => (upperMarks (I:=I))
variable {Z : Over (Spec (.of K))} [GrpObj Z] [IsCommMonObj Z] [LocallyOfFiniteType Z.hom]
local instance (priority := 2000) Entry75BernardiDecidable {D : Type} [Field D] [Algebra K D] (T : IntermediateField K D) :
    DecidableEq (↥T) := Classical.typeDecidableEq _

attribute [local instance] WindowTorus.group WindowTorus.comm ActionMilneModel.hinc
open Q484.HeightComplex Q484.Main Q484.Curve AlgebraicGeometry.AffineSpace
attribute [local instance] ActionJinModel.group ActionJinModel.comm
theorem entry75BernardiMultiple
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
    (law : ∀ i, ActionArchLaw (g₂ i) (g₃ i) (jin i))
    (lattice : entry75LatticeExistence) (uniform : entry75ShortUniformization) (sigma : ActionArchSigma)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (heq : place = markedPlace (algebraMap K L))
    (imag : K) (hi : algebraMap K ℂ imag = Complex.I)
    [DecidableEq K] (Wint : WeierstrassCurve.Affine ℤ) [Module.Finite ℤ (Wint.baseChange ℚ).Point]
    (eK : (Wint.baseChange K).Point ≃+ (markedShort (g₂ true) (g₃ true)).Point)
    (idx : I ≃ Fin (Module.finrank ℚ (ℚ ⊗[ℤ] (Wint.baseChange ℚ).Point)))
    {logUnit : Lˣ →* Multiplicative L} (chosen : WindowBernardiChoice Wint L logUnit)
    (k : ℕ) (hk : 0 < k) :
    ∃ (S₀ : Entry75JinSelection (g₂ false) (g₃ false) D (jin false))
      (S₁ : Entry75JinSelection (g₂ true) (g₃ true) D (jin true)),
    ∃ mult : ℕ, 0 < mult ∧ chosen.bound ∣ mult ∧ k ∣ mult ∧
    ∃ points : I → S₁.M.A.points, LinearIndependent ℤ points ∧
      (∀ i, S₁.b (S₁.M.A.extend D (points i)) = abscissaPoint (markedShort (g₂ true) (g₃ true))
        (algebraMap K D) (eK (windowDirectionPoints (K:=K) Wint mult (idx i)))) ∧
    ∃ n : ℕ, 2 ≤ n ∧ k ∣ n ∧
    ∀ {Z : Over (Spec (.of K))} [GrpObj Z] [IsCommMonObj Z] [LocallyOfFiniteType Z.hom]
    (P : schemePoints Z (Over.mk (𝟙 (Spec (.of K)))))
    {H : PairIndex I → Over (Spec (.of K))}
    (f : ∀ j, H j ⟶ S₁.M.A.variety)
    (r : Z ⟶ (∏ᶜ fun _ : I => S₁.M.A.variety)) (v : Z ⟶ (∏ᶜ H))
    (sq : IsPullback r v (fibreBaseArrow I S₁.M.A.variety) (fibreTupleArrow f))
    [∀ j, GrpObj (H j)] [∀ j, IsCommMonObj (H j)] [∀ j, IsMonHom (f j)]
    [∀ k, IsMonHom (r ≫ Pi.π (fun _ : I => S₁.M.A.variety) k)] [∀ j, IsMonHom (v ≫ Pi.π H j)]
    (model : ∀ j : PairIndex I, ActionMilneModel (f j) S₁.M.e
      (restrictPoints S₁.M.A.variety (fieldPointArrow K ℂ)
        ((n : ℤ) • markedGroundMap (r ≫ Pi.π (fun _ : I => S₁.M.A.variety) j.val.2) P)))
    (he : (fun i => markedGroundMap (r ≫ Pi.π (fun _ : I => S₁.M.A.variety) i) P) = points)
    (pole : ℕ) (hpole : 1 ≤ pole) (hcard : ∀ i : I, Fintype.card (Option (Bool × upperMarks i)) ≤ pole),
    let marks := fun i => (n : ℤ) • markedGroundMap (r ≫ Pi.π (fun _ : I => S₁.M.A.variety) i) P
    ∃ chart : WindowTowerChart (S₀.M.A.pointsOver ℂ × S₁.M.A.pointsOver ℂ) I,
    ∃ (g : Idx → K) (ys : ∀ i, Lab i → K),
    ∃ z t : I → ℂ,
    ∃ (γ₀ : PairIndex I → ℂ) (Csample : ℝ), 0 ≤ Csample ∧
      entry75GroundData (markedShort (g₂ true) (g₃ true)) (markedShort (g₂ false) (g₃ false))
        ⟨S₀.M.A,S₀.b,S₀.u,S₀.d.exp,S₀.d.Λ,S₀.d.hexp,S₀.d.hinj,S₀.d.exactness⟩
        ⟨S₁.M.A,S₁.b,S₁.u,S₁.d.exp,S₁.d.Λ,S₁.d.hexp,S₁.d.hinj,S₁.d.exactness⟩
        Z P f r v sq S₁.M.e S₁.M.he (fun j => restrictPoints S₁.M.A.variety (fieldPointArrow K ℂ) (marks j.val.2)) model place chart (twistLiftColumns z t) γ₀ g ys imag p Csample pole
        (1+15*(∑ i, Fintype.card (WindowLabels i))+15*(∑ i, Fintype.card (WindowLabels i)))
        (Fintype.card Blk + 15 * ∑ i, Fintype.card (WindowLabels i)) := by
  obtain ⟨S₀,S₁,chooseMultiple⟩ := entry75JinFixedMultiple (I:=I) L M integral g₂ g₃ eq₂ eq₃
    (D:=D) (jin:=jin) fm law lattice uniform sigma p place heq imag hi FW.chainRainerCompact k hk
  obtain ⟨e,he⟩ := windowGroundEquiv _ S₁.M.A S₁.b S₁.hb
  let mult := chosen.bound * k
  have hm : 0 < mult := Nat.mul_pos chosen.pos hk
  let points := fun i => e.symm (eK (windowDirectionPoints (K:=K) Wint mult (idx i)))
  have hind : LinearIndependent ℤ points :=
    (windowShortIndependent (K:=K) Wint (eK.trans e.symm) mult hm).comp idx idx.injective
  refine ⟨S₀,S₁,mult,hm,dvd_mul_right _ _,dvd_mul_left _ _,points,hind,?_,chooseMultiple points hind⟩
  intro i
  rw [he]
  simp only [points, AddEquiv.apply_symm_apply]
#print axioms entry75BernardiMultiple
end
end Q484.JointCrystal
