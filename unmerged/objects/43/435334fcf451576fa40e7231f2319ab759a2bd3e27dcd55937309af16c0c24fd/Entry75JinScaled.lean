import Q484.SingleCrystal.ChainSelectDlmf
import Q484.JointCrystal.Entry75JinModel
import Q484.JointCrystal.Entry75JinGround
import Q484.SingleCrystal.ChainSelectAvoidXY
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
local instance (priority := 2000) Entry75JinScaledDecidable {D : Type} [Field D] [Algebra K D] (T : IntermediateField K D) :
    DecidableEq (↥T) := Classical.typeDecidableEq _

attribute [local instance] WindowTorus.group WindowTorus.comm ActionMilneModel.hinc
open Q484.HeightComplex Q484.Main Q484.Curve AlgebraicGeometry.AffineSpace
attribute [local instance] ActionJinModel.group ActionJinModel.comm
theorem entry75JinScaled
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
    (compact : ∀ periods, FW.RainerCompact periods)
    (k : ℕ) (hk : 0 < k) :
    ∃ (S₀ : Entry75JinSelection (g₂ false) (g₃ false) D (jin false))
      (S₁ : Entry75JinSelection (g₂ true) (g₃ true) D (jin true)),
    ∀ (points : I → S₁.M.A.points), LinearIndependent ℤ points →
    ∃ a : ℕ, 2 ≤ a ∧ k ∣ a ∧ ∀ n : ℕ, 0 < n → a ∣ n →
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
        ((1 : ℤ) • markedGroundMap (r ≫ Pi.π (fun _ : I => S₁.M.A.variety) j.val.2) ((n : ℤ) • P))))
    (he : (fun i => markedGroundMap (r ≫ Pi.π (fun _ : I => S₁.M.A.variety) i) P) = points)
    (pole : ℕ) (hpole : 1 ≤ pole) (hcard : ∀ i : I, Fintype.card (Option (Bool × upperMarks i)) ≤ pole),
    let marks := fun i => (1 : ℤ) • markedGroundMap (r ≫ Pi.π (fun _ : I => S₁.M.A.variety) i) ((n : ℤ) • P)
    ∃ chart : WindowTowerChart (S₀.M.A.pointsOver ℂ × S₁.M.A.pointsOver ℂ) I,
    ∃ (g : Idx → K) (ys : ∀ i, Lab i → K),
    ∃ z t : I → ℂ,
    ∃ (γ₀ : PairIndex I → ℂ) (Csample : ℝ), 0 ≤ Csample ∧
      entry75GroundData (markedShort (g₂ true) (g₃ true)) (markedShort (g₂ false) (g₃ false))
        ⟨S₀.M.A,S₀.b,S₀.u,S₀.d.exp,S₀.d.Λ,S₀.d.hexp,S₀.d.hinj,S₀.d.exactness⟩
        ⟨S₁.M.A,S₁.b,S₁.u,S₁.d.exp,S₁.d.Λ,S₁.d.hexp,S₁.d.hinj,S₁.d.exactness⟩
        Z ((n : ℤ) • P) f r v sq S₁.M.e S₁.M.he (fun j => restrictPoints S₁.M.A.variety (fieldPointArrow K ℂ) (marks j.val.2)) model place chart (twistLiftColumns z t) γ₀ g ys imag p Csample pole
        (1+15*(∑ i, Fintype.card (WindowLabels i))+15*(∑ i, Fintype.card (WindowLabels i)))
        (Fintype.card Blk + 15 * ∑ i, Fintype.card (WindowLabels i)) := by
  have hpn : ‖(p : L)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] L),norm_algebraMap,norm_one,mul_one,Padic.norm_p]
  obtain ⟨S₀⟩ := entry75JinSelect (g₂ false) (g₃ false) D (jin false) (fm false) (law false) lattice uniform sigma
  obtain ⟨S₁⟩ := entry75JinSelect (g₂ true) (g₃ true) D (jin true) (fm true) (law true) lattice uniform sigma
  obtain ⟨base,inj,ground⟩ := entry75JinGround (g₂ true) (g₃ true) D (jin true) S₁
  refine ⟨S₀,S₁,?_⟩
  intro points ind
  obtain ⟨a,ha,hk',all⟩ := chainSelectAvoidXY points ind base inj k hk
  refine ⟨a,ha,hk',?_⟩
  intro n hn hd Z _ _ _ P H f r v sq _ _ _ _ _ model he pole hpole hcard
  subst points
  have nz : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn.ne'
  have hind : LinearIndependent ℤ (fun i => markedGroundMap
      (r ≫ Pi.π (fun _ : I => S₁.M.A.variety) i) ((n : ℤ) • P)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    have h := Fintype.linearIndependent_iff.mp ind (fun j => a j * (n : ℤ))
      (by simpa only [mul_smul, map_zsmul] using ha) i
    exact (mul_eq_zero.mp h).resolve_right nz
  refine entry75JinModel L M integral g₂ g₃ eq₂ eq₃ (jin:=jin) S₀ S₁ (1 : ℤ)
    one_ne_zero ((n : ℤ) • P) f r v sq model hind p hpn place heq imag hi
    (compact _) (compact _) chainSelectDlmf base ground pole hpole hcard ?_
  simpa using (all n hn hd).2.2
#print axioms entry75JinScaled
end
end Q484.JointCrystal
