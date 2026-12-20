import Q484.JointCrystal.Entry75JinSelection
import Q484.JointCrystal.Entry75SigmaModel
import Q484.JointCrystal.Entry75LegendreGlobal
import Q484.SingleCrystal.ChainSelectModelTower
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
local instance (priority := 2000) Entry75JinModelDecidable {D : Type} [Field D] [Algebra K D] (T : IntermediateField K D) :
    DecidableEq (↥T) := Classical.typeDecidableEq _

attribute [local instance] WindowTorus.group WindowTorus.comm ActionMilneModel.hinc
open Q484.HeightComplex Q484.Main Q484.Curve AlgebraicGeometry.AffineSpace
attribute [local instance] ActionJinModel.group ActionJinModel.comm
theorem entry75JinModel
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
    (S₀ : Entry75JinSelection (g₂ false) (g₃ false) D (jin false))
    (S₁ : Entry75JinSelection (g₂ true) (g₃ true) D (jin true))
    (m : ℤ) (hm : m ≠ 0)
    (P : schemePoints Z (Over.mk (𝟙 (Spec (.of K)))))
    {H : PairIndex I → Over (Spec (.of K))}
    (f : ∀ j, H j ⟶ S₁.M.A.variety)
    (r : Z ⟶ (∏ᶜ fun _ : I => S₁.M.A.variety)) (v : Z ⟶ (∏ᶜ H))
    (sq : IsPullback r v (fibreBaseArrow I S₁.M.A.variety) (fibreTupleArrow f))
    [∀ j, GrpObj (H j)] [∀ j, IsCommMonObj (H j)] [∀ j, IsMonHom (f j)]
    [∀ k, IsMonHom (r ≫ Pi.π (fun _ : I => S₁.M.A.variety) k)] [∀ j, IsMonHom (v ≫ Pi.π H j)]
    (model : ∀ j : PairIndex I, ActionMilneModel (f j) S₁.M.e
      (restrictPoints S₁.M.A.variety (fieldPointArrow K ℂ)
        (m • markedGroundMap (r ≫ Pi.π (fun _ : I => S₁.M.A.variety) j.val.2) P)))
    (ind : LinearIndependent ℤ (fun i => markedGroundMap (r ≫ Pi.π (fun _ : I => S₁.M.A.variety) i) P))
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (hpn : ‖(p : L)‖ = (p : ℝ)⁻¹)
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (heq : place = markedPlace (algebraMap K L))
    (imag : K) (hi : algebraMap K ℂ imag = Complex.I)
    (compact₀ : FW.RainerCompact S₀.data.periods) (compact₁ : FW.RainerCompact S₁.data.periods)
    (dlmf : MarkedArchClassical.DlmfZetaPrime)
    (base : S₁.M.A.points →+ (markedShort (g₂ true) (g₃ true)).Point)
    (ground : ∀ y, S₁.b (restrictPoints S₁.M.A.variety (fieldPointArrow K D) y) =
      abscissaPoint (markedShort (g₂ true) (g₃ true)) (algebraMap K D) (base y))
    (pole : ℕ) (hpole : 1 ≤ pole) (hcard : ∀ i : I, Fintype.card (Option (Bool × upperMarks i)) ≤ pole) :
    let marks := fun i => m • markedGroundMap (r ≫ Pi.π (fun _ : I => S₁.M.A.variety) i) P
    (∀ i, markedX (base (marks i)) ≠ 0 ∧ markedY (base (marks i)) ≠ 0) →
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
  intro marks avoid
  have hind : LinearIndependent ℤ marks := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    have eq := Fintype.linearIndependent_iff.mp ind (fun j => a j * m)
      (by simpa only [mul_smul] using ha) i
    exact (mul_eq_zero.mp eq).resolve_right hm
  obtain ⟨chart,g,ys,hg,hY,hp,data,u₀,u₁,um,per₀,per₁,perm,hq₀,hq₁,hz₀,hz₁,hzm,ss,s₀',s₁',x₀',x₁',y₀',y₁',qs⟩ :=
    chainSelectModelTower g₂ g₃ S₀.M S₁.M S₀.data S₀.d S₀.period S₀.aff S₀.zero S₀.deriv S₀.wp S₀.orient compact₀
      S₁.data S₁.d S₁.period S₁.aff S₁.zero S₁.deriv S₁.wp S₁.orient compact₁
      entry75LegendreGlobal dlmf S₁.u S₁.b S₁.law S₁.cast marks hind base ground avoid
  refine ⟨chart,g,ys,?_⟩
  exact entry75SigmaModel L M integral g₂ g₃ eq₂ eq₃ S₀.M S₁.M m hm P f r v sq model ind
    S₁.data S₁.d p hpn S₀.family S₁.family S₁.b S₁.hb S₀.d S₀.b S₀.hb S₀.u S₁.u S₁.uK S₁.rep
    place heq chart imag g ys pole hpole hcard data hi hg hY u₀ u₁ um per₀ per₁ perm S₀.data
    S₀.compat S₁.compat S₀.period S₁.period hq₀ hq₁ hz₀ hz₁ hzm ss s₀' s₁' x₀' x₁' y₀' y₁' qs hp
#print axioms entry75JinModel
end
end Q484.JointCrystal
