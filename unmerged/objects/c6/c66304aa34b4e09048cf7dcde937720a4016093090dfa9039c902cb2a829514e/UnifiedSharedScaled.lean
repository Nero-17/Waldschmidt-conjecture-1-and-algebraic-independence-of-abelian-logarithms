import Q484.JointCrystal.Entry75JinScaled
import Q484.SignedDirection.UnifiedCanonical
import Q484.SingleCrystal.ChainMilneSelection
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
local instance (priority := 2000) Entry75SharedScaledDecidable {D : Type} [Field D] [Algebra K D] (T : IntermediateField K D) :
    DecidableEq (↥T) := Classical.typeDecidableEq _

attribute [local instance] WindowTorus.group WindowTorus.comm ActionMilneModel.hinc
open Q484.HeightComplex Q484.Main Q484.Curve AlgebraicGeometry.AffineSpace
attribute [local instance] ActionJinModel.group ActionJinModel.comm
theorem entry75BernardiSharedScaled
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
    (Wint : WeierstrassCurve.Affine ℤ) [Module.Finite ℤ (Wint.baseChange ℚ).Point]
    (hm : M true = Wint.baseChange K)
    (idx : I ≃ Fin (Module.finrank ℚ (ℚ ⊗[ℤ] (Wint.baseChange ℚ).Point)))
    {logUnit : Lˣ →* Multiplicative L} (chosen : WindowBernardiChoice Wint L logUnit)
    (k : ℕ) (hk : 0 < k)
    (pic : ∀ S₁ : Entry75JinSelection (g₂ true) (g₃ true) D (jin true),
      ∀ x : S₁.M.A.points, x ≠ 0 → ∃ (T : Over (Spec (.of K))) (_ : GrpObj T)
        (_ : IsCommMonObj T) (π : T ⟶ S₁.M.A.variety) (_ : IsMonHom π),
        Nonempty (ActionPicBundle π S₁.M.e x)) :
    ∃ (S₀ : Entry75JinSelection (g₂ false) (g₃ false) D (jin false))
      (S₁ : Entry75JinSelection (g₂ true) (g₃ true) D (jin true)),
    ∃ mult : ℕ, 0 < mult ∧ chosen.bound ∣ mult ∧ k ∣ mult ∧
    ∃ (Z : Over (Spec (.of K))) (_ : GrpObj Z) (_ : IsCommMonObj Z) (_ : LocallyOfFiniteType Z.hom)
    (P : schemePoints Z (Over.mk (𝟙 (Spec (.of K)))))
    (H : PairIndex I → Over (Spec (.of K)))
    (f : ∀ j, H j ⟶ S₁.M.A.variety)
    (r : Z ⟶ (∏ᶜ fun _ : I => S₁.M.A.variety)) (v : Z ⟶ (∏ᶜ H))
    (sq : IsPullback r v (fibreBaseArrow I S₁.M.A.variety) (fibreTupleArrow f))
    (_ : ∀ j, GrpObj (H j)) (_ : ∀ j, IsCommMonObj (H j)) (_ : ∀ j, IsMonHom (f j))
    (_ : ∀ k, IsMonHom (r ≫ Pi.π (fun _ : I => S₁.M.A.variety) k)) (_ : ∀ j, IsMonHom (v ≫ Pi.π H j))
    (model : ∀ j : PairIndex I, ActionMilneModel (f j) S₁.M.e
      (restrictPoints S₁.M.A.variety (fieldPointArrow K ℂ)
        ((1 : ℤ) • markedGroundMap (r ≫ Pi.π (fun _ : I => S₁.M.A.variety) j.val.2) P)))
    (pole : ℕ), 1 ≤ pole ∧ (∀ i : I, Fintype.card (Option (Bool × upperMarks i)) ≤ pole) ∧
    ((fun i => S₁.b (mapFieldPoints (r ≫ Pi.π (fun _ : I => S₁.M.A.variety) i)
      (restrictPoints Z (fieldPointArrow K D) P))) = fun i => weierstrassBasePoint
        (markedShort (g₂ true) (g₃ true)) D (windowActualEquiv Wint M g₂ g₃ eq₂ eq₃ hm (windowDirectionPoints (K:=K) Wint mult (idx i)))) ∧
    let marks := fun i => (1 : ℤ) • markedGroundMap (r ≫ Pi.π (fun _ : I => S₁.M.A.variety) i) P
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
  obtain ⟨S₀,S₁,choose⟩ := entry75JinScaled (I:=I) L M integral g₂ g₃ eq₂ eq₃ (D:=D) (jin:=jin) fm
    (fun i => actionArchSilverman _ _ (jin i) (silverman i) (rigid i))
    lattice uniform chainActionArchSigma p place heq imag hi FW.chainRainerCompact k hk
  obtain ⟨e,read⟩ := windowGroundEquiv _ S₁.M.A S₁.b S₁.hb
  let mult := chosen.bound * k
  have hpos : 0 < mult := Nat.mul_pos chosen.pos hk
  let eK := windowActualEquiv Wint M g₂ g₃ eq₂ eq₃ hm
  let points := fun i => e.symm (eK (windowDirectionPoints (K:=K) Wint mult (idx i)))
  have ind : LinearIndependent ℤ points :=
    (windowShortIndependent (K:=K) Wint (eK.trans e.symm) mult hpos).comp idx idx.injective
  obtain ⟨n,hn,_,run⟩ := choose points ind
  have hn' : 0 < n := by omega
  obtain ⟨Z,grp,comm,fin,P,H,f,r,v,sq,gH,cH,mf,mr,mv,model,he⟩ :=
    chainMilneSelection S₁ (pic S₁) points ind n hn
  let pole := 1 + ∑ i : I, Fintype.card (Option (Bool × upperMarks i))
  have hpole : 1 ≤ pole := Nat.le_add_right _ _
  have hc : ∀ i : I, Fintype.card (Option (Bool × upperMarks i)) ≤ pole := by
    intro i
    exact (Finset.single_le_sum (f:=fun j : I => Fintype.card (Option (Bool × upperMarks j)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_add_left _ _)
  let model' := fun j : PairIndex I => show ActionMilneModel (f j) S₁.M.e
      (restrictPoints S₁.M.A.variety (fieldPointArrow K ℂ)
        ((1 : ℤ) • markedGroundMap (r ≫ Pi.π (fun _ : I => S₁.M.A.variety) j.val.2) ((n : ℤ) • P))) from by
    rw [one_smul, map_zsmul]
    exact model j
  refine ⟨S₀,S₁,n*mult,Nat.mul_pos hn' hpos,
    dvd_mul_of_dvd_right (dvd_mul_right _ _) _,dvd_mul_of_dvd_right (dvd_mul_left _ _) _,
    Z,grp,comm,fin,(n : ℤ) • P,H,f,r,v,sq,gH,cH,mf,mr,mv,
    model',pole,hpole,hc,?_,run n hn' (dvd_refl n) P f r v sq model' he pole hpole hc⟩
  refine windowGroundProjection _ S₁.M.A S₁.b (fun i => (n : ℤ) • points i)
    (fun i => eK (windowDirectionPoints (K:=K) Wint (n * mult) (idx i))) ?_ r ((n : ℤ) • P) ?_
  · intro i
    rw [read]
    simp only [points,map_zsmul,AddEquiv.apply_symm_apply,natCast_zsmul,
      windowDirectionPoints,mul_smul,map_nsmul]
    rfl
  · funext i
    rw [map_zsmul]
    exact congrArg (fun x => (n : ℤ) • x) (congrFun he i)
#print axioms entry75BernardiSharedScaled
end
end Q484.JointCrystal


