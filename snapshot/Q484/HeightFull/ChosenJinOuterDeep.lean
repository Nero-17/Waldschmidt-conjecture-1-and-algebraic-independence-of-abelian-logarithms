import Q484.HeightFull.ChosenJinOuter
import Q484.HeightFull.ChosenJinDeep
open Q484.HeightDisk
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
local instance (priority := 2000) ChosenJinOuterDeepDecidable {D : Type} [Field D] [Algebra K D] (T : IntermediateField K D) :
    DecidableEq (↥T) := Classical.typeDecidableEq _

attribute [local instance] WindowTorus.group WindowTorus.comm ActionMilneModel.hinc
open Q484.HeightComplex Q484.Main Q484.Curve AlgebraicGeometry.AffineSpace
attribute [local instance] ActionJinModel.group ActionJinModel.comm
def chosenJinFixedFrame (L : Type) [NontriviallyNormedField L] [CharZero L]
    [Algebra K L] [IsUltrametricDist L] [CompleteSpace L]
    (M : WeierstrassCurve K) [M.IsElliptic]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (P : I → (markedShort (M.c₄/12) (M.c₆/216)).Point) (n : ℕ) : Prop :=
    letI := entry75ShortElliptic M
    let E := M.map (algebraMap K L)
    let J := markedShort (M.c₄/12) (M.c₆/216)
    let h₄ : J.a₄ = -M.c₄/48 := by change -(M.c₄/12)/4 = _; ring
    let h₆ : J.a₆ = -M.c₆/864 := by change -(M.c₆/216)/4 = _; ring
    let s4 : algebraMap K L J.a₄ = -E.c₄/48 := by
      rw [h₄,map_div₀,map_neg,map_ofNat,WeierstrassCurve.map_c₄]
    let s6 : algebraMap K L J.a₆ = -E.c₆/864 := by
      rw [h₆,map_div₀,map_neg,map_ofNat,WeierstrassCurve.map_c₆]
    letI : E.IsElliptic := ⟨by rw [WeierstrassCurve.map_Δ]; exact M.isUnit_Δ.map _⟩
    ∃ W T : PowerSeries L, LongWEquation E W ∧
    PowerSeries.derivative (PowerSeries.X*T) = PowerSeries.subst (PowerSeries.X*T) (longField E W) ∧
    ∃ H₀ : AddSubgroup E.toAffine.Point, ∃ e : parameterDisk p L ≃+ H₀,
    (∀ q : parameterDisk p L, (e q).val = longGroupPoint E W T q.val) ∧
    ∃ pt : I → L, (∀ i, ‖pt i‖ ≤ ((p:ℝ)^6)⁻¹) ∧
    (∀ i, rankArchDiskLong J (algebraMap K L) E rfl rfl rfl s4 s6
       (n • P i) = longGroupPoint E W T (pt i)) 

theorem chosenJinOuterDeep
    (L : Type) [NontriviallyNormedField L] [CharZero L]
    [Algebra K L] [IsUltrametricDist L] [CompleteSpace L]
    [IsAlgClosed L]
    (M : Bool → WeierstrassCurve K) [∀ i, (M i).IsElliptic]
    (integral : ∀ i, ‖algebraMap K L (M i).a₁‖ ≤ 1 ∧ ‖algebraMap K L (M i).a₂‖ ≤ 1 ∧
      ‖algebraMap K L (M i).a₃‖ ≤ 1 ∧ ‖algebraMap K L (M i).a₄‖ ≤ 1 ∧ ‖algebraMap K L (M i).a₆‖ ≤ 1)
    {D : Type} [Field D] [Algebra K D] [IsGalois K D] [IsAlgClosed D] [CharZero D] [DecidableEq D]
    [Algebra D ℂ] [IsScalarTower K D ℂ]
    :
    let g₂ := fun i => (M i).c₄/12
    let g₃ := fun i => (M i).c₆/216
    letI hs : ∀ i, (markedShort (g₂ i) (g₃ i)).IsElliptic := fun i => by
      exact entry75ShortElliptic (M i)
    letI hc : ∀ i, (((markedShort (g₂ i) (g₃ i)).baseChange K).baseChange ℂ).IsElliptic := fun i => by
      exact ⟨by
        change IsUnit (((markedShort (g₂ i) (g₃ i)).map (algebraMap K K)).map (algebraMap K ℂ)).Δ
        rw [WeierstrassCurve.map_Δ,WeierstrassCurve.map_Δ]
        exact (((markedShort (g₂ i) (g₃ i)).isUnit_Δ).map _).map _⟩
    ∀
    {jin : ∀ i, ActionJinModel (markedShort (g₂ i) (g₃ i)).a₄ (markedShort (g₂ i) (g₃ i)).a₆}
    (fm : ∀ i, ActionJinClassification (jin i))
    (law : ∀ i, ActionArchLaw (g₂ i) (g₃ i) (jin i))
    (lattice : entry75LatticeExistence) (uniform : entry75ShortUniformization)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (imag : K) (hi : algebraMap K ℂ imag = Complex.I)
    (k : ℕ) (hk : 0 < k),
    let place := markedPlace (algebraMap K L)
    let hn : ‖(p : L)‖ = (p : ℝ)⁻¹ := by
      rw [← map_natCast (algebraMap ℚ_[p] L),norm_algebraMap,norm_one,mul_one,Padic.norm_p]
    letI := markedPlace_isMaximal (algebraMap K L) (Fact.out : p.Prime) hn
    letI := markedPlace_liesOver (algebraMap K L) (Fact.out : p.Prime) hn
    ∃ (S₀ : Entry75JinSelection (g₂ false) (g₃ false) D (jin false))
      (S₁ : Entry75JinSelection (g₂ true) (g₃ true) D (jin true)),
    ∃ base : S₁.M.A.points →+ (markedShort (g₂ true) (g₃ true)).Point, Function.Injective base ∧
    ∀ (points : I → S₁.M.A.points), LinearIndependent ℤ points →
    ∃ n : ℕ, 2 ≤ n ∧ k ∣ n ∧ chosenJinFixedFrame L (M true) p (fun i => base (points i)) n ∧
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
    (he : (fun i => markedGroundMap (r ≫ Pi.π (fun _ : I => S₁.M.A.variety) i) P) = points),
    let pole := 1 + ∑ i : I, Fintype.card (Option (Bool × upperMarks i))
    let marks := fun i => (1 : ℤ) • markedGroundMap (r ≫ Pi.π (fun _ : I => S₁.M.A.variety) i) ((n : ℤ) • P)
    (∀ i, S₁.b (mapFieldPoints (r ≫ Pi.π (fun _ : I => S₁.M.A.variety) i)
      (restrictPoints Z (fieldPointArrow K D) ((n : ℤ) • P))) =
      weierstrassBasePoint (markedShort (g₂ true) (g₃ true)) D (n • base (points i))) ∧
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
  intro g₂ g₃ jin fm law lattice uniform p _ _ imag hi k hk place hn
  letI := markedPlace_isMaximal (algebraMap K L) (Fact.out : p.Prime) hn
  letI := markedPlace_liesOver (algebraMap K L) (Fact.out : p.Prime) hn
  letI hs : ∀ i, (markedShort (g₂ i) (g₃ i)).IsElliptic := fun i => entry75ShortElliptic (M i)
  letI hc : ∀ i, (((markedShort (g₂ i) (g₃ i)).baseChange K).baseChange ℂ).IsElliptic := fun i => by
    exact ⟨by
      change IsUnit (((markedShort (g₂ i) (g₃ i)).map (algebraMap K K)).map (algebraMap K ℂ)).Δ
      rw [WeierstrassCurve.map_Δ,WeierstrassCurve.map_Δ]
      exact (((markedShort (g₂ i) (g₃ i)).isUnit_Δ).map _).map _⟩
  obtain ⟨S₀,S₁,base,inj,choose⟩ := chosenJinOuter (I:=I) L M integral (D:=D) (jin:=jin)
    fm law lattice uniform p imag hi k hk
  refine ⟨S₀,S₁,base,inj,?_⟩
  intro points hind
  let E := (M true).map (algebraMap K L)
  let J := markedShort (g₂ true) (g₃ true)
  let h₄ : J.a₄ = -(M true).c₄/48 := by change -((M true).c₄/12)/4 = _; ring
  let h₆ : J.a₆ = -(M true).c₆/864 := by change -((M true).c₆/216)/4 = _; ring
  let s4 : algebraMap K L J.a₄ = -E.c₄/48 := by
    rw [h₄,map_div₀,map_neg,map_ofNat,WeierstrassCurve.map_c₄]
  let s6 : algebraMap K L J.a₆ = -E.c₆/864 := by
    rw [h₆,map_div₀,map_neg,map_ofNat,WeierstrassCurve.map_c₆]
  letI : E.IsElliptic := ⟨by rw [WeierstrassCurve.map_Δ]; exact (M true).isUnit_Δ.map _⟩

  obtain ⟨W,T,hw,hflow,H₀,e,he,m,hm,deep⟩ :=
    chosenJinDeep L p (M true) J rfl rfl rfl h₄ h₆ s4 s6 (integral true) (fun i => base (points i))
  obtain ⟨n,hn,hk',hd,go⟩ := choose points hind m hm
  obtain ⟨pt,hpt,hbase⟩ := deep n hd
  exact ⟨n,hn,hk',⟨W,T,hw,hflow,H₀,e,he,pt,hpt,hbase⟩,go⟩
#print axioms chosenJinOuterDeep
end
end Q484.JointCrystal
