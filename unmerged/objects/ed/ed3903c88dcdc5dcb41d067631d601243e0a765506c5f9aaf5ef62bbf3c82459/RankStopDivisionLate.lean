import Q484.HeightFull.RankStopUnique
import Q484.HeightFull.RankStopMilneKernel
import Q484.HeightFull.RankStopMilneLate
import Q484.HeightFull.MarkedOrbitDirection
import Q484.HeightFull.MarkedOrbitField
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false

variable {L I : Type} [Field L] [NumberField L] [Fintype I] [LinearOrder I] {A : AbelianVariety L}
    (E : VectorExtension A) (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) L = A.variety.hom)
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i) (k : Fin E.degree) (R : I → E.points)

open Real WeierstrassCurve.Affine
open Q484.Crystal Q484.Height
open Q484.Height.MarkedProjection
open Q484.Height.ComplexFactor
variable [Nonempty I] 
local instance rankDivisionLabFinite : ∀ i, Fintype (Labels (upperMarks (I:=I)) i) := modeLabelsFintype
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
local instance rankDivisionProjectionMon : IsMonHom E.projection :=
  isMonHom_of_additive E.projection E.additive
open Q484.Tensor Q484.Quant Q484.OnePlaceFull Q484.Smooth Q484.Arch Q484.Criterion
open Q484.Mixed Q484.TraceNext Q484.TraceFull Q484.Spectral Q484.General Q484.Corners Q484.Compression
open Q484.ChartPhysical Q484.FourierCut Q484.OneEquation Q484.TraceComplex Q484.ExtensionsFull
open scoped NumberField
open Q484.HeightFull.MarkedArchClassical
open CategoryTheory.Limits Q484.HeightComplex
set_option quotPrecheck false
local notation "labelPair" => (fun (i : I) (j : upperMarks i) => (⟨(i,j.val),j.property⟩ : PairIndex I))
noncomputable local instance (priority := high) rankDivDecidable {B : Type} [Field B] [Algebra L B]
    (F : IntermediateField L B) : DecidableEq F := fun a b => Classical.propDecidable (a = b)

attribute [-instance] IntermediateField.instSMulSubtypeMem in
set_option maxHeartbeats 7200000 in
theorem rankStopDivisionLate (g₂ g₃ : L) [(markedShort g₂ g₃).IsElliptic]
    (prime : ℕ) [Fact prime.Prime] (Cp : Type) [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp]
    [IsUltrametricDist Cp] [NormedAlgebra ℚ_[prime] Cp]
    (φ₀ : A.points →+ (markedShort g₂ g₃).Point)
    (G : Over (Spec (.of L))) [GrpObj G] [IsCommMonObj G]
    (torus : PairIndex I → Over (Spec (.of L))) [∀ j, GrpObj (torus j)] [∀ j, IsCommMonObj (torus j)]
    (torBase : ∀ j, torus j ⟶ A.variety) [∀ j, IsMonHom (torBase j)]
    (G₀ : Over (Spec (.of L))) [GrpObj G₀] [IsCommMonObj G₀]
    (u₀ : G₀ ⟶ (∏ᶜ fun _ : I => A.variety)) (v₀ : G₀ ⟶ (∏ᶜ torus))
    (sq : IsPullback u₀ v₀ (fibreBaseArrow I A.variety) (fibreTupleArrow torBase))
    [∀ j, IsMonHom (u₀ ≫ Pi.π (fun _ : I => A.variety) j)] [∀ j, IsMonHom (v₀ ≫ Pi.π torus j)]
    (r₀ : G ⟶ G₀) (vE : G ⟶ ∏ᶜ fun _ : I => E.total)
    (joint : IsPullback r₀ vE u₀ (Pi.lift fun i => Pi.π (fun _ : I => E.total) i ≫ E.projection))
    [IsMonHom r₀] [∀ i, IsMonHom (vE ≫ Pi.π (fun _ : I => E.total) i)] 
    (Rstar : schemePoints G (fieldSource L)) (n₀ : ℕ)
    (place : Ideal (𝓞 L)) [place.IsMaximal] [place.LiesOver (Ideal.span {(prime : ℤ)})]
    (d a : ℕ) (timeA : ℝ) (idx : Fin d ≃ Col I (PairIndex I))
    (proj : ℂ →+ (markedShort (algebraMap L ℂ g₂) (algebraMap L ℂ g₃)).Point)
    (Λ : ℤ × ℤ →+ ℂ) (imag : L)
    {K : Type} [Field K] [Algebra L K] [IsGalois L K] [IsAlgClosed K] [Algebra K ℂ] [IsScalarTower L K ℂ]
    [LocallyOfFiniteType G₀.hom] [LocallyOfFiniteType A.variety.hom] [CharZero K] [DecidableEq K]
    (D F : IntermediateField L K) [FiniteDimensional L F] [Normal L F]
    (m deg : ℕ) (θ : ℝ) (w₀ : Col I (PairIndex I) → ℂ) (limit : ℕ) [NeZero (m^a)]
    (shape : IsColumnComposite G₀ A.variety (m^a) (markedGroundMap r₀ Rstar) D F)
    (cop : ¬ prime ∣ m^a) (hc : n₀.Coprime (m^a))
    (exp : ℂ →+ Point (((markedShort g₂ g₃).baseChange K).baseChange ℂ))
    (hexp : Function.Surjective exp) (hinj : Function.Injective Λ)
    (exactness : ∀ z, exp z = 0 ↔ ∃ k, Λ k = z)
    (identify : A.pointsOver K ≃+ Point ((markedShort g₂ g₃).baseChange K))
    (incl : ∀ j, IntegralTorus.schemeTorus L Unit ⟶ torus j)
    (incMap : ∀ j, Additive Kˣ →+ fieldRows (torus j) K)
    (inj : ∀ j, Function.Injective (incMap j))
    (hex : ∀ j y, identify (mapFieldPoints (L:=K) (torBase j) y) = 0 ↔ ∃ z, incMap j z = y)
    (hinc : ∀ j z, (incMap j z).toMul = unitPoint L K Unit (fun _ => z) ≫ incl j)
    (heightE C₀ uCost C : ℝ)
    (hu : let w := max 157 (⌈timeA⌉₊+1) + 7
          ((w+w+50+130:ℕ):ℝ) ≤ uCost)
    (hC₀ : ((max 157 (⌈timeA⌉₊+1) + 7 +154+50:ℕ):ℝ) ≤ C₀) (hC : 1 ≤ C) :
    let N := m^a
    let source := n₀ • Rstar
    let w := max 157 (⌈timeA⌉₊+1) + 7
    (∃ (F : IntermediateField L K) (_ : FiniteDimensional L F) (_ : Normal L F),
    D ≤ F ∧ IsColumnComposite G₀ A.variety (m^a) (markedGroundMap r₀ Rstar) D F ∧
    Function.Surjective (torsionProjection (m^a) (towerPoints L F K G₀)) ∧
    let _ : NumberField F := towerNumberField L F
    (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ (m:ℝ)^(a * (labelExponent I + 2) + 1) ∧
    ∃ (σF : F →ₐ[ℚ] ℂ) (ζ : F),
    σF (algebraMap L F imag) = Complex.I ∧ σF ζ = ZMod.stdAddChar (1 : ZMod (m^a)) ∧ ζ ^ (m^a) = 1 ∧
    let _ : Algebra F ℂ := σF.toRingHom.toAlgebra
    ∃ (_ : IsScalarTower L F ℂ) (_ : ∀ x : F, σF x = algebraMap K ℂ (algebraMap F K x)),
    let σ := algebraMap L F
    let move := markedTransport (markedComplexCurve (F:=F) g₂ g₃)
    let uni := move.symm.toAddMonoidHom.comp proj
    let Z := schemePoints G (Over.mk (fieldSpecMap L F))
    let p := AddMonoidHom.pi (fun i => mapFieldPoints (L:=F) ((vE ≫ Pi.π (fun _ : I => E.total) i)))
    let pr := fun i j => mapFieldPoints (L:=F) (torBase (labelPair i j))
    let lift := fun i j => mapFieldPoints (L:=F) ((r₀ ≫ v₀ ≫ Pi.π torus (labelPair i j)))
    ∀ (aff : A.pointsOver F →+ Point ((markedShort g₂ g₃).baseChange F))
    (inj : Function.Injective aff)
    (hx : ∀ a, markedX (aff (restrictPoints A.variety (fieldPointArrow L F) a)) = σ (markedX (φ₀ a)))
    (hy : ∀ a, markedY (aff (restrictPoints A.variety (fieldPointArrow L F) a)) = σ (markedY (φ₀ a)))
    (compat : ∀ z x y h, aff z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2, pivotRatios e 2 z hy = ![x,y,1])
    (embedP : ↥(primesOverFinset place (𝓞 F)) → (F →+* Cp))
    (norm : ∀ v z, ‖embedP v z‖ = ‖algebraMap F (receiveField F prime place v) z‖)
    (cop : ¬ prime ∣ m^a),
    let inc := fun i j => incl (labelPair i j)
    ∃ (κ : ∀ i j, (pr i j).ker ≃+ Additive Fˣ),
      (∀ i j a, ((κ i j).symm a).val.toMul = IntegralTorus.unitPoint L F Unit (fun _ => a) ≫ inc i j) ∧
    ∀ (heightE C₀ uCost C : ℝ)
    (fw : complexBallApproximation F)
    (hu : (((max 157 (⌈timeA⌉₊+1) + 7)+(max 157 (⌈timeA⌉₊+1) + 7)+50+130:ℕ):ℝ) ≤ uCost)
    (hC₀ : (((max 157 (⌈timeA⌉₊+1) + 7)+154+50:ℕ):ℝ) ≤ C₀) (hC : 1 ≤ C),
    ∃ β : killedBy (m^a) (A.pointsOver F) ≃+ ZMod (m^a) × ZMod (m^a),
    ∃ (Q : Z) (div : (m^a) • Q = restrictPoints G (fieldPointArrow L F) (n₀ • Rstar)),
    ∃ basis : killedBy (m^a) Z ≃+ TorsionCoords I (m^a),
    (∀ x i, E.project _ (p (basis.symm x).val i) = (β.symm (x.1 i)).val) ∧
    (∀ v : ℤ × ℤ, complexPointEmbedding (markedShort g₂ g₃) F (aff (β.symm ((v.1 : ZMod (m^a)),(v.2 : ZMod (m^a)))).val) = uni (Λ v / ((m^a):ℂ))) ∧
    (∃ root : ZMod (m^a) ≃+ killedBy (m^a) (Additive Fˣ),
      algebraMap F ℂ ((root 1).val.toMul : F) = Complex.exp (2 * Real.pi * Complex.I / ((m^a):ℂ)) ∧
      ∀ v, (basis v).1 = 0 → ∀ (i : I) (j : upperMarks i), lift i j v.val = ((κ i j).symm (root ((basis v).2 ⟨(i,j.val),j.property⟩)).val).val) ∧
    let act := columnProduct (columnLinear (m^a) (restrictPoints G (fieldPointArrow L F) (n₀ • Rstar)) Q div
      (fun g : F ≃ₐ[L] F => smul_extendPoints g (n₀ • Rstar)) basis) (pureRepresentation (m^a) β)
    ModelAt L F a d m ((deg:ℝ)^((1+θ)/2)) (a * (labelExponent I + 2) + 1) 1 1 heightE ((2:ℝ)^30*((2*d+2:ℕ) + ((2*(limit+2):ℕ):ℝ)))
      C₀ uCost timeA 1 C ⊥ (fun g₁ => orbitGridUnit (N := (m^a)) idx (act g₁)) ((max 157 (⌈timeA⌉₊+1) + 7)₀ ∘ idx)) →
    letI : NumberField F := towerNumberField L F
    (∀ (σF : F →ₐ[ℚ] ℂ),
      letI : Algebra F ℂ := σF.toRingHom.toAlgebra
      ∀ [IsScalarTower L F ℂ],
    let σ := algebraMap L F
    let move := markedTransport (markedComplexCurve (F:=F) g₂ g₃)
    let uni := move.symm.toAddMonoidHom.comp proj
    ∃ (aff : A.pointsOver F →+ Point ((markedShort g₂ g₃).baseChange F))
    (_ : Function.Injective aff)
    (_ : ∀ a, markedX (aff (restrictPoints A.variety (fieldPointArrow L F) a)) = σ (markedX (φ₀ a)))
    (_ : ∀ a, markedY (aff (restrictPoints A.variety (fieldPointArrow L F) a)) = σ (markedY (φ₀ a)))
    (_ : ∀ z x y h, aff z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2, pivotRatios e 2 z hy = ![x,y,1])
    (embedP : ↥(primesOverFinset place (𝓞 F)) → (F →+* Cp))
    (_ : ∀ v z, ‖embedP v z‖ = ‖algebraMap F (receiveField F prime place v) z‖)
    (_ : complexBallApproximation F)
    (ψF : Point (((markedShort g₂ g₃).baseChange F).baseChange ℂ) ≃+ A.pointsOver ℂ)
    (ψK : Point (((markedShort g₂ g₃).baseChange K).baseChange ℂ) ≃+ A.pointsOver ℂ),
    (∀ x, ψF (complexPointEmbedding (markedShort g₂ g₃) F (aff x)) =
      restrictPoints A.variety (changeArrow (IsScalarTower.toAlgHom L F ℂ)) x) ∧
    (∀ x, ψK (complexPointEmbedding (markedShort g₂ g₃) K (identify x)) =
      restrictPoints A.variety (changeArrow (IsScalarTower.toAlgHom L K ℂ)) x) ∧
    ∀ z, ψF (uni z) = ψK (exp z)) →
    let π₀ := fun j => identify.toAddMonoidHom.comp (mapFieldPoints (L:=K) (torBase j))
    let φ := (schemeFibreEquiv (L:=K) torBase u₀ v₀ sq).trans
      (fibreChange identify (fun j => mapFieldPoints (L:=K) (torBase j)))
    let i := realizedInjection π₀ incMap hex φ
    let p := realizedProjection π₀ φ
    let ha := torsionCountOfPeriods (markedShort g₂ g₃) exp Λ hexp hinj exactness
    ∃ (Q : fieldRows G₀ F) (hQ : N • Q = restrictPoints G₀ (fieldPointArrow L F) (markedGroundMap r₀ Rstar))
      (β : killedBy N (A.pointsOver F) ≃+ ZMod N × ZMod N)
      (basis : killedBy N (fieldRows G₀ F) ≃+ TorsionCoords I N),
      (∀ z, (basis z).1 = coordinateKilledBy N I
        (algebraicBettiBasis (markedShort g₂ g₃) K exp Λ hexp hinj exactness N (NeZero.ne _) (ha _ (NeZero.ne _)))
        (torsionProjection N p (torsionProjection N (towerPoints L F K G₀) z))) ∧
      (∀ z r, torsionProjection N (towerPoints L F K G₀) z = torsionProjection N i r →
        (basis z).2 = coordinateKilledBy N (PairIndex I) (canonicalBettiRoot K N (NeZero.ne _)) r) ∧
    let act := columnProduct (scaledColumnLinear N _ Q hQ
      (fun g : F ≃ₐ[L] F => smul_extendPoints g (markedGroundMap r₀ Rstar)) basis (n₀:ℤ)) (pureRepresentation N β)
    ModelAt L F a d m ((deg:ℝ)^((1+θ)/2)) (a * (labelExponent I + 2) + 1) 1 1 heightE ((2:ℝ)^30*((2*d+2:ℕ) + ((2*(limit+2):ℕ):ℝ)))
      C₀ uCost timeA 1 C ⊥ (fun g₁ => orbitGridUnit (N := N) idx (act g₁)) (w₀ ∘ idx) := by
  intro N source w actual supply π₀ φ i p ha

  obtain ⟨F',fin',normal',_,shape',_,_,σF,ζ,_,_,_,tower,towerK,run⟩ := actual
  have eq : F' = F := rankStopUnique shape' shape
  subst F
  rename' F' => F
  letI : NumberField F := towerNumberField L F
  letI : Algebra F ℂ := σF.toRingHom.toAlgebra
  letI : IsScalarTower L F ℂ := tower
  letI : @IsScalarTower F K ℂ (Algebra.toSMul) (Algebra.toSMul) (Algebra.toSMul) := IsScalarTower.of_algebraMap_eq (fun x => towerK x)
  obtain ⟨aff,hf,hx,hy,compat,embedP,norm,fw,ψF,ψK,cF,cK,hproj⟩ := supply σF
  run_tac
    let lctx ← Lean.MonadLCtx.getLCtx
    for d in lctx do
      for id in (Lean.collectFVars {} d.type).fvarIds do
        if !lctx.contains id then
          let some app := d.type.find? (fun a => a.isApp && a.getAppArgs.contains (.fvar id)) | continue
          Lean.logError m!"missing {id.name} in {d.userName}, {app.getAppFn}, {app}"
  specialize run aff hf hx hy compat embedP norm cop
  refine Exists.elim run ?_
  intro κ hresult
  have hκ := hresult.1
  have finish := hresult.2
  obtain ⟨ker,hi,hp⟩ := rankStopMilneKernel torBase u₀ v₀ sq identify incMap hex
  let model := fun act : (F ≃ₐ[L] F) →* CoordinateAut (Col I (PairIndex I)) N =>
    ModelAt L F a d m ((deg:ℝ)^((1+θ)/2)) (a * (labelExponent I + 2) + 1) 1 1 heightE ((2:ℝ)^30*((2*d+2:ℕ) + ((2*(limit+2):ℕ):ℝ)))
      C₀ uCost timeA 1 C ⊥ (fun g₁ => orbitGridUnit (N := N) idx (act g₁)) (w₀ ∘ idx)
  rw [show p = _ from hp]
  exact rankStopMilneLate E u₀ r₀ vE joint (fun j => v₀ ≫ Pi.π torus j) incl incMap inj hinc i hi
    Rstar (markedGroundMap r₀ Rstar) rfl (markedShort g₂ g₃) exp Λ hexp hinj exactness N
    (ha _ (NeZero.ne _)) identify aff _ ψF ψK cF cK hproj hc torBase κ hκ ker model
    (finish heightE C₀ uCost C fw hu hC₀ hC)

#print axioms rankStopDivisionLate
end Q484.HeightFull














