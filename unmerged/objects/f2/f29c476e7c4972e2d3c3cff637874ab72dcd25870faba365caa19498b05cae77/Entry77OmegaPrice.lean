import Q484.Katz.Entry77PureOmega
import Q484.Katz.Entry77BuildGeometry
import Q484.SingleCrystal.ChainOmegaHeightPair
open CategoryTheory Q484.Readout
namespace Q484.Katz
open Q484.JointCrystal
open Q484.Height Q484.HeightFull Q484.Crystal Q484.Height.MarkedProjection
open Q484.Local Q484.Division WeierstrassCurve.Affine NumberField Finset IsDedekindDomain
open Q484.Upper Q484.AddChange Q484.Height.ComplexFactor
open scoped Classical NumberField
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {I : Type} [LinearOrder I] [Fintype I]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] {d : ℕ}
local notation "WindowLabels" => (upperMarks (I:=I))
local notation "NoLabels" => (fun _ : Fin 2 => Empty)
local notation "Blk" => CurveBoxBlock I
local notation "Idx" => I ⊕ (Bool × Fin 2)


open Q484.Height.MarkedUnit Real
attribute [local instance] modeLabelsFintype


open Q484.HeightGrid Q484.Geometry Q484.AddSection Q484.AddGraph Q484.Projection.ProjectiveChart
open AlgebraicGeometry
open scoped CategoryTheory.MonObj
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 50000
open Q484.SingleCrystal Q484.Mixed
set_option maxHeartbeats 14000000
set_option synthInstance.maxSize 12000
set_option backward.isDefEq.respectTransparency true

theorem entry77OmegaPrice [IsEmpty I] [Finite (PairIndex I)] {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {G : Type} [AddCommGroup G] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [Algebra K L] [IsUltrametricDist L] [CompleteSpace L]
    [IsAlgClosed L]
    (M : Bool → WeierstrassCurve K) [∀ i, (M i).IsElliptic]
    (integral : ∀ i, ‖algebraMap K L (M i).a₁‖ ≤ 1 ∧ ‖algebraMap K L (M i).a₂‖ ≤ 1 ∧
      ‖algebraMap K L (M i).a₃‖ ≤ 1 ∧ ‖algebraMap K L (M i).a₄‖ ≤ 1 ∧ ‖algebraMap K L (M i).a₆‖ ≤ 1)
    (g₂ g₃ : Bool → K) (eq₂ : ∀ i, g₂ i = (M i).c₄/12) (eq₃ : ∀ i, g₃ i = (M i).c₆/216)
    (M₀ M₁ : ManyNodeVectorModel K)
    {S A X Y ζ : ℂ → ℂ} (disc : SlopeDisc S A X Y ζ ⊤)
    (iotaMap : (markedShort (g₂ true) (g₃ true)).Point →+ G) (quotient : ℂ →+ G)
    {Λ quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods S Λ quasi)
    (exactness : ∀ z, quotient z = 0 ↔ ∃ a, Λ a = z)
    (logBase : (markedShort (g₂ true) (g₃ true)).Point → ℂ) (law : ∀ a, quotient (logBase a) = iotaMap a)
    (zeros : ∀ z, S z = 0 ↔ quotient z = 0)
    (hx₀ : ∀ a z, quotient z = iotaMap a → a ≠ 0 → algebraMap K ℂ (markedX a) = X z)
    (hy₀ : ∀ a z, quotient z = iotaMap a → a ≠ 0 → algebraMap K ℂ (markedY a) = Y z)
    (ode : ∀ v, S v ≠ 0 → deriv Y v = 6 * X v ^ 2 - algebraMap K ℂ (g₂ true) / 2)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (hpn : ‖(p : L)‖ = (p : ℝ)⁻¹)
    (family₀ : ∀ σ : K →ₐ[ℚ] ℂ, letI := σ.toRingHom.toAlgebra; MarkedArchClassical M₀.E M₀.e M₀.s M₀.c (g₂ false))
    (family₁ : ∀ σ : K →ₐ[ℚ] ℂ, letI := σ.toRingHom.toAlgebra; MarkedArchClassical M₁.E M₁.e M₁.s M₁.c (g₂ true))
    {D : Type} [Field D] [Algebra K D] [DecidableEq D]
    [CharZero D] [IsAlgClosed D] [IsGalois K D] [IsAlgClosure K D] [Algebra.IsAlgebraic ℚ D]
    [Algebra D ℂ] [IsScalarTower K D ℂ]
    [∀ i, (markedShort (g₂ i) (g₃ i)).IsElliptic]
    (d₀ : CurveBetti (markedShort (g₂ false) (g₃ false)) D)
    (d₁ : CurveBetti (markedShort (g₂ true) (g₃ true)) D)
    (b₀ : M₀.A.pointsOver D ≃+ Point ((markedShort (g₂ false) (g₃ false)).baseChange D))
    (b₁ : M₁.A.pointsOver D ≃+ Point ((markedShort (g₂ true) (g₃ true)).baseChange D))
    (hb₁ : letI := weierstrassAction (markedShort (g₂ true) (g₃ true)) D
           ∀ (g : D ≃ₐ[K] D) y, b₁ (g • y) = g • b₁ y)
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (heq : place = markedPlace (algebraMap K L))
    {Aπ : Type*} [AddCommGroup Aπ] (Dchart : WindowTowerChart Aπ I)
    (g : Idx → K) (yc : ∀ i, Labels WindowLabels i → K) (imag : K)
    (source :
  ∀ (F : IntermediateField K D) [FiniteDimensional K F] [Normal K F],
  letI : NumberField F := towerNumberField K F
  letI : IsScalarTower ℚ K F := by infer_instance
  letI : IsGalois K F := towerGalois K F
  letI : Fintype (F ≃ₐ[K] F) := Fintype.ofFinite _
  letI : DecidableEq ↥F := Classical.typeDecidableEq _
  ∀ (Z : Type) [AddCommGroup Z] [Subsingleton Z] [DistribMulAction (F ≃ₐ[K] F) Z]
    (N : ℕ) [NeZero N], ¬ p ∣ N →
  ∀ (P Q : Z) (hQ : N • Q = P) (c : killedBy N Z ≃+ TorsionCoords I N)
    (β₀ : killedBy N (M₀.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (β : killedBy N (M₁.A.pointsOver F) ≃+ ZMod N × ZMod N),
    (∀ z, β₀ z = d₀.basis N (NeZero.ne _) (torsionProjection N
      (b₀.toAddMonoidHom.comp (towerPoints K F D M₀.A.variety)) z)) →
    (∀ z, β z = d₁.basis N (NeZero.ne _) (torsionProjection N
      (b₁.toAddMonoidHom.comp (towerPoints K F D M₁.A.variety)) z)) →
    let A₀ := M₀.A.pointsOver F
    let A₁ := M₁.A.pointsOver F
    ∃ (φ₀ : A₀ →+ Point ((markedShort (g₂ false) (g₃ false)).baseChange F))
    (φ₁ : A₁ →+ Point ((markedShort (g₂ true) (g₃ true)).baseChange F))
    , Function.Injective φ₀ ∧ Function.Injective φ₁ ∧
    ( ∀ y, Point.map (W' := markedShort (g₂ true) (g₃ true)) (IsScalarTower.toAlgHom K F D) (φ₁ y) =
      b₁ (towerPoints K F D M₁.A.variety y)) ∧
    ( ∀ z x y h, φ₀ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M₀.e ⁻¹ᵁ U K 2, pivotRatios M₀.e 2 z hy = ![x,y,1]) ∧
    ( ∀ z x y h, φ₁ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M₁.e ⁻¹ᵁ U K 2, pivotRatios M₁.e 2 z hy = ![x,y,1]) ∧
    let inc := algebraMap K F
    let j := abscissaPoint (markedShort (g₂ true) (g₃ true)) inc
    let W := ((markedShort (g₂ true) (g₃ true)).baseChange F).toAffine
    ∃ (iotaMap' : W.Point →+ G) (log' : W.Point → ℂ),
      (∀ a, iotaMap' (j a) = iotaMap a) ∧ (∀ a, quotient (log' a) = iotaMap' a) ∧
      Function.Injective iotaMap' ∧
      (∀ a z, quotient z = iotaMap' a → a ≠ 0 → algebraMap F ℂ (markedX a) = X z) ∧
      (∀ a z, quotient z = iotaMap' a → a ≠ 0 → algebraMap F ℂ (markedY a) = Y z) ∧
    let pv : Z →+ (I → M₁.E.ambientPoints F) := 0
    let pr : ∀ i, WindowLabels i → ℤ →+ A₁ := 0
    let κ : ∀ i j, (pr i j).ker ≃+ Additive Fˣ := fun i => isEmptyElim i
    let sec : ∀ i, WindowLabels i → A₁ → ℤ := 0
    let hsec : ∀ i j a, pr i j (sec i j a) = a := fun i => isEmptyElim i
    let lift : ∀ i, WindowLabels i → Z →+ ℤ := 0
    let vec := ManyNodeVectorModel.vector M₀ M₁ β₀ β pv
    let tor := fun (r : ZMod N) z (_ : Fin 2 → A₀) (b : Fin 2 → A₁) =>
      hpMarkedTor pr κ sec hsec (fun i j => lift i j) r z (fun _ => b)
    ChainDoubleInput P Q hQ c β₀ β (Fintype.equivFin (Col I (PairIndex I))).symm Dchart.Ω₀ Dchart.Ω₁ 0 0 Dchart.chart Dchart.periods imag g yc
      (markedShort (g₂ false) (g₃ false)) (markedShort (g₂ true) (g₃ true))
      (fun _ _ => 0) 0 φ₀ φ₁ vec tor (IsScalarTower.toAlgHom ℚ F ℂ)) :
    ∃ Csample : ℝ, 0 ≤ Csample ∧
      Entry77PointPrice (markedShort (g₂ true) (g₃ true)) (markedShort (g₂ false) (g₃ false))
        M₀.A M₁.A d₀ d₁ b₀ b₁ p place Dchart g yc imag Csample := by
  obtain ⟨hΩ,hhΩ,norm,price⟩ := entry77PureOmega (I:=I) (d:=Fintype.card (Col I (PairIndex I))) (G:=G) L M integral
    g₂ g₃ eq₂ eq₃ M₀ M₁ ((markedShort (g₂ false) (g₃ false)).baseChange D).toAffine
    ((markedShort (g₂ true) (g₃ true)).baseChange D).toAffine (algebraMap K D) rfl
  obtain ⟨h',_,norm',both⟩ := chainOmegaHeightPair D M g₂ g₃ eq₂ eq₃
  have uniq : hΩ = h' := by
    funext x
    let F := IntermediateField.adjoin K ({x} : Set D)
    letI : FiniteDimensional K F := IntermediateField.finiteDimensional_adjoin
      (fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R:=K) x).isIntegral)
    letI : FiniteDimensional ℚ F := Module.Finite.trans K F
    letI : NumberField F := {}
    let a : F := ⟨x,IntermediateField.subset_adjoin _ _ (Set.mem_singleton x)⟩
    exact (norm F F.val.toRingHom a).trans (norm' F F.val.toRingHom a).symm
  subst h'
  obtain ⟨ht₀,h₀,par₀,diff₀⟩ := both false
  obtain ⟨ht₁,h₁,par₁,diff₁⟩ := both true
  obtain ⟨Csample,hs,finish⟩ := price ht₀ ht₁ par₀ par₁ h₀ h₁ diff₀ diff₁ disc iotaMap quotient h
    exactness logBase law zeros hx₀ hy₀ ode p hpn family₀ family₁ b₁ hb₁
  refine ⟨Csample,hs,?_⟩
  intro F _ _
  letI : NumberField F := towerNumberField K F
  letI : IsScalarTower ℚ K F := by infer_instance
  letI : IsGalois K F := towerGalois K F
  letI : Fintype (F ≃ₐ[K] F) := Fintype.ofFinite _
  intro Z _ _ _ N _ cop P Q hQ c β₀ β match₀ match₁ x q hq
  obtain ⟨φ₀,φ₁,inj₀,inj₁,cast₁,compat₀,compat₁,iotaMap',log',comm,law',injι,hx,hy,input⟩ :=
    source F Z N cop P Q hQ c β₀ β match₀ match₁
  have model (i : Bool) :
      (((markedShort (g₂ i) (g₃ i)).baseChange F).map (algebraMap F D)).toAffine =
        ((markedShort (g₂ i) (g₃ i)).baseChange D).toAffine := by
    change (WeierstrassCurve.map (WeierstrassCurve.map (markedShort (g₂ i) (g₃ i)) (algebraMap K F)) (algebraMap F D)).toAffine = _
    rw [WeierstrassCurve.map_map, ← IsScalarTower.algebraMap_eq K F D]
    rfl
  refine ⟨markedShort (g₂ false) (g₃ false),markedShort (g₂ true) (g₃ true),?_⟩
  haveI : ∀ i, ((markedShort (g₂ i) (g₃ i)).baseChange F).IsElliptic := by
    intro i
    letI : (markedShort (g₂ i) (g₃ i)).IsElliptic := inferInstance
    constructor
    change IsUnit (WeierstrassCurve.map (markedShort (g₂ i) (g₃ i)) (algebraMap K F)).Δ
    rw [WeierstrassCurve.map_Δ]
    exact (markedShort (g₂ i) (g₃ i)).isUnit_Δ.map _
  exact finish (F:=↥F) (Z:=Z) (N:=N) x (Fintype.equivFin (Col I (PairIndex I))).symm
    cop place heq P Q hQ c β₀ β φ₀ φ₁ inj₀ inj₁ cast₁ compat₀ compat₁ (algebraMap F D)
    (model false) (model true) (fun z => (IsScalarTower.algebraMap_apply K F D z).symm)
    iotaMap' log' comm law' injι hx hy Dchart.Ω₀ Dchart.Ω₁ Dchart.chart Dchart.periods
    imag g yc (IsScalarTower.toAlgHom ℚ F ℂ) hq input
#print axioms entry77OmegaPrice
end Q484.Katz
