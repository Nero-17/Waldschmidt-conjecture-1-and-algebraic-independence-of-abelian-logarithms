import Q484.Katz.Entry77PureDoubleAffine
import Q484.Katz.Entry77OmegaPrice
import Q484.SingleCrystal.ChainRootBettiCoordinates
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

open Q484.Height.SigmaPeriods
private theorem pureGroundXY {K D : Type} [Field K] [Field D] [Algebra K D] [DecidableEq D]
    [Algebra K ℂ] [Algebra D ℂ] [IsScalarTower K D ℂ]
    (W : WeierstrassCurve.Affine K) (betti : CurveBetti W D)
    {S X Y : ℂ → ℂ}
    (aff : ∀ z, S z ≠ 0 → ∃ he, betti.exp z = Point.some (X z) (Y z/2) he)
    (zeros : ∀ z, S z = 0 ↔ betti.exp z = 0)
    (a : W.Point) (z : ℂ) (e : betti.exp z = complexPointEmbedding W D (abscissaPoint W (algebraMap K D) a)) (ha : a ≠ 0) :
      algebraMap K ℂ (markedX a) = X z ∧ algebraMap K ℂ (markedY a) = Y z := by
    have hn : abscissaPoint W (algebraMap K D) a ≠ 0 := by
      cases a with
      | zero => exact (ha rfl).elim
      | some => intro h; cases h
    obtain ⟨_,hx,hy⟩ := gridAffineXY W betti.exp aff zeros (abscissaPoint W (algebraMap K D) a) z e hn
    simp only [IsScalarTower.algebraMap_apply K D ℂ]
    cases a with
    | zero => exact (ha rfl).elim
    | some x y h =>
      change algebraMap D ℂ (2 * algebraMap K D y) = Y z at hy
      change _ ∧ algebraMap D ℂ (algebraMap K D (2*y)) = _
      rw [map_mul (algebraMap K D), map_ofNat]
      exact ⟨hx,hy⟩

theorem entry77PurePrice [IsEmpty I] [Finite (PairIndex I)] {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    (L : Type) [NontriviallyNormedField L] [CharZero L]
    [Algebra K L] [IsUltrametricDist L] [CompleteSpace L]
    [IsAlgClosed L]
    (M : Bool → WeierstrassCurve K) [∀ i, (M i).IsElliptic]
    (integral : ∀ i, ‖algebraMap K L (M i).a₁‖ ≤ 1 ∧ ‖algebraMap K L (M i).a₂‖ ≤ 1 ∧
      ‖algebraMap K L (M i).a₃‖ ≤ 1 ∧ ‖algebraMap K L (M i).a₄‖ ≤ 1 ∧ ‖algebraMap K L (M i).a₆‖ ≤ 1)
    (g₂ g₃ : Bool → K) (eq₂ : ∀ i, g₂ i = (M i).c₄/12) (eq₃ : ∀ i, g₃ i = (M i).c₆/216)
    (M₀ M₁ : ManyNodeVectorModel K)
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
    (hb₀ : letI := weierstrassAction (markedShort (g₂ false) (g₃ false)) D
           ∀ (g : D ≃ₐ[K] D) y, b₀ (g • y) = g • b₀ y)
    (hb₁ : letI := weierstrassAction (markedShort (g₂ true) (g₃ true)) D
           ∀ (g : D ≃ₐ[K] D) y, b₁ (g • y) = g • b₁ y)
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (heq : place = markedPlace (algebraMap K L))
    {Aπ : Type*} [AddCommGroup Aπ] (Dchart : WindowTowerChart Aπ I)
    (g : Idx → K) (yc : ∀ i, Labels WindowLabels i → K) (imag : K)
    (hi : algebraMap K ℂ imag = Complex.I)
    (hg : ∀ i, algebraMap K ℂ (g i) = (Dchart.chart i).g₂)
    (D₀ : MarkedArchClassical M₀.E M₀.e M₀.s M₀.c (g₂ false))
    (D₁ : MarkedArchClassical M₁.E M₁.e M₁.s M₁.c (g₂ true))
    (aff : ∀ z, D₁.S z ≠ 0 → ∃ he, d₁.exp z = Point.some (D₁.X z) (D₁.Y z/2) he)
    (per₀ : ∀ j, Dchart.Λ (.inr (false,j)) = d₀.Λ)
    (per₁ : ∀ j, Dchart.Λ (.inr (true,j)) = d₁.Λ)
    (hΛ₀ : d₀.Λ = D₀.Λ) (hΛ₁ : d₁.Λ = D₁.Λ)
    (hq₀ : ∀ j, Dchart.η (.inr (false,j)) = D₀.quasi)
    (hq₁ : ∀ j, Dchart.η (.inr (true,j)) = D₁.quasi)
    (hz₀ : ∀ j, (Dchart.chart (.inr (false,j))).ζ = D₀.ζ)
    (hz₁ : ∀ j, (Dchart.chart (.inr (true,j))).ζ = D₁.ζ)
    (s₀' : (Dchart.chart (.inr (false,0))).S = D₀.S)
    (s₁' : (Dchart.chart (.inr (true,0))).S = D₁.S)
    (x₀' : (Dchart.chart (.inr (false,0))).X = D₀.X)
    (x₁' : (Dchart.chart (.inr (true,0))).X = D₁.X)
    (y₀' : (Dchart.chart (.inr (false,0))).Y = D₀.Y)
    (y₁' : (Dchart.chart (.inr (true,0))).Y = D₁.Y)
    (source :
  ∀ (F : IntermediateField K D) [FiniteDimensional K F] [Normal K F],
  letI : NumberField F := towerNumberField K F
  letI : IsScalarTower ℚ K F := by infer_instance
  letI : IsGalois K F := towerGalois K F
  letI : Fintype (F ≃ₐ[K] F) := Fintype.ofFinite _
  letI : DecidableEq ↥F := Classical.typeDecidableEq _
    let W₀ := markedShort (g₂ false) (g₃ false)
    let W₁ := markedShort (g₂ true) (g₃ true)
    ∀ (φ₀ : M₀.A.pointsOver F →+ Point (W₀.baseChange F))
      (φ₁ : M₁.A.pointsOver F →+ Point (W₁.baseChange F)),
      (∀ y, Point.map (W' := W₀) (IsScalarTower.toAlgHom K F D) (φ₀ y) = b₀ (towerPoints K F D M₀.A.variety y)) →
      (∀ y, Point.map (W' := W₁) (IsScalarTower.toAlgHom K F D) (φ₁ y) = b₁ (towerPoints K F D M₁.A.variety y)) →
    ( ∀ z x y h, φ₀ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M₀.e ⁻¹ᵁ U K 2, pivotRatios M₀.e 2 z hy = ![x,y,1]) ∧
    ( ∀ z x y h, φ₁ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M₁.e ⁻¹ᵁ U K 2, pivotRatios M₁.e 2 z hy = ![x,y,1]) ∧
    ∃ data : ∀ i, WindowChart (Dchart.chart i) (Dchart.periods i) (Dchart.Λ i) (Dchart.η i) i (doubleGridCurve W₀ W₁ i) F,
      (∀ j x, (data (.inr (false,j))).u x = bettiPointCast (bettiComplexEq W₀ F D) (d₀.exp x)) ∧
      (∀ j x, (data (.inr (true,j))).u x = bettiPointCast (bettiComplexEq W₁ F D) (d₁.exp x))) :
    ∃ Csample : ℝ, 0 ≤ Csample ∧
      Entry77PointPrice (markedShort (g₂ true) (g₃ true)) (markedShort (g₂ false) (g₃ false))
        M₀.A M₁.A d₀ d₁ b₀ b₁ p place Dchart g yc imag Csample := by
  let W₀ := markedShort (g₂ false) (g₃ false)
  let W := markedShort (g₂ true) (g₃ true)
  let groundMap := (complexPointEmbedding W D).comp (abscissaPoint W (algebraMap K D))
  have zeros : ∀ z, D₁.S z = 0 ↔ d₁.exp z = 0 := by
    intro z
    rw [D₁.hz,D₁.exactness,d₁.exactness,hΛ₁]
  have xy := pureGroundXY W d₁ aff zeros
  refine entry77OmegaPrice (I:=I) L M integral g₂ g₃ eq₂ eq₃ M₀ M₁ D₁.disc groundMap d₁.exp
    D₁.h (by rw [← hΛ₁]; exact d₁.exactness)
    (fun a => Function.invFun d₁.exp (groundMap a)) (fun a => Function.rightInverse_invFun d₁.hexp _)
    zeros (fun a z e ha => (xy a z e ha).1) (fun a z e ha => (xy a z e ha).2) D₁.ode
    p hpn family₀ family₁ d₀ d₁ b₀ b₁ hb₁ place heq Dchart g yc imag ?_
  intro F _ _
  letI : NumberField F := towerNumberField K F
  letI : IsScalarTower ℚ K F := by infer_instance
  letI : IsGalois K F := towerGalois K F
  letI : Fintype (F ≃ₐ[K] F) := Fintype.ofFinite _
  letI : DecidableEq ↥F := Classical.typeDecidableEq _
  intro Z _ _ _ N _ cop P Q hQ basis β₀ β match₀ match₁
  obtain ⟨φ₀,inj₀,cast₀,he₀⟩ := windowBettiPoint (M:=↥F) W₀ M₀.A.variety b₀ hb₀
  obtain ⟨φ₁,inj₁,cast₁,he₁⟩ := windowBettiPoint (M:=↥F) W M₁.A.variety b₁ hb₁
  obtain ⟨compat₀,compat₁,data,u₀,u₁⟩ := source F φ₀ φ₁ cast₀ cast₁
  have af (z : ℂ) (hz : D₁.S z ≠ 0) : ∃ he,
      bettiPointCast (bettiComplexEq W F D) (d₁.exp z) = Point.some (D₁.X z) (D₁.Y z/2) he := by
    obtain ⟨he,eq⟩ := aff z hz
    rw [eq]
    have he' : ((W.baseChange F).baseChange ℂ).toAffine.Nonsingular (D₁.X z) (D₁.Y z/2) := by
      rw [← bettiComplexEq W F D]
      exact he
    exact ⟨he',bettiPointCast_some _ rfl rfl he he'⟩
  obtain ⟨comm,law,inj,hx,hy⟩ := chainRootBettiCoordinates (F:=↥F) W d₁ (X:=D₁.X) (Y:=D₁.Y) af zeros
  refine ⟨φ₀,φ₁,inj₀,inj₁,cast₁,compat₀,compat₁,
    ((bettiPointCast (bettiComplexEq W F D)).symm.toAddMonoidHom.comp (complexPointEmbedding W F)),
    (fun a => Function.invFun ((bettiPointCast (bettiComplexEq W F D)).toAddMonoidHom.comp d₁.exp)
      (complexPointEmbedding W F a)),comm,law,inj,hx,hy,?_⟩
  exact entry77PureDoubleAffine M₀ M₁ P Q hQ basis (Fintype.equivFin (Col I (PairIndex I))).symm
    (g₂ false) (g₃ false) (g₂ true) (g₃ true) β₀ β Dchart.Ω₀ Dchart.Ω₁ Dchart.Λ Dchart.η Dchart.blocks
    d₀ d₁ b₀ b₁ φ₀ φ₁ inj₀ inj₁ cast₀ cast₁ he₀ he₁ match₀ match₁ Dchart.chart Dchart.periods data
    imag g yc hi hg u₀ u₁ per₀ per₁ D₀ compat₀ D₁ compat₁ hΛ₀ hΛ₁ hq₀ hq₁ hz₀ hz₁
    s₀' s₁' x₀' x₁' y₀' y₁' _
#print axioms entry77PurePrice
end Q484.Katz
