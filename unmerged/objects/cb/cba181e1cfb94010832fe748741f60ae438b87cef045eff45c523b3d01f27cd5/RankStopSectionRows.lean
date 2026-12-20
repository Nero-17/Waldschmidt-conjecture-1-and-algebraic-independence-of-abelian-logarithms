import Q484.HeightFull.RankStopTowerUniform
import Q484.HeightFull.RankStopSectionGen
import Q484.HeightFull.RankStopSectionLetter
import Q484.HeightFull.RankStopSectionEndpoint
import Q484.SignedFull.DirectPsiRankStopWindow
import Q484.Scales.IdentityScale
namespace Q484.Height
open Q484.Signed.Direct
open Q484.HeightGrid Q484.Local Q484.Smooth Q484.AddChange Q484.Mixed NumberField IsDedekindDomain Q484.Division
open scoped NumberField Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
open Q484.Crystal Q484.Height Finset Q484.Readout Q484.Scales Filter
variable {I : Type} [LinearOrder I] [Fintype I] {d : ℕ}
    {Base : Type} [Field Base] [NumberField Base]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})]

open Q484.Height.MarkedProjection Q484.CrystalFull
open Q484.Height.ComplexFactor Q484.JointCrystal Q484.Upper Q484.Height.SigmaPeriods
open WeierstrassCurve.Affine
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true
open Q484.Geometry CategoryTheory AlgebraicGeometry Q484.MovingCompare
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
set_option maxRecDepth 14000
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency true
open Q484.Projection.ProjectiveChart Q484.HeightFull Q484.Main Q484.FourierCut

open Q484.PositiveSection Q484.QuantTheta Q484.CompareFull Q484.Arch
local instance sectionRowsLabFinite {I : Type} [LinearOrder I] [Fintype I] :
    ∀ i, Fintype (Labels (upperMarks (I := I)) i) := modeLabelsFintype
private theorem sectionFiniteFreq (d m : ℕ) : Finite (BoundedFrequency d m) := by
  let f : BoundedFrequency d m → Fin d → Fin (2*m+1) :=
    fun x i => ⟨(x.val i + (m:ℤ)).toNat, by have := x.property i; omega⟩
  apply Finite.of_injective f
  intro x y he
  apply Subtype.ext
  funext i
  have hx := x.property i
  have hy := y.property i
  have he' : (x.val i + (m:ℤ)).toNat = (y.val i + (m:ℤ)).toNat :=
    congrArg Fin.val (congrFun he i)
  omega

theorem rankStopSectionRows (n : ℕ) {K : Type} [Field K] [NumberField K] (g₂ : K) (t : I → K)
    (e : Fin d ≃ Col I (PairIndex I)) [Fintype (Col I (PairIndex I))] (eF b a : ℕ) (BF : ℝ) {r : ℕ} (hr : 1 ≤ r)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (extra : ℕ) (ha : 125 ≤ a) (hb : 34 ≤ b) :
    ∃ c : ℕ, extra ≤ c ∧ ∀ {seq Δ : ℕ → ℕ} (_ : PaperScale seq Δ) (C : ℝ), 0 ≤ C → ∀ᶠ i in atTop,
    let m := seq i
    let N := m^(2*r)
    let R := smoothR m
    let Y := (m:ℝ)*R^(b+(a+1+1)+200)
    let q₁ := ⌊(N:ℝ)^ε⌋₊
    ∀ [NeZero N] {F : Type} [Field F] [NumberField F] [Algebra Base F] [IsScalarTower ℚ Base F]
      (_hfield : (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ BF*(m:ℝ)^eF)
    ,
    let recv := receivingPlaces F place
    ∀ {E : Type} [AddCommGroup E] [Algebra K F] [DecidableEq F]
      [Algebra K ℂ] [Algebra F ℂ] (M : ManyNodeVectorModel K)
      [DistribMulAction (F ≃ₐ[K] F) E] 
      [DistribMulAction (F ≃ₐ[K] F) (M.A.pointsOver F)]
      (W : WeierstrassCurve.Affine K)
      (base : E →+ (I → M.A.pointsOver F)) (marks : I → M.A.points)
      (mark : ∀ i : I, upperMarks i → M.A.pointsOver F)
      (markEq : ∀ i j, mark i j = restrictPoints M.A.variety (fieldPointArrow K F) (marks j.val))
      (φ : M.A.pointsOver F →+ Point (W.baseChange F)) (inj : Function.Injective φ)
      (compat : ∀ z x y h, φ z = .some x y h →
        ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M.e ⁻¹ᵁ U K 2, pivotRatios M.e 2 z hy = ![x,y,1])
      (a' b' : K) (image : Set.range M.e = ↑(vectorCubicSet a' b'))
      (pv : E →+ (I → M.E.ambientPoints F))
      (tor : ZMod N → E → (Fin 2 → M.A.pointsOver F) → (Fin 2 → M.A.pointsOver F) →
        ∀ i, Labels (upperMarks (I:=I)) i → F)
      (P₀ Q : E) (hQ : N • Q = P₀) (basis : killedBy N E ≃+ TorsionCoords I N)
      (β₁ : killedBy N (M.A.pointsOver F) ≃+ ZMod N × ZMod N)
      (row : ∀ z, (basis z).1 = coordinateKilledBy N I β₁ (torsionProjection N base z))
      (root : ZMod N → F)
      (charts : I ⊕ (Bool × Fin 2) → EllipticChart (Labels (upperMarks (I := I))))
      (Ω₀ Ω₁ : Matrix (Fin 2) (Fin 2) ℂ) (βbase : I → Fin 2 → ℂ) (γ₀ : PairIndex I → ℂ)
      (periods : I ⊕ (Bool × Fin 2) → FW.Periods)
      (g : I ⊕ (Bool × Fin 2) → K) (Y₀ : ∀ i, Labels (upperMarks (I:=I)) i → K)
      (imag : K) (τ₀ : F →ₐ[ℚ] ℂ),
    let c₀ := fun i => (gridAffineX W (φ (restrictPoints M.A.variety (fieldPointArrow K F) (marks i))))⁻¹
    let vec := ManyNodeVectorModel.vector M M β₁ β₁ pv
    let gen := fun y : Fin d → ZMod N => chosenGeneratorPoint e (chosenTowerLabel M.E M.e β₁)
      (chosenTowerCoord M.E M.e M.s M.c M.k) root (Multiplicative.ofAdd y)
    let ok := manyNodeDoubleRows P₀ Q hQ basis β₁ β₁ e (manyNodeDoubleGood base mark)
    let u := manyNodeDoubleRows P₀ Q hQ basis β₁ β₁ e (rawWindowMoving W base φ vec)
    let τ := manyNodeDoubleRows P₀ Q hQ basis β₁ β₁ e (rawWindowTorus W mark φ tor)
    ∀ (geo : ChainNodeWindowReal e.symm charts Ω₀ Ω₁ βbase γ₀ periods g Y₀ imag P₀ Q hQ basis β₁ β₁
        W W τ₀ q₁ extra R C recv q base mark φ φ vec tor)
    (hii : τ₀ (algebraMap K F imag) = Complex.I),
    (∀ y, gen y (.inl ()) = ((y (e.symm .scalar)).val:F)/(N:ℕ)) ∧
    (∀ y l t, gen y (.inr (.inl (.inr (.inl l),t))) =
      manyNodeDoubleRows P₀ Q hQ basis β₁ β₁ e (fun r z a b =>
        ![vec r z a b (.inr (true,l)),gridAffineX W (φ (b l)),gridAffineY W (φ (b l))] t) y) ∧
    (∀ y l t, gen y (.inr (.inl (.inr (.inr l),t))) =
      manyNodeDoubleRows P₀ Q hQ basis β₁ β₁ e (fun r z a b =>
        ![vec r z a b (.inr (false,l)),gridAffineX W (φ (a l)),gridAffineY W (φ (a l))] t) y) ∧
    ∀ (p : BoundedFrequency d m → MvPolynomial (Unit × P (Labels (upperMarks (I:=I)))) K)
    (deg bits : ℕ) (G₀ : ℝ), 0 ≤ G₀ → (∀ u, (p u).totalDegree ≤ deg) →
    (∀ u j, ∃ x y : ℤ, (2:K)^bits * (p u).coeff j = (x:K)+(y:K)*imag) →
    (∀ (ψ : K →+* ℂ) u j, ‖ψ ((p u).coeff j)‖ ≤ Real.exp G₀) →
    (deg:ℝ) ≤ (m:ℝ)*R^(b+7) → G₀+bits*Real.log 2 ≤ (m:ℝ)*R^(b+7) →
    let letter := fun s => MvPolynomial.rename (psiPReindex (Labels (upperMarks (I:=I)))) (MvPolynomial.map (algebraMap K F) (p s))
    ∃ bad : Finset (Multiplicative (Fin d → ZMod N)),
    bad.card * (2 * ⌊R⌋₊^40) ≤ Fintype.card (Multiplicative (Fin d → ZMod N)) ∧
    (∀ y ∉ bad, ok y.toAdd) ∧
    (∀ y, ok y → ∀ i, base (orbitMarkedPoint Q basis (y ∘ e.symm)) i ≠ 0) ∧
    jetRowCosts q place (jetOrder m) (fun s y k (_ : Unit) => if ok y then letterCoeff (letter s) (rawPsiCoord (gen y) n (algebraMap K F g₂) c₀ (algebraMap K F ∘ t) (fun j => j.val.1) (fun j => j.val.2) e (u y) (τ y) (windowPsiLabels I)) k else 0)
      R c (Y*R^70) (Y*R^70) (Y*R^70) := by
  letI : Fintype (Unit × P (Labels (upperMarks (I:=I)) ∘ (psiAxisEquiv I).symm)) :=
    Fintype.ofEquiv _ (psiPReindex (Labels (upperMarks (I:=I))))
  refine (psiRawTowerUniform q place n g₂ t (windowPsiLabels I) e eF b a BF hr hε hε' extra ha).imp fun c hc => ⟨hc.1,?_⟩
  intro seq Δ scale C hC
  have hα : 0 < exponent 1 1 := by unfold exponent; positivity
  filter_upwards [hc.2 scale C hC,psiRankStopWindow scale hα le_rfl b a hb] with i hi win
  intro m N R Y q₁ _ F _ _ _ _ hfield recv E _ _ _ _ _ M _ _
    W base marks mark markEq φ inj compat a' b' image pv tor P₀ Q hQ basis β₁ row root charts Ω₀ Ω₁ βbase γ₀
    periods g Y₀ imag τ₀ c₀ vec gen ok u τ geo hii
  obtain ⟨hx,hl,hr'⟩ := rankStopSectionGen e M W φ inj compat a' b' image pv P₀ Q hQ basis β₁ root
  refine ⟨hx,hl,hr',?_⟩
  intro p deg bits G₀ hG₀ hdeg hdyadic hcoeff hE hsize letter
  obtain ⟨hi',hd,hy,ha'⟩ := rankStopSectionLetter (Labels (upperMarks (I:=I))) τ₀.toRingHom imag hii p hdeg hdyadic hcoeff
  letI : Finite (BoundedFrequency d m) := sectionFiniteFreq d m
  letI : Fintype (BoundedFrequency d m) := Fintype.ofFinite _
  exact hi (F:=F) hfield (jetOrder m) letter (algebraMap K F) M W base marks mark markEq φ inj compat a' b' image pv tor P₀ Q hQ basis β₁ row root charts Ω₀ Ω₁ βbase γ₀ periods g Y₀ imag τ₀ geo
    bits deg G₀ τ₀.toRingHom (algebraMap K F imag) hi' hy hG₀ (ha' _) hE win.2.2.2.1 hsize hd
#print axioms rankStopSectionRows
end Q484.Height
