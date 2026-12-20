import Q484.SignedFull.DirectPsiWindowReady
import Q484.SignedFull.DirectPsiWindowSingle
import Q484.SignedFull.DirectPsiTowerCoordMatch
import Q484.HeightFull.ChosenTowerDoubleHalf
import Q484.SignedFull.DirectPsiWindowVectorBoth
import Q484.SignedFull.DirectPsiWindowSampleCost
import Q484.SignedFull.DirectPsiOrbitRecvScale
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
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency true
open Q484.Projection.ProjectiveChart Q484.HeightFull Q484.Main Q484.FourierCut
theorem psiRawTowerHalf (n : ℕ) {B : Type} [Field B] [NumberField B] (g₂ : B) (t : I → B) {L₀ : PsiAxis I → Type} [Fintype (Unit × P L₀)]
    (axis : Sigma L₀ ≃ PairIndex I) {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ)
    (e : Fin d ≃ Col I (PairIndex I)) [Fintype (Col I (PairIndex I))] (eF b a : ℕ) (BF : ℝ) {r : ℕ} (hr : 1 ≤ r)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (extra : ℕ) (ha : 125 ≤ a) :
    ∃ c : ℕ, extra ≤ c ∧ ∀ C : ℝ, 0 ≤ C → ∀ᶠ i in atTop,
    let m := seq i
    let N := m^(2*r)
    let R := smoothR m
    let Y := (m:ℝ)*R^(b+(a+1+1)+200)
    let q₁ := ⌊(N:ℝ)^ε⌋₊
    ∀ [NeZero N] {F : Type} [Field F] [NumberField F] [Algebra Base F] [IsScalarTower ℚ Base F]
      (_hfield : (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ BF*(m:ℝ)^eF)
      {S : Type} [Fintype S],
    let recv := receivingPlaces F place
    ∀ (J : ℕ) (p : S → MvPolynomial (Unit × P L₀) F)
      (j₀ : B →+* F) {E K : Type} [AddCommGroup E] [Field K] [NumberField K] [Algebra K F] [DecidableEq F]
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
    (bits deg : ℕ) (G₀ : ℝ)
    (ρ : F →+* ℂ) (ii : F) (hii : ρ ii = Complex.I)
    (hdyadic : ∀ u j, ∃ x y : ℤ, (2:F)^bits * (p u).coeff j = (x:F)+(y:F)*ii)
    (hG₀ : 0 ≤ G₀) (hcoeff : ∀ u j, ‖ρ ((p u).coeff j)‖ ≤ Real.exp G₀)
    (hE : (deg:ℝ) ≤ (m:ℝ)*R^(b+7)) (hJ : (J:ℝ) ≤ (m:ℝ)*R^(b+7))
    (hsize : G₀+bits*Real.log 2 ≤ (m:ℝ)*R^(b+7))
    (hdeg : ∀ u, (p u).totalDegree ≤ deg),
    ∃ bad : Finset (Multiplicative (Fin d → ZMod N)),
    bad.card * (2 * ⌊R⌋₊^40) ≤ Fintype.card (Multiplicative (Fin d → ZMod N)) ∧
    (∀ y ∉ bad, ok y.toAdd) ∧
    (∀ y, ok y → ∀ i, base (orbitMarkedPoint Q basis (y ∘ e.symm)) i ≠ 0) ∧
    jetRowCosts q place J (fun s y k (_ : Unit) => if ok y then letterCoeff (p s) (rawPsiCoord (gen y) n (j₀ g₂) c₀ (j₀ ∘ t) (fun j => j.val.1) (fun j => j.val.2) e (u y) (τ y) axis) k else 0)
      R c (Y*R^70) (Y*R^70) (Y*R^70) := by

  refine (psiRawWindowReady q place n (fun _ => g₂) t axis scale e eF b a BF hr hε hε' extra ha).imp fun c hc => ⟨hc.1,?_⟩
  intro C hC
  filter_upwards [hc.2 C hC,scale.m_top.eventually (chosenTowerDoubleHalf (K:=upperMarks (I:=I)) e)] with i hi hbad
  intro m N R Y q₁ _ F _ _ _ _ hfield S _ recv J p j₀ E K _ _ _ _ _ _ _ M _ _
    W base marks mark markEq φ inj compat a' b' image pv tor P₀ Q hQ basis β₁ row root charts Ω₀ Ω₁ βbase γ₀
    periods g Y₀ imag τ₀ c₀ vec gen ok u τ geo
    bits deg G₀ ρ ii hii hdyadic hG₀ hcoeff hE hJ hsize hdeg
  obtain ⟨bad,hb,hgood,hnz⟩ := hbad (2*r) (by omega) P₀ Q hQ basis β₁ base mark row
  refine ⟨bad,hb,hgood,hnz,?_⟩
  have hraw := hi (F:=F) hfield J p j₀ M M W W base marks mark markEq φ φ pv tor P₀ Q hQ
    basis β₁ β₁ root charts Ω₀ Ω₁ βbase γ₀ periods g Y₀ imag τ₀ geo
    bits deg G₀ ρ ii hii hdyadic hG₀ hcoeff hE hJ hsize hdeg
  refine Eq.mp (congrArg (fun f => jetRowCosts q place J f R c (Y*R^70) (Y*R^70) (Y*R^70)) ?_) hraw
  funext s y k _
  have he := psiTowerPointMatch M β₁ W φ inj compat a' b' image e root (Multiplicative.ofAdd y)
  refine congrArg (fun f => if ok y then letterCoeff (p s) f k else 0) ?_
  exact (rawPsiSingleCoord _ n (j₀ g₂) c₀ (j₀ ∘ t) (fun j => j.val.1) (fun j => j.val.2) e (u y) (τ y) axis).trans
    (congrArg (fun x => rawPsiCoord x n (j₀ g₂) c₀ (j₀ ∘ t) (fun j => j.val.1) (fun j => j.val.2) e (u y) (τ y) axis) he.symm)
#print axioms psiRawTowerHalf

theorem psiRawTowerUniform (n : ℕ) {B : Type} [Field B] [NumberField B] (g₂ : B) (t : I → B) {L₀ : PsiAxis I → Type} [Fintype (Unit × P L₀)]
    (axis : Sigma L₀ ≃ PairIndex I)
    (e : Fin d ≃ Col I (PairIndex I)) [Fintype (Col I (PairIndex I))] (eF b a : ℕ) (BF : ℝ) {r : ℕ} (hr : 1 ≤ r)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (extra : ℕ) (ha : 125 ≤ a) :
    ∃ c : ℕ, extra ≤ c ∧ ∀ {seq Δ : ℕ → ℕ} (_ : PaperScale seq Δ) (C : ℝ), 0 ≤ C → ∀ᶠ i in atTop,
    let m := seq i
    let N := m^(2*r)
    let R := smoothR m
    let Y := (m:ℝ)*R^(b+(a+1+1)+200)
    let q₁ := ⌊(N:ℝ)^ε⌋₊
    ∀ [NeZero N] {F : Type} [Field F] [NumberField F] [Algebra Base F] [IsScalarTower ℚ Base F]
      (_hfield : (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ BF*(m:ℝ)^eF)
      {S : Type} [Fintype S],
    let recv := receivingPlaces F place
    ∀ (J : ℕ) (p : S → MvPolynomial (Unit × P L₀) F)
      (j₀ : B →+* F) {E K : Type} [AddCommGroup E] [Field K] [NumberField K] [Algebra K F] [DecidableEq F]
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
    (bits deg : ℕ) (G₀ : ℝ)
    (ρ : F →+* ℂ) (ii : F) (hii : ρ ii = Complex.I)
    (hdyadic : ∀ u j, ∃ x y : ℤ, (2:F)^bits * (p u).coeff j = (x:F)+(y:F)*ii)
    (hG₀ : 0 ≤ G₀) (hcoeff : ∀ u j, ‖ρ ((p u).coeff j)‖ ≤ Real.exp G₀)
    (hE : (deg:ℝ) ≤ (m:ℝ)*R^(b+7)) (hJ : (J:ℝ) ≤ (m:ℝ)*R^(b+7))
    (hsize : G₀+bits*Real.log 2 ≤ (m:ℝ)*R^(b+7))
    (hdeg : ∀ u, (p u).totalDegree ≤ deg),
    ∃ bad : Finset (Multiplicative (Fin d → ZMod N)),
    bad.card * (2 * ⌊R⌋₊^40) ≤ Fintype.card (Multiplicative (Fin d → ZMod N)) ∧
    (∀ y ∉ bad, ok y.toAdd) ∧
    (∀ y, ok y → ∀ i, base (orbitMarkedPoint Q basis (y ∘ e.symm)) i ≠ 0) ∧
    jetRowCosts q place J (fun s y k (_ : Unit) => if ok y then letterCoeff (p s) (rawPsiCoord (gen y) n (j₀ g₂) c₀ (j₀ ∘ t) (fun j => j.val.1) (fun j => j.val.2) e (u y) (τ y) axis) k else 0)
      R c (Y*R^70) (Y*R^70) (Y*R^70) := by
  obtain ⟨D, hd⟩ := PaperScale.identity_scale
  refine (psiRawTowerHalf q place n g₂ t axis hd e eF b a BF hr hε hε' extra ha).imp fun c hc => ⟨hc.1,?_⟩
  intro seq Δ scale C hC
  exact scale.m_top.eventually (hc.2 C hC)

#print axioms psiRawTowerUniform
end Q484.Height
