import Q484.SignedFull.DirectPsiWindowReady
import Q484.SignedFull.DirectPsiMaskedStreamWindow
import Q484.SignedFull.DirectPsiWindowVectorBoth
import Q484.SignedFull.DirectPsiWindowSampleCost
import Q484.SignedFull.DirectPsiOrbitRecvScale
namespace Q484.Signed.Direct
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
open Q484.TraceNext
theorem psiRawWindowPriced (n : ℕ) {B : Type} [Field B] [NumberField B] (g₂ : PsiAxis I → B) (t : I → B) {L₀ : PsiAxis I → Type} [Fintype (Unit × P L₀)]
    (axis : Sigma L₀ ≃ PairIndex I) {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ)
    (e : Fin d ≃ Col I (PairIndex I)) [Fintype (Col I (PairIndex I))] (eF b a : ℕ) (BF : ℝ) {r : ℕ} (hr : 1 ≤ r)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (extra : ℕ) (ha : 125 ≤ a) (k₀ : ℕ) {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ exponent d k₀) (hb : k₀+59 ≤ b) :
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
      (M₀ M₁ : ManyNodeVectorModel K)
      [DistribMulAction (F ≃ₐ[K] F) E] [DistribMulAction (F ≃ₐ[K] F) (M₀.A.pointsOver F)]
      [DistribMulAction (F ≃ₐ[K] F) (M₁.A.pointsOver F)]
      (W₀ W₁ : WeierstrassCurve.Affine K)
      (base : E → I → M₁.A.pointsOver F) (marks : I → M₁.A.points)
      (mark : ∀ i : I, upperMarks i → M₁.A.pointsOver F)
      (markEq : ∀ i j, mark i j = restrictPoints M₁.A.variety (fieldPointArrow K F) (marks j.val))
      (φ₀ : M₀.A.pointsOver F → WeierstrassCurve.Affine.Point (W₀.baseChange F))
      (φ₁ : M₁.A.pointsOver F → WeierstrassCurve.Affine.Point (W₁.baseChange F))
      (pv : E →+ (I → M₁.E.ambientPoints F))
      (tor : ZMod N → E → (Fin 2 → M₀.A.pointsOver F) → (Fin 2 → M₁.A.pointsOver F) →
        ∀ i, Labels (upperMarks (I:=I)) i → F)
      (P₀ Q : E) (hQ : N • Q = P₀) (basis : killedBy N E ≃+ TorsionCoords I N)
      (β₀ : killedBy N (M₀.A.pointsOver F) ≃+ ZMod N × ZMod N)
      (β₁ : killedBy N (M₁.A.pointsOver F) ≃+ ZMod N × ZMod N)
      (root : ZMod N → F)
      (charts : I ⊕ (Bool × Fin 2) → EllipticChart (Labels (upperMarks (I := I))))
      (Ω₀ Ω₁ : Matrix (Fin 2) (Fin 2) ℂ) (βbase : I → Fin 2 → ℂ) (γ₀ : PairIndex I → ℂ)
      (periods : I ⊕ (Bool × Fin 2) → FW.Periods)
      (g : I ⊕ (Bool × Fin 2) → K) (Y₀ : ∀ i, Labels (upperMarks (I:=I)) i → K)
      (imag : K) (τ₀ : F →ₐ[ℚ] ℂ),
    let c₀ := fun i => (gridAffineX W₁ (φ₁ (restrictPoints M₁.A.variety (fieldPointArrow K F) (marks i))))⁻¹
    let vec := ManyNodeVectorModel.vector M₀ M₁ β₀ β₁ pv
    let gen := fun y : Fin d → ZMod N => chosenManyGeneratorPoint e
      (rawWindowBasis M₀ M₁ β₀ β₁) (rawWindowCoord M₀ M₁ β₀ β₁ W₀ W₁ φ₀ φ₁)
      root (Multiplicative.ofAdd y)
    let ok := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ e (manyNodeDoubleGood base mark)
    let u := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ e (rawWindowMoving W₁ base φ₁ vec)
    let τ := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ e (rawWindowTorus W₁ mark φ₁ tor)
    ∀ (geo : ChainNodeWindowReal e.symm charts Ω₀ Ω₁ βbase γ₀ periods g Y₀ imag P₀ Q hQ basis β₀ β₁
        W₀ W₁ τ₀ q₁ extra R C recv q base mark φ₀ φ₁ vec tor)
    (bits deg : ℕ) (G₀ : ℝ)
    (ρ : F →+* ℂ) (ii : F) (hii : ρ ii = Complex.I)
    (hdyadic : ∀ u j, ∃ x y : ℤ, (2:F)^bits * (p u).coeff j = (x:F)+(y:F)*ii)
    (hG₀ : 0 ≤ G₀) (hcoeff : ∀ u j, ‖ρ ((p u).coeff j)‖ ≤ Real.exp G₀)
    (hE : (deg:ℝ) ≤ (m:ℝ)*R^(b+7)) (hJ : J ≤ m*⌈R⌉₊^(k₀+65))
    (hsize : G₀+bits*Real.log 2 ≤ (m:ℝ)*R^(b+7))
    (hdeg : ∀ u, (p u).totalDegree ≤ deg),
    let pack := precision α m (Δ i)
    let price := pack*R^(b+14)*R^(b+11)*R^70
    let lim := ((m:ℝ)*(Δ i:ℝ)^(2*exponent d k₀))*R^(((2*b+(a+1+1)+200+130:ℕ):ℝ)-1)
    (m:ℝ)*R^(b+(a+1+1)+271) ≤ pack ∧ Y*R^70+2*price ≤ lim ∧
    jetRowCosts q place J (fun s y k (_ : Unit) => if ok y then letterCoeff (p s) (rawPsiManyCoord (gen y) n (j₀ ∘ g₂) c₀ (j₀ ∘ t) (fun j => j.val.1) (fun j => j.val.2) e (u y) (τ y) axis) k else 0)
      R c (Y*R^70) (Y*R^70) (Y*R^70) := by

  refine (psiRawWindowReady q place n g₂ t axis scale e eF b a BF hr hε hε' extra ha).imp fun c hc => ⟨hc.1,?_⟩
  intro C hC
  filter_upwards [hc.2 C hC,psiMaskedStreamWindow scale hα hα₁ b (a+1+1) hb] with i hi win
  intro m N R Y q₁ _ F _ _ _ _ hfield S _ recv J p j₀ E K _ _ _ _ _ M₀ M₁ _ _ _
    W₀ W₁ base marks mark markEq φ₀ φ₁ pv tor P₀ Q hQ basis β₀ β₁ root charts Ω₀ Ω₁ βbase γ₀
    periods g Y₀ imag τ₀ c₀ vec gen ok u τ geo
    bits deg G₀ ρ ii hii hdyadic hG₀ hcoeff hE hJ hsize hdeg
  intro pack price lim
  obtain ⟨_,_,_,hmp,_,_,_,_,_,hj,hl,_⟩ := win
  refine ⟨hmp,hl,?_⟩
  exact hi (F:=F) hfield J p j₀ M₀ M₁ W₀ W₁ base marks mark markEq φ₀ φ₁ pv tor P₀ Q hQ
    basis β₀ β₁ root charts Ω₀ Ω₁ βbase γ₀ periods g Y₀ imag τ₀ geo
    bits deg G₀ ρ ii hii hdyadic hG₀ hcoeff hE (hj J hJ) hsize hdeg
#print axioms psiRawWindowPriced
end Q484.Signed.Direct
