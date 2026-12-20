import Q484.SignedFull.DirectPsiWindowReal
import Q484.SignedFull.DirectPsiRawWindowVector
import Q484.SignedFull.DirectPsiOrbitWindowMasks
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
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false
theorem psiRawWindowVectorCheck [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] (n : ℕ) {B : Type} [Field B] [NumberField B] (g₂ : PsiAxis I → B) (t : I → B) {L₀ : PsiAxis I → Type} [Fintype (Unit × P L₀)]
    (axis : Sigma L₀ ≃ PairIndex I) {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ)
    (e : Fin d ≃ Col I (PairIndex I)) (eF b a : ℕ) (BF : ℝ) {r : ℕ} (hr : 1 ≤ r)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (extra : ℕ := 0) (run :
    ∃ H : ℝ, 1 ≤ H ∧ ∃ c : ℕ, Fintype.card (I ⊕ (Bool × Fin 2)) + extra ≤ c ∧ ∀ᶠ i in atTop,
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
      (j₀ : B →+* F) {E A₀ A₁ K : Type} [AddCommGroup E] [AddCommGroup A₀] [AddCommGroup A₁]
      [Field K] [Algebra K F] [DecidableEq F]
    (W₀ W₁ : WeierstrassCurve.Affine K)
    (base : E → I → A₁) (mark : ∀ i : I, upperMarks i → A₁)
    (φ₀ : A₀ → WeierstrassCurve.Affine.Point (W₀.baseChange F))
    (φ₁ : A₁ → WeierstrassCurve.Affine.Point (W₁.baseChange F))
    (vec : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → (I ⊕ (Bool × Fin 2)) → F)
    (tor : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → ∀ i, Labels (upperMarks (I:=I)) i → F)


    (P₀ Q : E) (hQ : N • Q = P₀)
    (basis : killedBy N E ≃+ TorsionCoords I N)
    (β₀ : killedBy N A₀ ≃+ ZMod N × ZMod N)
    (β₁ : killedBy N A₁ ≃+ ZMod N × ZMod N)
    (c₀ : I → F) (hc₀ : ∀ i : I, ∀ (j : upperMarks i), gridAffineX W₁ (φ₁ (mark i j)) = (c₀ j.val)⁻¹)
    (gen : (Fin d → ZMod N) → ChosenGenerator I (PairIndex I) → F)
    (hx : ∀ y, gen y (.inl ()) = ((y (e.symm .scalar)).val:F)/N)
    (h₁ : ∀ y l t, gen y (.inr (.inl (.inr (.inl l),t))) =
      manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ e (fun r z a b =>
        ![vec r z a b (.inr (true,l)),gridAffineX W₁ (φ₁ (b l)),gridAffineY W₁ (φ₁ (b l))] t) y)
    (h₀ : ∀ y l t, gen y (.inr (.inl (.inr (.inr l),t))) =
      manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ e (fun r z a b =>
        ![vec r z a b (.inr (false,l)),gridAffineX W₀ (φ₀ (a l)),gridAffineY W₀ (φ₀ (a l))] t) y)
    (count : ℕ) (C : ℝ) (hcount : count ≤ c),
    let ok := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ e (manyNodeDoubleGood base mark)
    let vals := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ e (manyNodeDoublePhysical W₀ W₁ base mark φ₀ φ₁ vec tor)
    let u := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ e (rawWindowMoving W₁ base φ₁ vec)
    let τ := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ e (rawWindowTorus W₁ mark φ₁ tor)
    let budget := C * (1 + Real.log N + ((⌈R^31⌉₊^2 : ℕ).choose 2 : ℝ))
    ∀ (U : ℝ) (priced : ChainNodeCostBounds e.symm q U q₁ count R C recv (fun y => ratio (point (ok y) (vals y))))
      (hbudget : budget + Real.log N ≤ R^a)
    (M : ℝ)
    (bits deg : ℕ) (G₀ : ℝ)
    (ρ : F →+* ℂ) (ii : F) (hii : ρ ii = Complex.I)
    (hdyadic : ∀ u j, ∃ x y : ℤ, (2:F)^bits * (p u).coeff j = (x:F)+(y:F)*ii)
    (hG₀ : 0 ≤ G₀) (hcoeff : ∀ u j, ‖ρ ((p u).coeff j)‖ ≤ Real.exp G₀)
    (hE : (deg:ℝ) ≤ (m:ℝ)*R^(b+7)) (hJ : (J:ℝ) ≤ (m:ℝ)*R^(b+7))
    (hsize : G₀+bits*Real.log 2 ≤ (m:ℝ)*R^(b+7))
    (hdeg : ∀ u, (p u).totalDegree ≤ deg)
    (hk : max U 0 ≤ M) (hiδ : Real.log (8+H+H^2) + 3*max U 0 + Real.log q ≤ M)
    (hm : M ≤ R^a),
    jetRowCosts q place J (fun s y k (_ : Unit) => if ok y then letterCoeff (p s) (rawPsiManyCoord (gen y) n (j₀ ∘ g₂) c₀ (j₀ ∘ t) (fun j => j.val.1) (fun j => j.val.2) e (u y) (τ y) axis) k else 0)
      R c (Y*R^70) (Y*R^70) (Y*R^70)) :
    ∃ H : ℝ, 1 ≤ H ∧ ∃ c : ℕ, Fintype.card (I ⊕ (Bool × Fin 2)) + extra ≤ c ∧ ∀ᶠ i in atTop,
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
      (imag : K) (τ₀ : F →ₐ[ℚ] ℂ)
      (count : ℕ) (C : ℝ) (hcount : count ≤ c) (hC : 0 ≤ C),
    let c₀ := fun i => (gridAffineX W₁ (φ₁ (restrictPoints M₁.A.variety (fieldPointArrow K F) (marks i))))⁻¹
    let vec := ManyNodeVectorModel.vector M₀ M₁ β₀ β₁ pv
    let gen := fun y : Fin d → ZMod N => chosenManyGeneratorPoint e
      (rawWindowBasis M₀ M₁ β₀ β₁) (rawWindowCoord M₀ M₁ β₀ β₁ W₀ W₁ φ₀ φ₁)
      root (Multiplicative.ofAdd y)
    let ok := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ e (manyNodeDoubleGood base mark)
    let u := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ e (rawWindowMoving W₁ base φ₁ vec)
    let τ := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ e (rawWindowTorus W₁ mark φ₁ tor)
    let budget := C * (1 + Real.log N + ((⌈R^31⌉₊^2 : ℕ).choose 2 : ℝ))
    ∀ (geo : ChainNodeWindowReal e.symm charts Ω₀ Ω₁ βbase γ₀ periods g Y₀ imag P₀ Q hQ basis β₀ β₁
        W₀ W₁ τ₀ q₁ count R C recv q base mark φ₀ φ₁ vec tor)
      (hbudget : budget + Real.log N ≤ R^a) (M : ℝ)
    (bits deg : ℕ) (G₀ : ℝ)
    (ρ : F →+* ℂ) (ii : F) (hii : ρ ii = Complex.I)
    (hdyadic : ∀ u j, ∃ x y : ℤ, (2:F)^bits * (p u).coeff j = (x:F)+(y:F)*ii)
    (hG₀ : 0 ≤ G₀) (hcoeff : ∀ u j, ‖ρ ((p u).coeff j)‖ ≤ Real.exp G₀)
    (hE : (deg:ℝ) ≤ (m:ℝ)*R^(b+7)) (hJ : (J:ℝ) ≤ (m:ℝ)*R^(b+7))
    (hsize : G₀+bits*Real.log 2 ≤ (m:ℝ)*R^(b+7))
    (hdeg : ∀ u, (p u).totalDegree ≤ deg)
    (hk : C ≤ M) (hiδ : Real.log (8+H+H^2) + 3*C + Real.log q ≤ M)
    (hm : M ≤ R^a),
    jetRowCosts q place J (fun s y k (_ : Unit) => if ok y then letterCoeff (p s) (rawPsiManyCoord (gen y) n (j₀ ∘ g₂) c₀ (j₀ ∘ t) (fun j => j.val.1) (fun j => j.val.2) e (u y) (τ y) axis) k else 0)
      R c (Y*R^70) (Y*R^70) (Y*R^70) := by

  refine Exists.imp (fun H => And.imp_right (Exists.imp (fun c => And.imp_right ?_)))
    run
  intro hev
  filter_upwards [hev] with i hi
  intro m N R Y q₁ _ F _ _ _ _ hfield S _ recv J p j₀ E K _ _ _ _ _ M₀ M₁ _ _ _
    W₀ W₁ base marks mark markEq φ₀ φ₁ pv tor P₀ Q hQ basis β₀ β₁ root charts Ω₀ Ω₁ βbase γ₀
    periods g Y₀ imag τ₀ count C hcount hC c₀ vec gen ok u τ budget geo hbudget M
    bits deg G₀ ρ ii hii hdyadic hG₀ hcoeff hE hJ hsize hdeg hk hiδ hm
  obtain ⟨_,U,priced⟩ := geo
  have hu : max U 0 ≤ C := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,h,_⟩ := priced
    exact max_le h hC
  obtain ⟨hx,h₁,h₀⟩ := rawWindowVectorMatch M₀ M₁ β₀ β₁ W₀ W₁ φ₀ φ₁ P₀ Q hQ basis e pv root
  have hc₀ (i : I) (j : upperMarks i) : gridAffineX W₁ (φ₁ (mark i j)) = (c₀ j.val)⁻¹ := by
    rw [markEq]
    exact (inv_inv _).symm
  exact hi (F:=F) hfield J p j₀ W₀ W₁ base mark φ₀ φ₁ vec tor P₀ Q hQ basis β₀ β₁ c₀ hc₀
    gen hx h₁ h₀ count C hcount U priced hbudget M bits deg G₀ ρ ii hii hdyadic hG₀ hcoeff
    hE hJ hsize hdeg (hu.trans hk) (by linarith only [hu,hiδ]) hm
#print axioms psiRawWindowVectorCheck
end Q484.Signed.Direct

