import Q484.HeightFull.RankStopSectionDoubleGrid
namespace Q484.Signed.Direct
open Q484.Height Q484.HeightGrid Q484.Height.MarkedProjection Q484.Height.ComplexFactor Q484.Crystal MvPolynomial
open Q484.Mixed Q484.Readout Q484.Local Q484.PositiveSection Q484.HeightFull Q484.JointCrystal Q484.Upper Q484.Height.SigmaPeriods
open Q484.QuantTheta Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.FourierCut Q484.ChartPhysical Q484.Scales Filter
open scoped Classical Matrix
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency true
variable {I K : Type} [LinearOrder I] [Fintype I] [Field K] [NumberField K] {d : ℕ}
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
local notation "L₀" => Labels (upperMarks (I:=I))
local notation "J" => PairIndex I
local notation "Idx" => (I ⊕ (Bool × Fin 2))
local instance sectionDoubleFastLabFinite {I : Type} [LinearOrder I] [Fintype I] :
    ∀ i, Fintype (Labels (upperMarks (I := I)) i) := modeLabelsFintype
theorem rankStopSectionDoubleFast {N : ℕ} [NeZero N] (ix : Fin d ≃ Col I J)
    (E₀ : EllipticChart L₀) (Ω : Matrix (Fin 2) (Fin 2) ℂ)
    (bb : I → Fin 2 → ℂ) (γ₀ : J → ℂ)
    {F E B : Type} [Field F] [NumberField F] [DecidableEq F] [Algebra K F]
    [AddCommGroup E] [AddCommGroup B]
    [DistribMulAction (F ≃ₐ[K] F) E] [DistribMulAction (F ≃ₐ[K] F) B]
    (W₀ : WeierstrassCurve.Affine K) (base : E → I → B) (mark : ∀ i : I, upperMarks i → B)
    (φ : B → WeierstrassCurve.Affine.Point (W₀.baseChange F))
    (vec : ZMod N → E → (Fin 2 → B) → (Fin 2 → B) → Idx → F)
    (tor : ZMod N → E → (Fin 2 → B) → (Fin 2 → B) → ∀ i, L₀ i → F)
    (P₀ Q : E) (hQ : N • Q = P₀)
    (basis : killedBy N E ≃+ TorsionCoords I N)
    (β₀ : killedBy N B ≃+ ZMod N × ZMod N)
    (periods : Idx → FW.Periods) (imag : K) (g₂ : Idx → K) (Y : ∀ i, L₀ i → K)
    (τ : F →ₐ[ℚ] ℂ)
    (chain : ChainDoubleInput P₀ Q hQ basis β₀ β₀ ix Ω Ω bb γ₀ (fun _ => E₀)
      periods imag g₂ Y W₀ W₀ base mark φ φ vec tor τ) :
    let e := (modeColumns I).trans ix.symm
    let lift := pureExtend bb
    let γ := centerExtend γ₀
    let s := columnFlip ∘ ix
    let values := fun y : Multiplicative (Fin d → ZMod N) => manyNodeDoubleRows P₀ Q hQ basis β₀ β₀ ix
      (manyNodeDoublePhysical W₀ W₀ base mark φ φ vec tor) y.toAdd
    let ok := fun y : Multiplicative (Fin d → ZMod N) => manyNodeDoubleRows P₀ Q hQ basis β₀ β₀ ix
      (manyNodeDoubleGood base mark) y.toAdd
    let Z := periodForms e (analyticMatrix e Ω lift γ) s
    ∀ x, ok x → GridValues τ.toRingHom (values x) Z E₀ (hpComplexCenter x) := by
  exact rankStopSectionDoubleGrid ix E₀ Ω bb γ₀ W₀ base mark φ vec tor P₀ Q hQ basis β₀ periods imag g₂ Y τ chain
#print axioms rankStopSectionDoubleFast
theorem rankStopSectionDoubleFastFW {N : ℕ} [NeZero N] (ix : Fin d ≃ Col I J)
    (E₀ : EllipticChart L₀) (Ω : Matrix (Fin 2) (Fin 2) ℂ)
    (bb : I → Fin 2 → ℂ) (γ₀ : J → ℂ)
    {F E B : Type} [Field F] [NumberField F] [DecidableEq F] [Algebra K F]
    [AddCommGroup E] [AddCommGroup B]
    [DistribMulAction (F ≃ₐ[K] F) E] [DistribMulAction (F ≃ₐ[K] F) B]
    (W₀ : WeierstrassCurve.Affine K) (base : E → I → B) (mark : ∀ i : I, upperMarks i → B)
    (φ : B → WeierstrassCurve.Affine.Point (W₀.baseChange F))
    (vec : ZMod N → E → (Fin 2 → B) → (Fin 2 → B) → Idx → F)
    (tor : ZMod N → E → (Fin 2 → B) → (Fin 2 → B) → ∀ i, L₀ i → F)
    (P₀ Q : E) (hQ : N • Q = P₀)
    (basis : killedBy N E ≃+ TorsionCoords I N)
    (β₀ : killedBy N B ≃+ ZMod N × ZMod N)
    (periods : Idx → FW.Periods) (imag : K) (g₂ : Idx → K) (Y : ∀ i, L₀ i → K)
    (τ : F →ₐ[ℚ] ℂ)
    (chain : ChainDoubleInput P₀ Q hQ basis β₀ β₀ ix Ω Ω bb γ₀ (fun _ => E₀)
      periods imag g₂ Y W₀ W₀ base mark φ φ vec tor τ) :
    let e := (modeColumns I).trans ix.symm
    let lift := pureExtend bb
    let γ := centerExtend γ₀
    let s := columnFlip ∘ ix
    let values := fun y : Multiplicative (Fin d → ZMod N) => manyNodeDoubleRows P₀ Q hQ basis β₀ β₀ ix
      (manyNodeDoublePhysical W₀ W₀ base mark φ φ vec tor) y.toAdd
    let ok := fun y : Multiplicative (Fin d → ZMod N) => manyNodeDoubleRows P₀ Q hQ basis β₀ β₀ ix
      (manyNodeDoubleGood base mark) y.toAdd
    let Z := periodForms e (analyticMatrix e Ω lift γ) s
    ∀ x, ok x → GridValues τ.toRingHom (values x) Z E₀ (fun j => (Q484.FourierCut.gridPoint (residuePoint x.toAdd) j : ℂ)) := by
  exact rankStopSectionDoubleGrid ix E₀ Ω bb γ₀ W₀ base mark φ vec tor P₀ Q hQ basis β₀ periods imag g₂ Y τ chain

theorem rankStopSectionDoubleFastJoint {N : ℕ} [NeZero N] (ix : Fin d ≃ Col I J)
    (E₀ : EllipticChart L₀) (Ω : Matrix (Fin 2) (Fin 2) ℂ)
    (bb : I → Fin 2 → ℂ) (γ₀ : J → ℂ)
    {F E B : Type} [Field F] [NumberField F] [DecidableEq F] [Algebra K F]
    [AddCommGroup E] [AddCommGroup B]
    [DistribMulAction (F ≃ₐ[K] F) E] [DistribMulAction (F ≃ₐ[K] F) B]
    (W₀ : WeierstrassCurve.Affine K) (base : E → I → B) (mark : ∀ i : I, upperMarks i → B)
    (φ : B → WeierstrassCurve.Affine.Point (W₀.baseChange F))
    (vec : ZMod N → E → (Fin 2 → B) → (Fin 2 → B) → Idx → F)
    (tor : ZMod N → E → (Fin 2 → B) → (Fin 2 → B) → ∀ i, L₀ i → F)
    (P₀ Q : E) (hQ : N • Q = P₀)
    (basis : killedBy N E ≃+ TorsionCoords I N)
    (β₀ : killedBy N B ≃+ ZMod N × ZMod N)
    (periods : Idx → FW.Periods) (imag : K) (g₂ : Idx → K) (Y : ∀ i, L₀ i → K)
    (τ : F →ₐ[ℚ] ℂ)
    (chain : ChainDoubleInput P₀ Q hQ basis β₀ β₀ ix Ω Ω bb γ₀ (fun _ => E₀)
      periods imag g₂ Y W₀ W₀ base mark φ φ vec tor τ)
    {G : Type*} [AddCommGroup G] (exp : ℂ →+ G) :
    let e := (modeColumns I).trans ix.symm
    let lift := pureExtend bb
    let γ := centerExtend γ₀
    let s := columnFlip ∘ ix
    let values := fun y : Multiplicative (Fin d → ZMod N) => manyNodeDoubleRows P₀ Q hQ basis β₀ β₀ ix
      (manyNodeDoublePhysical W₀ W₀ base mark φ φ vec tor) y.toAdd
    let ok := fun y : Multiplicative (Fin d → ZMod N) => manyNodeDoubleRows P₀ Q hQ basis β₀ β₀ ix
      (manyNodeDoubleGood base mark) y.toAdd
    let Z := periodForms e (analyticMatrix e Ω lift γ) s
    let pts := fun y : Multiplicative (Fin d → ZMod N) => manyNodeDoubleRows P₀ Q hQ basis β₀ β₀ ix
      (fun _ z a b => combined (base z) (fun flag => if flag then b else a)) y.toAdd
    (∃ inc : B →+ G,
      (∀ i j, exp (E₀.q i j) = inc (Q484.Height.MarkedProjection.marks mark i j)) ∧
      (∀ y i, exp (Z.z i (hpComplexCenter y)) = inc (pts y i))) →
    ∃ inc : B →+ G,
      (∀ i j, exp (E₀.q i j) = inc (Q484.Height.MarkedProjection.marks mark i j)) ∧
      (∀ y i, exp (Z.z i (hpComplexCenter y)) = inc (pts y i)) ∧
      (∀ x, ok x → GridValues τ.toRingHom (values x) Z E₀
        (fun j => (Q484.FourierCut.gridPoint (residuePoint x.toAdd) j : ℂ))) := by
  intro e lift γ s values ok Z pts joint
  exact joint.imp fun inc h => ⟨h.1,h.2,rankStopSectionDoubleFastFW ix E₀ Ω bb γ₀ W₀ base mark φ vec tor P₀ Q hQ basis β₀ periods imag g₂ Y τ chain⟩
#print axioms rankStopSectionDoubleFastFW
#print axioms rankStopSectionDoubleFastJoint
end Q484.Signed.Direct
