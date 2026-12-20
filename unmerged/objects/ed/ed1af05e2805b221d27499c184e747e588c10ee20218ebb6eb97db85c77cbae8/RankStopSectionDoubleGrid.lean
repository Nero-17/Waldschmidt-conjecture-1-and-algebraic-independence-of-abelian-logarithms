import Q484.SingleCrystal.ChainDoubleInput
import Q484.HeightFull.RankStopSectionGrid
import Q484.HeightFull.RankStopSectionEntries
import Q484.HeightFull.ChosenTowerWindow
namespace Q484.Signed.Direct
open Q484.Height Q484.HeightGrid Q484.Height.MarkedProjection Q484.Height.ComplexFactor Q484.Crystal MvPolynomial
open Q484.Mixed Q484.Readout Q484.Local Q484.PositiveSection Q484.HeightFull Q484.JointCrystal Q484.Upper Q484.Height.SigmaPeriods
open Q484.QuantTheta Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.FourierCut Q484.ChartPhysical Q484.Scales Filter
open scoped Classical Matrix
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
variable {I K : Type} [LinearOrder I] [Fintype I] [Field K] [NumberField K] {d : ℕ}
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
local notation "L₀" => Labels (upperMarks (I:=I))
local notation "J" => PairIndex I
local notation "Idx" => (I ⊕ (Bool × Fin 2))
local instance sectionDoubleGridLabFinite {I : Type} [LinearOrder I] [Fintype I] :
    ∀ i, Fintype (Labels (upperMarks (I := I)) i) := modeLabelsFintype
theorem rankStopSectionDoubleGrid {N : ℕ} [NeZero N] (ix : Fin d ≃ Col I J)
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
    let Z := periodForms ((modeColumns I).trans ix.symm)
      (fullPeriods ix.symm Ω bb γ₀) (columnFlip ∘ ix)
    ∀ x : Multiplicative (Fin d → ZMod N),
      manyNodeDoubleRows P₀ Q hQ basis β₀ β₀ ix (manyNodeDoubleGood base mark) x.toAdd →
      GridValues τ.toRingHom (manyNodeDoubleRows P₀ Q hQ basis β₀ β₀ ix
        (manyNodeDoublePhysical W₀ W₀ base mark φ φ vec tor) x.toAdd) Z E₀
        (fun j => (Q484.FourierCut.gridPoint (residuePoint x.toAdd) j : ℂ)) := by
  intro Z x hx
  have h := chain.2.2.2.2.2.2.2.2.2.1 x.toAdd hx
  have he : manyNodeSplitPeriods ix.symm Ω Ω bb γ₀ = fullPeriods ix.symm Ω bb γ₀ := by
    ext i j
    simp only [manyNodeSplitPeriods,Matrix.of_apply]
    split <;> rfl
  rw [he] at h
  exact ⟨h.scalar,h.second,h.wp,h.wp',h.mark,h.torus,h.regular,h.plus,h.separated⟩
#print axioms rankStopSectionDoubleGrid
end Q484.Signed.Direct
